import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2695201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (lf 88521223381137) (lf 1153027620096835744) (lf 1876069)) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (lf 1532079) (lf 5436465167) (lf 909391)) (node (lf 99516339658901) (lf 106114751766697) (lf 8117540287063797563540) (lf 8389615707)) (node (lf 85837127663781805736230924) (lf 68723839311931) (lf 139103322218653) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3178845) (lf 10000343173) (lf 10000343173)) (lf 55528894341157) (lf 125358554259588) (lf 9003074085041038983332)) (node (node (lf 43433863536647) (lf 1294366) (lf 43433863536647) (lf 43433863536647)) (lf 15906218149) (lf 8781650092566125265038) (lf 9445818464107210014896)) (node (lf 47830433718291) (lf 1482931) (lf 1108007568553951430) (lf 9445872513899808129212)) (node (lf 52231030448159) (lf 103916399665309) (lf 6376087639) (lf 3522857))) (node (node (node (lf 4764917767) (lf 3408231) (lf 4764917767) (lf 4764917767)) (lf 1026915284316102788) (lf 7047094281) (lf 7047258153)) (node (node (lf 7674638247921714299016) (lf 1867876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819243183) (lf 132505178595473) (lf 2056437)) (node (lf 119307280490633) (lf 846776247694688404) (lf 16846119067) (lf 3162371)) (node (lf 999903581552459918) (lf 1564735) (lf 1008928926708908190) (lf 3522869))) (node (node (node (lf 1677860873) (lf 3506547) (lf 1677860873) (lf 1677860873)) (lf 3288670217) (lf 7315628109) (lf 13429788191944442740780)) (node (lf 29139004497941) (lf 35737416605737) (lf 14698586323) (lf 8389566565)) (node (lf 102815008792731) (lf 171528109326376) (lf 51132995575837) (lf 3195149)) (node (lf 53328528777233) (lf 4362592317) (lf 123709890961617) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 6778691653) (lf 107598678076773038304280644)) (node (node (lf 95117487743109) (lf 85771570872336) (lf 95117487743109) (lf 95117487743109)) (lf 4094042157) (lf 7449731087) (lf 16108085422)) (node (lf 117110136316053) (lf 132504104607917) (lf 9003002018649834291348) (lf 16980599003)) (node (lf 86322065875085) (lf 35738221977645) (lf 139103053652125) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 712775) (lf 1612349146718289958)) (node (node (lf 113810124972175) (lf 116560312827956) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488437388) (lf 5436465169) (lf 9445818463007429755056)) (node (lf 47830836371475) (lf 1466515) (lf 123709622493337) (lf 210014909087806)) (node (lf 52231030431767) (lf 106115557138589) (lf 52232641437727) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 1324083581899038726) (lf 1477237857751449608) (lf 15638233256)) (node (lf 1204243) (lf 11745419407) (lf 132506252353681) (lf 2056439)) (node (lf 118757994471572) (lf 1098981675319459988) (lf 68725987057755) (lf 3252619)) (node (lf 35736342749213) (lf 4228341791) (lf 12986944728738600452128) (lf 3326265))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (lf 97318121824393) (lf 14832771277) (lf 139104396091565)) (node (lf 29139004465157) (lf 62126769446957) (lf 14698569875) (lf 7852564533)) (node (lf 120409073885339) (lf 4094124059) (lf 105181121517887267174711324) (lf 3490065)) (node (lf 53330676293657) (lf 11806208975238779502624) (lf 141302345474209) (lf 3375433)))) (node (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (lf 123708011454617) (lf 55531042021381) (lf 130307497681093)) (node (node (lf 95118293049477) (lf 86871887822876) (lf 95118293049477) (lf 95118293049477)) (lf 7315234853) (lf 16040730831) (lf 62129856716849)) (node (lf 117110136283269) (lf 132503030800529) (lf 1540282755446358038) (lf 14020088513050675347548)) (node (lf 121506840682637) (lf 68723839311901) (lf 1826911) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 5839052807) (lf 7584161893)) (node (node (lf 927837191354310790) (lf 1572928) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719375) (lf 5436448785) (lf 1007715)) (node (lf 1253401) (lf 29140480991253) (lf 123159866671256) (lf 141304224686305)) (node (lf 122608365609119) (lf 139101174472861) (lf 123710025195735) (lf 3211569))) (node (node (node (lf 891803995215036551) (lf 3285391) (lf 891803995215036551) (lf 891803995215036551)) (lf 11745419399) (lf 1794253) (lf 62129722662989)) (node (lf 10403094675) (lf 16040452239) (lf 1080987069898653840) (lf 2056419)) (node (lf 1269787) (lf 16510337202) (lf 68725718605853) (lf 3350935)) (node (lf 53328528793625) (lf 106115691405471) (lf 1585320401323032608) (lf 3178813))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957412) (lf 15906480325) (lf 1080994217999302828)) (node (lf 83417800140907063963435012) (lf 62126769446929) (lf 12544308438262509879364) (lf 16980549845)) (node (lf 981886983952629915) (lf 12685107355) (lf 139103053766869) (lf 3211543)) (node (lf 106113677910173) (lf 106115691323553) (lf 9445746397716005191888) (lf 3490121)))) (node (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 125908377182341) (lf 9003074085041039229092)) (node (node (lf 918828892453707908) (lf 1277980) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686285) (lf 13893165199) (lf 13577312604388730732592)) (node (lf 7822230218758660702340) (lf 1466419) (lf 999917878962176198) (lf 139104127525053)) (node (lf 8117414157133615939724) (lf 95507501207548606221221916) (lf 6510338135) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3424613) (lf 4764803079) (lf 4764803079)) (lf 125905692565637) (lf 14362927238) (lf 7584161833)) (node (node (lf 82209907429036952849072136) (lf 125358687682646) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7449468967) (lf 7583965201) (lf 811059)) (node (lf 1677893641) (lf 33538661720085) (lf 14967087323) (lf 141304157569248)) (node (lf 999887088878043278) (lf 139100905906333) (lf 123710025097375) (lf 3375413))) (node (node (node (lf 2751537159) (lf 3457393) (lf 2751537159) (lf 2751537159)) (lf 3288670247) (lf 6241787981) (lf 68726792429645)) (node (lf 46730922074131) (lf 26941189333009) (lf 5704933395) (lf 1859763)) (node (lf 32437673615379) (lf 4362510377) (lf 68725987057741) (lf 3514795)) (node (lf 18143888220177) (lf 12819325087) (lf 123710025179345) (lf 3350935))) (node (node (node (lf 756688309946753156) (lf 3539325) (lf 756688309946753156) (lf 756688309946753156)) (lf 483373) (lf 8707854109071898083468) (lf 7584211023)) (node (lf 99516339626131) (lf 132503030849705) (lf 102762974726246480931749908) (lf 16443416757)) (node (lf 51129237069845) (lf 16845856923) (lf 139103322218709) (lf 3473689)) (node (lf 123705863954585) (lf 1153027620231151792) (lf 9445746397715736690848) (lf 3244363))))) (node (node (node (node (node (lf 141838207991812) (lf 3359055) (lf 141838207991812) (lf 141838207991812)) (lf 106113677893785) (lf 1613893) (lf 59930162520101)) (node (node (lf 9887797121270329483268) (lf 3473791) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12483674284) (lf 6375989319) (lf 909359)) (node (lf 117108525703317) (lf 97318390276241) (lf 9003002018649834406036) (lf 8389615675)) (node (lf 88521223397525) (lf 33539064504349) (lf 139103053717709) (lf 3326235))) (node (node (node (lf 11074084997) (lf 3211615) (lf 11074084997) (lf 11074084997)) (lf 55528894275589) (lf 1630279) (lf 7449944103)) (node (node (lf 87420906365063) (lf 138549069316126) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 1712209) (lf 8892402629997261095088)) (node (lf 17044108140551) (lf 12550840499) (lf 123709622509781) (lf 9335178535360133824700)) (node (lf 17044242358287) (lf 139100906021045) (lf 52232909938719) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3424615) (lf 4765048839) (lf 4765048839)) (lf 1026919682362613892) (lf 1477237857751449668) (lf 7584161833)) (node (node (lf 7674638256168252850316) (lf 1966192) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702671) (lf 132506252353741) (lf 2007267)) (node (lf 119307817394313) (lf 1098981675319574692) (lf 9224371956933029675162) (lf 3187075)) (node (lf 1318945) (lf 4362592315) (lf 1004422578034032798) (lf 3211577))) (node (node (node (lf 2751602697) (lf 3309941) (lf 2751602697) (lf 2751602697)) (lf 7046832169) (lf 7315496973) (lf 139104396091621)) (node (lf 46731190542357) (lf 26941055115281) (lf 14295916691) (lf 8389566549)) (node (lf 120407194837147) (lf 171528109326360) (lf 68725718556701) (lf 3244301)) (node (lf 53330676293661) (lf 35738356260897) (lf 141302345474265) (lf 3522881)))) (node (node (node (node (lf 9798992004) (lf 3473749) (lf 9798992004) (lf 9798992004)) (lf 123708011454621) (lf 5704818693) (lf 107598678076773038304280612)) (node (node (lf 95118293082253) (lf 86871082516496) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 100949364644900102929432590) (lf 16040706222)) (node (lf 99516339626117) (lf 132503030833297) (lf 1761367) (lf 16980598971)) (node (lf 103914386186381) (lf 35738221977629) (lf 9298167940976811344076) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 5839052807) (lf 1612345847780524070)) (node (node (lf 96217938911367) (lf 123157382692916) (lf 96217938911367) (lf 96217938911367)) (lf 1433647) (lf 62128917192783) (lf 1007733)) (node (lf 47830836371463) (lf 12550824083) (lf 123159866687700) (lf 210014908956734)) (node (lf 86441664369572614550798358) (lf 139101174472885) (lf 6376054815) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (lf 11745435815) (lf 1477237857751433224) (lf 16108036264)) (node (lf 1543675923) (lf 16040452263) (lf 1080987069898670284) (lf 2023651)) (node (lf 118757524668552) (lf 16577454247) (lf 53332555816989) (lf 3293443)) (node (lf 53328528793629) (lf 4228243487) (lf 1585320401457348640) (lf 3359035))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (lf 128104984289447) (lf 15906513101) (lf 139104127590605)) (node (lf 46731190509573) (lf 35737416572945) (lf 1744981) (lf 7852433461)) (node (lf 102815008776339) (lf 4228341811) (lf 123709890978005) (lf 3522833)) (node (lf 53330676293649) (lf 106115691421873) (lf 141302345441489) (lf 3408201)))) (node (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (lf 123708011454609) (lf 11953940565911115702276) (lf 128108474179749)) (node (node (lf 112711552966797) (lf 98966515908636) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 14027448463) (lf 13577312605488510992464)) (node (lf 6641530511650192507012) (lf 132504104607889) (lf 1540278906820018198) (lf 14020088513050675347516)) (node (lf 6936696433977169445004) (lf 68723570810925) (lf 53332690034775) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 118211393151111) (lf 860261)) (node (node (lf 1187857) (lf 125358553464916) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 62128917192781) (lf 1007699)) (node (lf 18143619768341) (lf 4094074917) (lf 1794139) (lf 141304224686273)) (node (lf 105014032031887) (lf 103915996946589) (lf 123710025195679) (lf 3244337))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (lf 95668787273862) (lf 1794255) (lf 62129722662957)) (node (lf 14161191059) (lf 8781505959783715618958) (lf 1728595) (lf 2056403)) (node (lf 17044376608787) (lf 16510238886) (lf 53332555767885) (lf 3416479)) (node (lf 35736342749201) (lf 12953575599) (lf 123710025212121) (lf 3326269))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (lf 1044928033423917192) (lf 13758931085) (lf 1135037413527748780)) (node (lf 86321931657363) (lf 91882494582086001678942224) (lf 12544200348022960848916) (lf 16980549813)) (node (lf 981886983818403986) (lf 12819325083) (lf 121510733455517) (lf 3293463)) (node (lf 123705863954589) (lf 141300197744817) (lf 8302034753247350751392) (lf 3539273)))) (node (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (lf 29139809902597) (lf 125358554316997) (lf 8707908163813707907236)) (node (node (lf 17043571204103) (lf 98966650126366) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 16040845519) (lf 141303419314385)) (node (lf 7822230220957683957892) (lf 3959857203) (lf 1108007568621101266) (lf 9445872513900345131228)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 53332690001951) (lf 3375401))) (node (node (node (lf 1543626759) (lf 3457381) (lf 1543626759) (lf 1543626759)) (lf 125906229436549) (lf 5436399685) (lf 860201)) (node (node (lf 82209907429036952849055752) (lf 1753174) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 62128917192721) (lf 679987)) (node (lf 10330320810210796666888) (lf 93091568025196665124454420) (lf 14832853147) (lf 141304157569216)) (node (lf 999903581619609754) (lf 7084401006900703232156) (lf 122610245099679) (lf 3391797))) (node (node (node (lf 1140924421) (lf 3482023) (lf 1140924421) (lf 1140924421)) (lf 2751782921) (lf 7315529805) (lf 68726792429613)) (node (lf 29139004465171) (lf 62125695688745) (lf 6107619411) (lf 1728691)) (node (lf 10404369013426366930962) (lf 4362510361) (lf 53332555702301) (lf 3547567)) (node (lf 35736342732825) (lf 12819226783) (lf 141302345490649) (lf 3375425))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (lf 163831125229612) (lf 1695823) (lf 7584210991)) (node (lf 117108525670547) (lf 106114751783057) (lf 12544308438262509764628) (lf 2023639)) (node (lf 85835946946058649289785356) (lf 9224227824150620029082) (lf 123709890928797) (lf 3490073)) (node (lf 106113677910161) (lf 1153027620231151776) (lf 9445746396616225063072) (lf 3260747))))) (node (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (lf 123705863938201) (lf 5704884293) (lf 59930430971973)) (node (node (lf 9887797121271134789636) (lf 3506559) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417261) (lf 7449731143) (lf 7449731119)) (node (lf 99516071190661) (lf 132503030833321) (lf 9002984002601856041108) (lf 1007707)) (node (lf 103914654638235) (lf 68723570860085) (lf 121510330736797) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (lf 10773132750418941878276) (lf 5839118407) (lf 7449894983)) (node (node (lf 113809185431687) (lf 131952670539816) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 6510223439) (lf 9445818464107209818288)) (node (lf 47830836387863) (lf 12148170899) (lf 119311441764505) (lf 9445872510601273245884)) (node (lf 52231030431771) (lf 139100906021021) (lf 6376087583) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (lf 1026919682631049348) (lf 12101532530699875680264) (lf 132506789388457)) (node (node (lf 7674638256168252850312) (lf 2064508) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 123709085556881) (lf 2007251)) (node (lf 87971199090824) (lf 1098981675319574676) (lf 1810525) (lf 3195139)) (node (lf 18144022470681) (lf 4362592303) (lf 1843297) (lf 3227961))) (node (node (node (lf 2751668233) (lf 3252619) (lf 2751668233) (lf 2751668233)) (lf 89464347790445215167578120) (lf 100344827939109294114897932) (lf 132507057823917)) (node (lf 46730922074117) (lf 62125695672361) (lf 14698602707) (lf 8389566517)) (node (lf 102814874558611) (lf 171527303921688) (lf 68725718491165) (lf 3375377)) (node (lf 35736342700049) (lf 4362592305) (lf 123709890961569) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (lf 106113677861009) (lf 6778560517) (lf 107598678058756990325784612)) (node (node (lf 112710479126669) (lf 1179664) (lf 112710479126669) (lf 112710479126669)) (lf 4094009381) (lf 14027448519) (lf 1974385)) (node (lf 117108525670533) (lf 106114751733905) (lf 52232641372183) (lf 138555311210682)) (node (lf 121508719730843) (lf 68723839311925) (lf 8265136760400524181660) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 581639) (lf 1612349146718060582)) (node (node (lf 113810124955783) (lf 1474612) (lf 113810124955783) (lf 113810124955783)) (lf 3288719399) (lf 6510223437) (lf 958563)) (node (lf 10256524826167014998022) (lf 1482805) (lf 119311374647448) (lf 210014103650366)) (node (lf 86441664369572614550798350) (lf 106115557073053) (lf 6375989279) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 181425459019852) (lf 1941613)) (node (lf 1812111379) (lf 12819226767) (lf 1080978823360118928) (lf 2023635)) (node (lf 118757994471560) (lf 12752142502) (lf 68725718605909) (lf 3318163)) (node (lf 18144022437905) (lf 11732417495893935505438) (lf 12986944728738600452128) (lf 3391803))) (node (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (lf 128104447402121) (lf 14027432077) (lf 139104127590573)) (node (lf 46732801187861) (lf 62126769446953) (lf 51132995624981) (lf 13724936101521842143284)) (node (lf 120407194820755) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3358995)) (node (lf 88521357631641) (lf 106115691421857) (lf 123709622460577) (lf 3424585)))) (node (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (lf 8264866511433774596240) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686309) (lf 14966972615) (lf 13577312605488510992432)) (node (lf 7822122132367603810436) (lf 8855234388183685070992) (lf 1540282755446259734) (lf 14020088513050675216444)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 6510338139) (lf 3309861))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 14362984647) (lf 7047258153)) (node (node (lf 44533509398541) (lf 1736788) (lf 44533509398541) (lf 44533509398541)) (lf 4228243495) (lf 7584096337) (lf 1007667)) (node (lf 1677910037) (lf 4094074901) (lf 6376104027) (lf 141304224555201)) (node (lf 122608365592731) (lf 139100905971885) (lf 123710025162959) (lf 3309873))) (node (node (node (lf 1140924423) (lf 3408241) (lf 1140924423) (lf 1140924423)) (lf 1384489) (lf 14631420108) (lf 68727060930637)) (node (lf 945853788618653843) (lf 1450033) (lf 5839167571) (lf 2056371)) (node (lf 32437673631771) (lf 16510337190) (lf 68725987057749) (lf 3449251)) (node (lf 53328528793617) (lf 12953575583) (lf 141302345490653) (lf 3211583))) (node (node (node (lf 756683911430455428) (lf 3473789) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915957384) (lf 14832738445) (lf 1957999)) (node (lf 99516071190675) (lf 91882494649641645491191824) (lf 12544308438262509879316) (lf 16443547861)) (node (lf 981886983952621714) (lf 16845889723) (lf 139103053766813) (lf 3375385)) (node (lf 88521357598865) (lf 141300197744801) (lf 9445746397716005191840) (lf 3162443)))) (node (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (lf 55528894308389) (lf 116561924366468) (lf 9003056068993060733092)) (node (node (lf 25840603766799) (lf 117658348077086) (lf 25840603766799) (lf 25840603766799)) (lf 12684992677) (lf 14966972559) (lf 141303419314353)) (node (lf 7822230220957885309060) (lf 3557187603) (lf 1108004270019068102) (lf 9445872513900345131196)) (node (lf 1302559) (lf 106115557187741) (lf 6510338127) (lf 3408169))) (node (node (node (lf 2617368583) (lf 3506533) (lf 2617368583) (lf 2617368583)) (lf 810742502202318980) (lf 4765294601) (lf 7584161893)) (node (node (lf 6493974569610265067656) (lf 1835104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91277957943850287122137102) (lf 132506252353743) (lf 13651140117477859147826)) (node (lf 88520954912905) (lf 103915996881045) (lf 16846151899) (lf 141304157438144)) (node (lf 8191210140627843104910) (lf 9298023808194401632412) (lf 122609976598687) (lf 3424565))) (node (node (node (lf 1677795333) (lf 3506545) (lf 1677795333) (lf 1677795333)) (lf 3288670245) (lf 5436448781) (lf 13429734148748914294828)) (node (lf 46731190509587) (lf 35737416622097) (lf 5839151123) (lf 9224480056518695862450)) (node (lf 10404369013426501148690) (lf 3557105689) (lf 68725987057693) (lf 3383707)) (node (lf 53328528777241) (lf 864796144299262110) (lf 123710025179297) (lf 3408193))) (node (node (node (lf 24740152582149) (lf 3383707) (lf 24740152582149) (lf 24740152582149)) (lf 1433773) (lf 5436465223) (lf 7584211023)) (node (lf 117110136283283) (lf 132504104607919) (lf 121510599237781) (lf 2056315)) (node (lf 85837127537679366701088780) (lf 1548349) (lf 139103322218701) (lf 3522841)) (node (lf 123705863954577) (lf 9445602264933595480224) (lf 827491) (lf 3293515))))) (node (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (lf 106113677893777) (lf 6778626117) (lf 59930162274341)) (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 5302181903) (lf 132507191861423)) (node (lf 117108257235077) (lf 106114751766673) (lf 9003002017000365523092) (lf 1007675)) (node (lf 121506840682651) (lf 68723570860061) (lf 139103053717661) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (lf 10773348923201055662084) (lf 647239) (lf 1612349146718289990)) (node (node (lf 96217938927759) (lf 1376296) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 7583965263) (lf 9445818464106941382832)) (node (lf 47830433718279) (lf 1532083) (lf 123709622509721) (lf 210014909087838)) (node (lf 34636696838159) (lf 106115557138605) (lf 6376054863) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3506535) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 1477237857080344584) (lf 16108036324)) (node (lf 7674638256168252833928) (lf 12819226791) (lf 132505178579089) (lf 2007219)) (node (lf 972865490711117960) (lf 1098977826827436180) (lf 53332555817045) (lf 3227907)) (node (lf 18144022470673) (lf 4362592287) (lf 1585320401457348688) (lf 3309881))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824421) (lf 14027432133) (lf 139104396091597)) (node (lf 46732801155093) (lf 35737416605713) (lf 14430134419) (lf 7852564565)) (node (lf 120407060603027) (lf 4228358203) (lf 105180088500219139439820828) (lf 3440913)) (node (lf 53328528744465) (lf 4362575921) (lf 123709890896033) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (lf 123705863905425) (lf 55531042086981) (lf 107598678076773038304034852)) (node (node (lf 112711552868493) (lf 1245208) (lf 112711552868493) (lf 112711552868493)) (lf 3020201997) (lf 14966989007) (lf 62129856946257)) (node (lf 117110136348821) (lf 132504104607913) (lf 1540282755446358086) (lf 2072701)) (node (lf 121506840682645) (lf 68723839311917) (lf 9298167940976811278492) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 5839118407) (lf 1908841)) (node (node (lf 927837190414786694) (lf 116561118134336) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 7583965261) (lf 958547)) (node (lf 10256777027746147745798) (lf 3557187621) (lf 123159866687640) (lf 1720442135247568958)) (node (lf 86441664369572614550765582) (lf 139101174472877) (lf 105784551419033653416149022) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (lf 11342766215) (lf 1695949) (lf 68727060930661)) (node (lf 82814444134824463330082835) (lf 16040583343) (lf 1080987069898670224) (lf 2023603)) (node (lf 972865490711117960) (lf 135252682358950) (lf 51133398294557) (lf 3326211)) (node (lf 35736342749209) (lf 12953575611) (lf 1585320401457250336) (lf 3440955))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 14832738501) (lf 139104127393965)) (node (lf 46732801122309) (lf 62125695639569) (lf 51132995510293) (lf 16980549861)) (node (lf 837756402579759250) (lf 12819341499) (lf 123709890977949) (lf 3178773)) (node (lf 88521357631633) (lf 141300197744829) (lf 141302345441441) (lf 3457353)))) (node (node (node (node (lf 4630618117) (lf 3473751) (lf 4630618117) (lf 4630618117)) (lf 8265006124671624773784) (lf 117111747289221) (lf 9003074085041039229124)) (node (node (lf 918828892453732493) (lf 123155772080156) (lf 918828892453732493) (lf 918828892453732493)) (lf 12685025453) (lf 16040714439) (lf 13577312605488242360368)) (node (lf 7822230220957885309074) (lf 8855301943827497320592) (lf 9076798002144061571270) (lf 141304224522429)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 53332690001999) (lf 3227943))) (node (node (node (lf 1006706695) (lf 3391845) (lf 1006706695) (lf 1006706695)) (lf 125906229502117) (lf 13826056326) (lf 925801)) (node (node (lf 82209907356971112272592904) (lf 138552693194836) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3154436111) (lf 6510223377) (lf 811091)) (node (lf 2214797335) (lf 3557072917) (lf 104576584825608357357961242) (lf 141303419248833)) (node (lf 855771900802187406) (lf 139100905971869) (lf 123710025162911) (lf 3227955))) (node (node (node (lf 1677795335) (lf 3441009) (lf 1677795335) (lf 1677795335)) (lf 22542605918217) (lf 5436448837) (lf 68727060930605)) (node (lf 1220629) (lf 35737416622121) (lf 6107603027) (lf 1859795)) (node (lf 50029859676187) (lf 135252682358950) (lf 53332555767837) (lf 3482023)) (node (lf 53330676293663) (lf 106115691307167) (lf 123710025212065) (lf 3309887))) (node (node (node (lf 756688309946753158) (lf 3506557) (lf 756688309946753158) (lf 756688309946753158)) (lf 1044931881915941000) (lf 15906480269) (lf 925807)) (node (lf 117108257235091) (lf 106114751783081) (lf 12544308434414017740820) (lf 16443547829)) (node (lf 1286173) (lf 12550824091) (lf 123709890928845) (lf 3408153)) (node (lf 106113677910169) (lf 869299194305052832) (lf 9445746397716005126304) (lf 3195211)))) (node (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (lf 55528088969221) (lf 125358017388676) (lf 9003074083391570215076)) (node (node (lf 43432789811215) (lf 123155906297886) (lf 43432789811215) (lf 43432789811215)) (lf 11611185293) (lf 16040714383) (lf 9445818464107210014928)) (node (lf 17044108140563) (lf 1378133375302656018) (lf 1108007568621101254) (lf 9445872513900345000124)) (node (lf 52229017165847) (lf 139101174472891) (lf 6510338079) (lf 3457321))) (node (node (node (lf 2617434119) (lf 3359079) (lf 2617434119) (lf 2617434119)) (lf 1026919682631073957) (lf 7047094341) (lf 62129454227497)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702695) (lf 123709085573265) (lf 2023669)) (node (lf 119307817394325) (lf 134702859460757) (lf 14967070875) (lf 141303352131776)) (node (lf 999903581619609742) (lf 9298010295745849426076) (lf 1008928926708973774) (lf 3506485))) (node (node (node (lf 2751537157) (lf 3391859) (lf 2751537157) (lf 2751537157)) (lf 2751766537) (lf 6241755205) (lf 13429788193594314162220)) (node (lf 46732801122323) (lf 62125695688721) (lf 14430150867) (lf 2007157)) (node (lf 87421711769747) (lf 4362412057) (lf 68725718556749) (lf 3178765)) (node (lf 35736342732817) (lf 1581121) (lf 141302345490593) (lf 3440961))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 7449747535) (lf 7584210991)) (node (lf 86321931657349) (lf 132503030849681) (lf 9003002018649834406084) (lf 1024123)) (node (lf 85837127663781805736280084) (lf 35738222026805) (lf 123709890863261) (lf 3277083)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 1868003) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a463c4290a1d 0xd52464c06700da 0xd221a6c34d0d9e 0xecc1a0c3410d8e) (w 0xd421aac10b046a 0x8bc1a048cb8642 0x1bfc39548cd8216 0x234626a8510919f)) (q (w 0x234e14e829f0325 0x202c38886b309e1 0x20ec3aa875710e6 0x102431e860f1072) (w 0x1acc39547578c9e 0x235e1a288ac91ab 0x20da46cc6df0dd6 0x237642a88db90e2))) (q (q (w 0x1c8246fc4730129 0xd12390c7250d82 0x21f440847258752 0x1454471c7e911c3) (w 0x2396214863b088e 0x20a4473c87110dd 0x172c475c71111d3 0x23be32c855911db)) (q (w 0x186e30d86c30c41 0x1ca2310c2d1015d 0xbc20f48f18cee 0x1c6c27f85030cc6) (w 0x23ce27086f10e12 0x60e0c180d102dd 0x1ac44682eb114d 0x16cc22a48f580ce)))) (q (q (q (w 0x1b1428048f78b72 0x135427a45018a12 0x3d4082800a8a13 0x23ee43e887a91f3) (w 0x1c5439588fd90da 0x147a47fc6ff0b56 0xd1228cc5190d9a 0x239c42a49018d7e)) (q (w 0x241634987111207 0x241e194832702e5 0x24263ae887b0e59 0x1c6a485c6f31189) (w 0x22f446288b10e6a 0x243e0fc814c921b 0xf461e883d70505 0x189a1ebc1f70299))) (q (q (w 0x42428149118bfa 0x245648487da9227 0x245e408887d1009 0x22f445081ff1161) (w 0x246e35686269233 0x1fda48ec8710fb9 0x21f4413491f90d6 0x173c491c87b1243)) (q (w 0x249e48b84f6924b 0x205a494c1f91141 0x1832495c84510b6 0x21c4403492d8d6e) (w 0x2042498c829125f 0x24ce28789219242 0x20ba49ac75d0f71 0x1bec1a8482f9062))))) (q (q (q (q (w 0x24e637f8726926f 0x1e1c49dc8671011 0x1c9a3c3c18109f2 0x174249ec50f0d66) (w 0x24fe40387531052 0x1ca24a0c9310b91 0x1be448949438dfe 0x251643e886c9227)) (q (w 0x6da096c7710259 0x42444a477183da 0xc0414148939126 0x25260f681b8928f) (w 0x22d24a5c87d10a5 0x1c824a6c8ad0212 0x1d343b9494f8cc6 0x1b1c36a871c8e9b))) (q (q (w 0x254637888b48ee7 0x1ff24a9c8270b9d 0x11344aac7a9104a 0x1bcc456495784f6) (w 0x256e127835292b3 0xd124aec4d30a39 0x258607e895f864a 0x24f24b1c0fd0015)) (q (w 0xd42243c4870912 0xeac38f493d8782 0x1abc27d49658de6 0x1d443d544f389e6) (w 0x137c28147ab84f6 0x25a6127834c92cf 0xca41a8496b87aa 0x25be127805092db)))) (q (q (q (w 0x25c61db86f30e3d 0x22a24b9c70b0505 0x224e44981010206 0xd12454c1ed1141) (w 0xa5414149758642 0x1eee43887ba92ef 0x1efa4bcc6670e41 0x202a4bdc80d1062)) (q (w 0x13dc4bec83b10b6 0xedc1a2497f8c1a 0x260e125834c9303 0x203227dc93f09f5) (w 0x177c38f493f9062 0x8140f6889e930b 0x15dc2b58454930f 0x262e2db85189313))) (q (q (w 0x20d44c6c87d107d 0x2646382872a931f 0x264e36686db06a5 0x18aa4cac6b50e55) (w 0x1c242a1498f931e 0x26662be85f0932f 0x9ea4cdc6630d41 0x252c43d47a98f52)) (q (w 0x1a2a4cec7291297 0x1b1c38d499f892e 0x13a40b385429343 0x269618783fe9347) (w 0x269e33483050d51 0xd4a4d4c8d50a21 0x1bcc4c049ab8df6 0xec420049818642)))))) (q (q (q (q (q (w 0x219c43949ad8406 0x258e0888962935f 0x1c524d8c55d0e29 0x26ce3aa86ff10e6) (w 0x1c524dac6ff0e29 0x23f438949b78a8a 0xb1c15f83f69373 0x26f6079800a9377)) (q (w 0x35c0a549bf81fe 0x270e07f814e9383 0x20524e2c5990a1d 0x272644089c790ce) (w 0x219c3f649cb8a1e 0x11244e7c82b139b 0x9ea4e9c5cf13a3 0x1d1a4eac3c90796))) (q (q (w 0xc3d389d790ca 0xe8c1da828293b3 0xc4eb87f893b7 0x23ac2e349d7889a) (w 0x1d4c437871491d7 0x277e474871493bb 0x20444e249e18ba2 0x1faa4f1c8050eba)) (q (w 0x9da4f2c80710e2 0x15d42a149e780de 0xee414149e982c6 0x248c39543a5874a) (w 0xf1c2cf85cf0773 0x1d3e3a8874e93d7 0x18223a8c32501a9 0x20dc27889ed8d6e)))) (q (q (q (w 0xa0a4f7c753100e 0xd1c1a283d9053a 0x171a4f8c3211196 0x21b24f9c885105e) (w 0x20c440c49f591c2 0x257e07c895e9033 0x26024fbc0f91301 0xf8c46749f98216)) (q (w 0x21b444085cb0e2a 0x20543ae8755104e 0x1bfc26a850f1022 0x1c421f1c5550dc6) (w 0x1adc27b475d8dfe 0x155c07684f493f7 0x12d42e749fd8dd6 0x874320860c93ff))) (q (q (w 0x280e1e783fa9403 0x172a499c9330b95 0x12d42e84a059262 0x28264ef85ca940f) (w 0x282e353829b0d3d 0x19ca506c9210b95 0x1fc2339c69f1416 0x1d6c3be4a0b9062)) (q (w 0xffc1d683d08efb 0x173a507c1f10802 0x10242784a118976 0x285649d88729427) (w 0x285e38a86b309e9 0x1d543ac8873101a 0xa3acc7bd0f7e 0x1d623a3c7490e8e))))) (q (q (q (q (w 0x202427a47498dc6 0x278c27a47558eaa 0xafc1fc475989aa 0x190422347bd858e) (w 0x28660b081ba93c7 0x22762cc859f1139 0xd0a4f1c06513c5 0x1d6c3d04a1b8642)) (q (w 0x28761e087288f43 0x287e25a86430891 0x9ea3adc75b0f81 0x8dc50d47c193b2) (w 0x28864e785d093b3 0x13d23d3c7a704f5 0x1822511c711142a 0x1fe42264a258d62))) (q (q (w 0x289e1cd82828ff3 0x1834514c2190681 0xecc1d082829457 0x28be3598714945b) (w 0x1d4c403886f09e2 0x28ce42d88589463 0x273c2214a35905a 0x18f42214a378ba2)) (q (w 0x155c27d4a398812 0x28f646d87ea9477 0xd1251fc02d0689 0x216c3f74a41853a) (w 0x1d4c40384f29487 0x291633686188ea7 0x13c2523c92f0eed 0x1d040014a498aa6)))) (q (q (q (w 0xf541fb47418e86 0x292e2ab85ca8e87 0xf8a526c1dd0b95 0x16442e543e38b32) (w 0x2946193837a949f 0x201a529c5991265 0x106430e491d923a 0x295e0af819694ab)) (q (w 0x30a52cc08b0185 0x24842e74a5b860e 0x30a52fc51514bb 0x57c06a4a618616) (w 0x138c19480fb14c7 0x299e43e87e894cb 0x29a637585570eb1 0x29a2535c06d017d))) (q (q (w 0x5941ee4a6981da 0x21f43cd4a6d82be 0x29c62c3850294df 0x2822539c1ed0291) (w 0x29d637283950396 0x146a53bc64f0e21 0xddc36e4a7989be 0xe4c389437986f2)) (q (w 0x271c2874a7b8cae 0x113448f882294fb 0x247e0438a6a9047 0xfa2535c2c9015d) (w 0xe9c5134a7f85e2 0x2a0614e83bc944f 0x1412541c64d0d29 0x21f441a4a8589be))))))) (q (q (q (q (q (q (w 0x16ac1e3872a950f 0x2a2e50a87149513 0xe5407685630a12 0xb240584a8d8dca) (w 0x2a4614a8240951f 0xd141a184010216 0x1a52549c20b0752 0x19dc327899d933a)) (q (w 0x10a42d58514952b 0x2a661908352952f 0xffc1fd82fb144d 0x38c2b185089537) (w 0x1b5414a8342953b 0x112254fc29b0e3a 0x35c09d4aa18972 0x100c43e85050eea))) (q (q (w 0x16ac54b88e51022 0x2a8e0328125038a 0x158c552ca8b09e9 0x1b8c554c6ff154f) (w 0xdf41d588c51557 0x2ab61d4889901c6 0x1442557c3d50699 0x201c43885ab1026)) (q (w 0x1b8c2b180e309ea 0xeac1d488c51132 0x1c9a558c4d5024a 0x2ad637f8ab38cee) (w 0x233c4864ab79186 0x230437384f50a8a 0xd14150823701ae 0xc8435f86c91436)))) (q (q (q (w 0x2ae62b184f4921b 0x2014440890d06a5 0x204440a887d10ce 0xf4c14185ab0a22) (w 0x2ac41a683c1079e 0x49419085c509aa 0x24364588aaf1142 0x21f43ba80650275)) (q (w 0x49454b8ab19022 0x5540ab89569577 0x2afe543887a957b 0x2b0643e88530d29) (w 0x2aea561c94b0d2d 0x43c44c81c501ae 0x1be4562c321068a 0x2282563c35d115a))) (q (q (w 0x22b437c8aaf158a 0xb142504ac586ba 0x179422a83ff0586 0x15dc2b585e30ba6) (w 0x112406b84a30a0e 0x21f43ba87e90276 0x2a8c47288110806 0x19431d8429152e)) (q (w 0xb0e2d581c5024a 0x2752162cac30e4d 0xb0a4aac44d12aa 0x22641e9834f0d9a) (w 0x1be456283a9144e 0x2abc450890d116a 0xd7445683211162 0x291e523813a93ab))))) (q (q (q (q (w 0xc844ea89ab1175 0x22024eac35d115a 0x2ac44684aa390ce 0x9f413f83dc9587) (w 0x2b264f2844a958b 0x7140718a4709ed 0x26be4d78838948f 0x28fc50d4acb8e26)) (q (w 0x289c1638350947f 0x1bec1908345159b 0xb45668a1a959f 0x22b456786fb0642) (w 0x2b4e273851c95a3 0x15fc0cc4ad58df6 0x4540ba84550416 0x146426f84e50b6a))) (q (q (w 0x2b5637d8ad50a3a 0x1b9c204892d09ed 0x2b5429188b515af 0x216c438880b106e) (w 0x1904132879f0f3a 0x8dc14f82191182 0xf3c51382831436 0x91c46582c707aa)) (q (w 0x2b4403280d70df6 0x2b3e4568131159e 0x100414d829908f1 0x1be437b833f0842) (w 0x17642e985dd0bb6 0xb1c1e782830a3a 0x16d42d884551196 0xa6636286fb0a42)))) (q (q (q (w 0x289c20082950681 0x176c2ee82830532 0x148428e82c7079e 0xa6636286fb1196) (w 0x151444c820b0335 0x1adc27b84f101c6 0x21c440588370c1a 0x9943cf879d10b6)) (q (w 0xa403286410812 0x2b32210c3410432 0x11e645686fb0642 0x230c39b87bd04a5) (w 0x177428e479d8c9e 0x1ac4388479f8a42 0x21cc41e879d0c12 0x202440688671062))) (q (q (w 0x158c320840909e6 0x108406b810b1132 0x22d414c800508f2 0x242c37b86f91182) (w 0x22b445d8acf0dbe 0x91c1ae82551162 0x2204467442193aa 0x234440a886708f3)) (q (w 0x2b3648586f9116a 0x289c1ea8ac71141 0x2b1e1ae88ad058e 0x220439a88cf1189) (w 0x20540e188670802 0x2b1c45a88d11586 0x286c1a2829501ae 0xa0c09285ab159a)))))) (q (q (q (q (q (w 0xf541e78a271142 0x22b419083c1058e 0x16ac48c4ac786ba 0x2b464d98808959f) (w 0x2aa637180e31551 0x140c01884e30015 0x2b662ed85d50a02 0xb0e44c82c31141)) (q (w 0x7fc1ff8ad9037d 0xd141a383a90586 0x94c4b182bf0592 0x105427f42c384aa) (w 0x176c2ea88f70482 0xfec1fb81bf052a 0x29bc40845d583fe 0x19431d8a9704ca))) (q (q (w 0x8642ea88a1024a 0x12c1288a271436 0x91c12a82c3000a 0x131422a45d58642) (w 0x5a405f8ad9897e 0xc54141837b0312 0xfec1fb8737052a 0x286c1a281150416)) (q (w 0x11c0258251144e 0x2b6e1908009000a 0x2b76468891709e9 0x4942d586e30ac6) (w 0x82c48c88c51132 0x1ef44dd80d70e6a 0x135445885c5068a 0x135456d8253155a)))) (q (q (q (w 0x1b2436685d5116a 0xc8456388cb0d7e 0x4c412a88b1115a 0x108621089d506ba) (w 0x211a2eac6e31539 0xeb414147bd9062 0x1b9c27b439d873a 0x1c4c4a2883e93ab)) (q (w 0x25162fe864f0c52 0x2a76316892b0a25 0x25123dec7bd0fe1 0x9041a149458dc2) (w 0x1002556c27f0646 0x42c0054ac78416 0x158c44c8adb81f2 0x226256fc0d709e6))) (q (q (w 0x1adc10584f701c6 0x86414a860d0802 0x2b8e027835295c3 0x2a6412983d31195) (w 0x2a6612a832115c6 0x66a572ca3d088d 0x158c1a08899053e 0x202c3888adf0a8a)) (q (w 0x20ec433885b10e6 0x2b32573c60f1072 0x18fc54a4acd8b56 0x2a5637f87371186) (w 0x2ba6340868312ad 0x1082575c6b70c55 0x7145584a999532 0xd1406b810f1132))))) (q (q (q (q (w 0xf4c0928a97144e 0x24341a688a1116a 0xc8421c804f155e 0x2a6435f86fb1176) (w 0x10861ae88ad0842 0x215a471c8e3088d 0x10844584a9990ce 0xd4416382528843)) (q (w 0x1a5a558c6db1326 0x19dc4a24aed8972 0x8c1a349458dfe 0x18aa577c105029e) (w 0x1fac420844704b6 0x1024500883710e2 0x19dc3134a018bfa 0x2bce204860c95e3))) (q (q (w 0xffc20083d30739 0xa0c1ce8a0295eb 0x280e57a830905fa 0xd3257bc6b10c4d) (w 0x219c41c4af9848e 0x2bee418883c9073 0x21ea4bec97d0c11 0x2a8c4214935926a)) (q (w 0xb1637f82c49547 0xfec200830907a1 0x2bfe42d884495fb 0x17e20d2c1a502fd) (w 0x20fa580c4bd0b6a 0x126c3454a6f94de 0x1f02581c5f90d4a 0x5540a9809b013a)))) (q (q (q (w 0x2760e381ab035e 0xd4a582c64f0e25 0x1e6c1328b07848e 0x1d2584c87b10fa) (w 0x5241a980470042 0x216c41d4b0b829a 0x53401081489077 0xd141b78a80961b)) (q (w 0x3d44644a81868e 0x2c3e107814d0292 0x112a54cca990fd9 0x20dc3f6860f04be) (w 0x215442b887110ce 0xafc1ff425f8d32 0xb4e05382d290af 0xa0a588c6d50689))) (q (q (w 0x10041e783d30612 0xf3c1414b1387f6 0x2a4c1fd8237162b 0x2a4e1058a1b0642) (w 0x146a58bc16106f5 0x148c53c4b198bca 0x2c76571800a9637 0x34e28d851f01a6)) (q (w 0x147e01080230681 0x143a514c0d71451 0x10844474aeb95d6 0x11cc23b86168843) (w 0x17ac05f864b0132 0x12c02386cb161e 0xc54190825306a2 0xa5408081050482)))))))) (q (q (q (q (q (q (q (w 0x9541908a1b068a 0x26ec1fb83fb0e6e 0x94451343158422 0xc5407a81050016) (w 0x994537862c963f 0x149c02988bb0852 0x18e433b8149028a 0x230c19083470432)) (q (w 0x289c15f83ff0e6e 0x91c1088315163e 0x1cd454a88c4862b 0xa5411b84011182) (w 0x286c1e7828314df 0xb1c51383c10422 0x2c7e331871c952b 0x289c50d89770801))) (q (q (w 0xc5654a83149643 0xa0c5138a6f1435 0x29be1e983cf0782 0x2a1c4084a958422) (w 0x10a420485130c1a 0x2a541a64a878bfa 0xb044bb4315862a 0x40455c889892ef)) (q (w 0x25da54ac6e301ae 0x10041a283490646 0x20c43f884488693 0xf3c39a8b209647) (w 0x4242824b2187a6 0x2c9e33b82c4964b 0x40451185631131 0x28543884b2981ae)))) (q (q (q (w 0x1b641a14b2b89e2 0x12e42254b2d8d86 0x1b0c36c8346965f 0x1be426f8b248d87) (w 0x1d3e3a78002964b 0x5fc0c0807f1579 0x18c2254b31838e 0x2cd617e8a269667)) (q (w 0x215e1e98857069d 0x2c2c1a686bf14dd 0x23e40a68b0f008e 0x524190821104aa) (w 0x1bfc5944a6f8422 0x230c4bb864f0682 0xfec2008b13079e 0x215e1908857144e))) (q (q (w 0x12bc226854d1655 0x193c37f825f094e 0x102442b87371186 0x1bdc26a88c10c82) (w 0x22d445d86bf0dbe 0x29bc2948527062a 0xd8c3e1886b0fee 0xf7c1088131065a)) (q (w 0xc56108814884bf 0xfea42bc04704a5 0x242c39a83ab1642 0x19dc3964a6f918a) (w 0x84412f8a6e9643 0x2ca61e9828284bf 0x10041ff839b074e 0x2cde587888c9657))))) (q (q (q (q (w 0x2cac39b88c305de 0x1a4a59cc2d50422 0x21c433e84a710aa 0x157c2a68837089a) (w 0x102432787570c1e 0x4ac54e47578dc6 0xc33b84291142 0xb2406480eb037e)) (q (w 0x289c4648aab069a 0x51444c837d07de 0x13541908725068a 0x22641c38aaa906f) (w 0x1bdc41b80d70202 0x2cac26a87571182 0xb94446827b14de 0x176c46182db05de))) (q (q (w 0x22d445d8b2b0e6e 0x1d1459c85290a4e 0x1f0c43587a50fee 0xf7c098832d06c6) (w 0x98c12e82d50422 0x228212fc25f04b2 0x29c0df42db91fe 0xd8e05180c485cb)) (q (w 0xb1c3abc36f07b9 0x22ec37d83531196 0x1f6c43e887b1512 0x22c437f83c707d2) (w 0x70c41bc8a10642 0x81444c839103f2 0x23fa59cc25f1162 0x8c12048ff878e)))) (q (q (q (w 0xd141a0814b0dee 0x2cf62b187149677 0x2b1459d894d0dc6 0x2a2445d86fb1196) (w 0x21f4438887b10de 0xf1c1f487db0fba 0x2284190832d0dfe 0x2ce4437c8b10722)) (q (w 0x7e40e1825f04aa 0xd1a59cc2051132 0x20da59fc6f70476 0x74c41b4b418722) (w 0x22ec56885089687 0x1b8c37d83910ac6 0x4044a68b0b1132 0x2ce40a48b0f01ae))) (q (q (w 0x22c4190832d04aa 0xb2c1a74ad184be 0x232c16383529673 0x1142504b458642) (w 0x354343800b0092 0x179c2eb817108aa 0x198c38d857d0ada 0x19dc48a83e8968f)) (q (w 0x8c5a38240922b 0x8140fc814b068e 0x12f43534b478506 0x230c12a84350c92) (w 0xf1c45d85ab122a 0x1c6c2f386a49693 0xb340288b490cc6 0x9441a682c1059e)))))) (q (q (q (q (q (w 0x230c5a3813d11f2 0x1bec45d85ab122a 0xf1c5a286c90d9a 0xdf41da83a30506) (w 0x97c458832104aa 0x70c568890b118a 0x1c725a3c1f91142 0x2b1433488cb0d92)) (q (w 0x1c2c5a282829693 0x198c38e8b4b8d92 0xc841a18b490482 0x175c25084549693) (w 0x1c7c2be856d0bce 0x12c1ee868906ea 0x232c1a98b4515c6 0x252c39645e78642))) (q (q (w 0x19dc2d58b4d8d2a 0x1c7445d864d0c72 0x230c2f386c90df6 0x22c412a83c71692) (w 0xd1408288f91142 0x97c19081f9168e 0x179e568890b118a 0x12a42fd85451661)) (q (w 0x1fa422484a30962 0x143c408887d0f0a 0xaac1ed88a10b56 0xdf41da83a30506) (w 0x1a5c54c84489663 0x230c54cc4b90cee 0x1c7415082410cc6 0x18ec26a8b310686)))) (q (q (q (w 0x1b2437d88bb0852 0x22640238b0b069a 0x23e44a68053111a 0x53458780d70202) (w 0x242c2f38aef0292 0xcb412a8ad1118a 0xbac59b45e78642 0x179e12f88b10bce)) (q (w 0x1d5a568c5fd0c51 0xd1a577c8cb168a 0xf1c48a4a419482 0xf041a64b0b8b56) (w 0x2cea59bc2471663 0x5240fc8aef158a 0x53259dc8cb0642 0x23e406980470bbe))) (q (q (w 0x1cc446145df820a 0xdf441b8b0b118a 0xc8459d86bf068a 0x5240fc88a10386) (w 0x19dc31c8b4c968f 0x1cc439188c30c9a 0x16ac4378375118a 0x17a44508aef07ba)) (q (w 0xf04023814d121e 0xc844658353168a 0x40444c81df11f2 0x223412a82eb168e) (w 0x2b021bac8b1161e 0x1cb4391887b0c9a 0x2c2c33b863906fa 0xf1c2d587311186))))) (q (q (q (q (w 0x23145a0886e9583 0x7e42f488a11582 0x2d1c080889903be 0x2c3c446825505d6) (w 0xdd61ba86c91162 0xe4454a891d07d1 0x2a644618731118a 0xd3431d84290782)) (q (w 0xdd40a68053008e 0xcb44a684d511f2 0x2d1c080889903be 0x2c3c446825505d6) (w 0x11c48743759162 0x242c19f835310de 0x23e419083750d7e 0x2d1c080889903be))) (q (q (w 0x2c3c446825505d6 0x177c1a9433f9162 0x1bec59d83210df6 0x97c12a833f1176) (w 0x18c584433f8bce 0x158c37188fe86eb 0xe4455545df8722 0x17a63f287e28bcf)) (q (w 0xfa23f1c88707d2 0xb240df486f878e 0x2b061ed834d123b 0xafc1a64b0983f2) (w 0x19242f086a8961f 0xd0c33482370e42 0x2d141ec89db0506 0x2cee37983211196)))) (q (q (q (w 0xf644ed8a9f0505 0x1bcc4658b451676 0x1a6625c86989677 0x18aa5a0c25f1161) (w 0x5125a3c4290bfa 0x192401186a70bda 0x178435245ed8482 0x17b62f686630e36)) (q (w 0x17b2165c2cb057e 0xb2c1a682c1059e 0x16ac49481448597 0x205c132850f00a6) (w 0x211443e885b0f36 0x2c2a2f6c62d107e 0xd341ed88a10392 0x19dc2f68247108b))) (q (q (w 0x1cc4165492985da 0x10a431d89291186 0xdf44ed8b450d92 0xd1c1a288990432) (w 0xc8412a89811482 0x22ec462890b09aa 0xb2e29488b50a4e 0x12542fb87190d49)) (q (w 0xb3c0288435091a 0x9441a682cd0582 0x902028c73113b6 0x1b2438e82a10cc6) (w 0x1441a18b491676 0x2112028c3210e62 0x21161be89db04a2 0x23c432686fd0e39))))))) (q (q (q (q (q (q (w 0x219c42988810d2a 0x18b441f884310fa 0xf0412384290cee 0x24a619088cb06a6) (w 0x202c41f891b0a11 0x2164429885b10fa 0x193421486770d2a 0x1b2438f871d0a8a)) (q (w 0x1bf4391491b9252 0x1a54478864d1253 0x21f443388531102 0x19dc316883f1086) (w 0xd4c1e082470852 0xd32585c3211196 0x189c12386b1143a 0x21f4441883f0c5a))) (q (q (w 0x1a5442c885310b6 0x1c8c32684290cee 0x246c2f18b0b0d92 0x230c1768643108a) (w 0x50447c889900a2 0x35c09f8101020a 0x954462890b0596 0x149c45d8529116a)) (q (w 0x2a244e4851080a3 0x2bba165c6ff0b56 0xc841a28b4513e2 0x20dc175888c908b) (w 0xdf40e181f9041e 0xf6c5a188a0906f 0xd34446836f0506 0xdf447a804700ce)))) (q (q (q (w 0xb24166834c90b3 0xef417f818b0186 0x132406a83710506 0x8c42c80750016) (w 0x21143668837028a 0xd1c520870f04aa 0xb1247ac321068a 0x30c45084a30b56)) (q (w 0xb344bb83db0316 0xdc41a68283077a 0x2c2f680d5048e 0x190c214867700ea) (w 0x230c011885905da 0x20dc47a86cd028a 0xd1c1a28219108a 0x1c3c19082551482))) (q (q (w 0x158c54584f08317 0x1b8c1be8a2d1132 0x2a2417583748bdb 0x7e410788a1111a) (w 0x30c26488c285d7 0xa7c06a81b30c9e 0x2c5628ae7052a 0x8c023824100ea)) (q (w 0xd0410c82eb028a 0x1b8c12a86ff0bda 0xc841a988cb0d8a 0x190420486bf168a) (w 0x13540c586f71182 0x22d402885271176 0x158c4d9418b8a52 0x2a5444c88090722))))) (q (q (q (q (w 0x144371818b0202 0x2d0445a88bb09aa 0x97c19f85290a4e 0x19dc2148a9c80a3) (w 0x223417788c28317 0xfe410981b38e6e 0x2aa212fc2d507ee 0x12c05e42eb89aa)) (q (w 0xbac45a433f808e 0x94445d84390586 0xd3435f86cd0df6 0x231444c83d3168a) (w 0xdf41d583a9144e 0x29ba161c88f0642 0x20540e1886708f2 0x35c2d588d11586))) (q (q (w 0xc840928acd068a 0x22640e28aba86eb 0xdd421cc8b5021e 0x494566834501ae) (w 0xf5445083c10642 0x2b8c21b437584be 0x11e60698ad50b6a 0x1adc3bd8afb0c19)) (q (w 0x7143738a470276 0xfd42f287208bdb 0x183a3bdca6f118a 0x2034418883d0f3a) (w 0x1e7620486e715be 0x82c549833f0365 0x1dec3ce8009022a 0xa8411b88c108f2)))) (q (q (q (w 0xd141a1802d053e 0xf3c14183d505aa 0x97c1e9832106a6 0x230a0d9c4eb04aa) (w 0x183c570864f0e6e 0x20c442d883d1016 0x108c22387f10fde 0x1b7c44782350532)) (q (w 0x1bdc46084091216 0x111c4f28ade8533 0x11e6190842315c6 0x14842ed85dd1655) (w 0xa641a084790a3a 0x242c37b88c10812 0xa0c16a81b30d8a 0xf4c1908353079e))) (q (q (w 0x2b8c4b141b384be 0x148c26f83450a3a 0x22ec0d988b50df2 0x6ce447832106ea) (w 0x22ec06b890d0871 0x1afc37d834b068a 0x97c1ea88a10366 0x22c444783210586)) (q (w 0x1084131825d04c2 0xf441ff41b380a2 0x299c223426383fe 0x1408a4299907e) (w 0x2a8c39642c38012 0x1086433884286eb 0x6cc21cc35f111d 0x15e4281405180a2)))))) (q (q (q (q (q (w 0xf4c58783fe8367 0x1776023800a88f3 0x1dee1d7839f0505 0xca428e80490015) (w 0x17723cec6fb0db6 0x296a2eec14d161a 0x2a3c03a808f098a 0x16c42da828308aa)) (q (w 0xf541e783d3008e 0x1e741a8835301a6 0x149c0a4814d161a 0x10a422440d38df6) (w 0x1bac0768ab88f3b 0x9f414083be8fdf 0x195c33e89548503 0x233c393855f0a9a))) (q (q (w 0x21b444089b50e26 0x204440a887d10ce 0x231437f87371186 0xa9414148098e6a) (w 0x20361ff86a5079e 0xbbc408c4b9164d 0xb6a41fc643106f 0xd4416dc3c107aa)) (q (w 0x13ac2b1811b0652 0x1b941ce889906fa 0x22b423c877b118a 0x21661088b0d0292) (w 0x1efc04e821b0675 0x1fc443388310f1a 0x10a4222409d8fda 0x17ec27f84a30806)))) (q (q (q (w 0x17e424d880c888b 0xdb457445f9897a 0x2ec05c80810346 0x1efc397833b04ba) (w 0x20c43b387cf1102 0x1fb43f8809d10ce 0x107c30c862f088a 0x170c25184c30a66)) (q (w 0x26242fa85fb09fe 0x1b941be850b0bf2 0x16ac3bd88c50dfe 0xe7444c88a1038e) (w 0x14445683591162 0x27441f88c2813b 0x16ac142829d054a 0x1b1c36c88a10506))) (q (q (w 0xf541e783eb0632 0xd4c4c9888d0782 0x3dc2ee88c9069a 0x35c0298859116a) (w 0x23140a4814d161a 0x22c410884790ef6 0x68e02888ad06b2 0x68c2948a8d1169)) (q (w 0x1dec44c88c50dfe 0x22c41088479073a 0x68e02888ad06b2 0x1d22e1c4d515b9) (w 0x15e42c0811b0012 0xc1c14d82550e42 0x11e41fd83cf0506 0x52458681a30802))))) (q (q (q (q (w 0xd644588211029a 0x20423e7c051115a 0xb543e788c50c86 0x22842d58b131186) (w 0xa0c183888d07aa 0x100423c83fb079e 0xd6445882110346 0x1e723e7c051115a)) (q (w 0x142440388710fd6 0x15142c0889901da 0x23123cec6eb0e42 0x18c25c879d164e) (w 0x1f3c29488b50c86 0x16ac183829b111a 0xf3c46188a10506 0xfec58982d507aa))) (q (q (w 0x84423c81a30802 0x14445683591162 0xd3419485dc8347 0x1354463479d86a2) (w 0x220443388150f9f 0xf0437f85ab0e56 0x1ec15448078f3a 0xcec05d864d0432)) (q (w 0xc6417784b90e26 0xd4c4468395038e 0x40c2ee88c91132 0x1ee440388b501ee) (w 0x21ec43e886d0eca 0x228414185ab0e56 0xf3c1e983ef07e6 0x14c3ce83c107aa)))) (q (q (q (w 0x1b940a4814d01ae 0x202446343198dfe 0x1d962d584d506fa 0xa0c18388111119) (w 0xd341fb83271376 0x190c108825f06a2 0x7c045807484bf 0x1e764df81450336)) (q (w 0x22044338815118d 0x97c1e0872b100f 0x1cdc46185ab0eca 0x135439a88c50dfe) (w 0xa0a12fc529116a 0x584025839d0f3a 0x6fc0dd834d0592 0x226412f88a107aa))) (q (q (w 0x178c2ed88b5151a 0x1b9437f83190a52 0x1cd439b88c51186 0x22c410882550346) (w 0x68e02888ad06b2 0x158c12982db0699 0x226408d88c50012 0x11e41be839d0ef6)) (q (w 0x97e45686eb09d6 0x2314162c4b90589 0xc1c14d888d0e3a 0xa0c31c86770b56) (w 0xf541e788c31142 0x10041fd8b1305aa 0x96404080ba85b7 0x211c397862b15d2))))))))) (q (q (q (q (q (q (q (q (w 0x219c41887671102 0x111429987ed0fe2 0x262422a86b90636 0x17e404e84a30986) (w 0x1dec46286ff1606 0x71c2d584290c76 0x22c41ce88991142 0x27602888ad06b2)) (q (w 0x230a0e3c2ef0589 0xa74152809d106e 0x228414185ab050a 0xf541e783eb0c76) (w 0x23241a6888d0782 0x231445a80f70bba 0x11e416d877b04be 0x1b2c36486bf04aa))) (q (q (w 0x35c58681a30d9a 0x8440a680530292 0x14445683591162 0x3cc1408252813b) (w 0xfbc1a685dd008e 0x215a12cc14d0292 0x16ac3e7425f9376 0x23240e3888c853b)) (q (w 0x205414e88b501ee 0x228444085ab10ce 0xd341e083d50e52 0x18e433b825904be) (w 0x1cdc46288c30dfe 0x5240a6809d0e6a 0xd64458821104aa 0x2a3204ec051115a)))) (q (q (q (w 0x226446281c78dfe 0x186212cc39d0ef6 0x192c14189770536 0x10041fd8b13079e) (w 0x1afc12a847904b2 0x247445042598d96 0xfbc3b2839d069a 0x22042d5872684bf)) (q (w 0x210c0df88671142 0x26ec129862d0096 0x29f214ec34d048e 0x2284162c8810b56) (w 0xa741e083d50e52 0x19dc546889904be 0x176c46288c30dfe 0x230412c87350e6e))) (q (q (w 0x10a437584d51402 0x27429488b50c76 0x22c410882550346 0x27602888ad06b2) (w 0x84404e80d31175 0x95445683591162 0x1f8c544409d80a2 0x2aaa069c3c70dfe)) (q (w 0x1f943c741a381da 0x97e4dc88ce84b3 0x22b414ec35d111d 0x146028809d05b7) (w 0x2c4a04ec6ff1511 0x187a177cb2b166a 0xd241fd43198da2 0x16ac46743498756))))) (q (q (q (q (w 0xa414f824086bb 0xfbe24f862087d7 0x29aa222c02b11bd 0x149459245338096) (w 0x17e608087248bbb 0x2912310c6cf1201 0x80448f46398dde 0x1c9637a8a548c97)) (q (w 0x2a5a3b2c633168d 0x1b8c55c4767824a 0x1e761da8a9e8f1f 0x2ac23e7c6311289) (w 0x1b8447747ed8d9a 0x121e2d384868fe3 0x288a404c55d14e9 0x18dc0c5480d8dc6))) (q (q (w 0x204631b8a988317 0xa2f6c0e30bd9 0x1d14001474b8e96 0x33e3b680ce8007) (w 0x9ea3a2c7a304f5 0x1eb415e427b8f4a 0xc7e3db831e857b 0xdb23b6c7cb06d9)) (q (w 0x1fd4226436d8f9a 0x1e963fb844c8f47 0x11323d6c7fb0899 0x1ffc22647b78ffa) (w 0x11964008464889b 0x14da245c8030915 0x207c29b47cb903a 0x1f3642f86bc8a6f)))) (q (q (q (w 0x1bb235ec8610d79 0x21f43c546ed90c6 0x33e43e80ce8f17 0x1db215ec87d0579) (w 0x21f4245476d90fa 0x1f2e43e87ca8917 0x11921b6c87106d9 0x21c429b446590e2)) (q (w 0x1f3643887cc8a6f 0x1e223b4c8310ed1 0x1f943b547898fca 0x1d1643487448ed7) (w 0x1d823d1c8690f45 0x21ac425476190d6 0xe43580028fcb 0x1e9213dc86b04f5))) (q (q (w 0x21943c947a590d6 0x1e5e43287968f27 0x1f9a3e2c8650f89 0x219418f47e790ca) (w 0x1eb642887ac863f 0x1d2a3c0c8250f01 0x20943db474b904a 0x1e0e3ec87828f6f)) (q (w 0x1f223e9c7d90fa5 0x1bcc3ce47c98fb2 0x1f6622888f28f3b 0x2a1a3fac1d713d5) (w 0x1b8458247f78c66 0x19c4152871e8ff7 0xc5e16083168ffb 0x1ffe1188325068d)))))) (q (q (q (q (q (w 0x3dc400c1070015 0xbc432786989007 0x137421587468d33 0x119240ac5110a2a) (w 0x159420380810962 0x93c00544658cb2 0x1ff438d481d9326 0x207e25e85f08ffb)) (q (w 0xfec17d83071629 0xf4c1ff48258802 0x20943bd82fb1063 0x20fe25180c6906f) (w 0x210e16082cd0179 0x2ab4191802d0685 0x1e7416082831097 0x21461a4840107f6))) (q (q (w 0x215e1a083eb0335 0x216626c84d713ad 0x112a42dc0e309e5 0x2884225485f896a) (w 0x35c35b8a2a90c3 0x218e37384f309e2 0x218a432c2a10ce1 0x25ca431c92f11b6)) (q (w 0x219e390871f0536 0x21461d586f310a1 0xd1401682a10481 0x1c8438f86d50686) (w 0xc8c425834490d3 0xc1c17d82829097 0x21c61e083f690d7 0x113243dc5951321)))) (q (q (q (w 0x27a2255c4ab0966 0x12ce38485bb09ca 0x21f619284e701a9 0x223246fc0f902be) (w 0x213433048ef90d6 0x248c2e548f38f6e 0x151c2ca887b11eb 0xc841ea83509203)) (q (w 0x246e450890d8df6 0x13c231fc63f1181 0x16542e5491d8a8e 0x13d24a2c547123f) (w 0x209c49788fb11aa 0x1c7a4aac5cb1052 0x152c48f49738e16 0x26462398098923f))) (q (q (w 0x26ce2de85bb08a9 0x2f24dcc5fd15e1 0x27ae05189e98116 0x6aa4f8c3c90e55) (w 0x1fea500c88704b2 0x1f441cc4a1d8dfe 0x288638187148fa3 0x1d76370864f0eb9)) (q (w 0x288e15782b30e51 0x21263d188490cbd 0x1e9a169c3db05a5 0x18aa18fc36b063e) (w 0xab4568436b8082 0xeac4ba4a2b8566 0xfc1b54a458de6 0x291e2fe860886d7))))) (q (q (q (q (w 0x295637983ab1435 0xabe15782b1035d 0x22da158c4610c11 0x17f41b548b78df2) (w 0x299e26f850694b7 0x1c4a535c64d0e35 0x1c4a144c65b0512 0xc40054a6f944a)) (q (w 0x29f62cf85ca94eb 0x232a45bc6f3116d 0xf043954a878df6 0xd5c02785209517) (w 0x2a426080c2951f 0x1edc426865c9527 0x213632686a88cbb 0x1ea23e0c38f0f81))) (q (q (w 0xfe216bc2d705c2 0xf541fc42e187a6 0x173c4e7844a952b 0x2a5e1be89b4939f) (w 0x174254cc6fb0a35 0x15d422a4a9d93a2 0x1c2c39145758b12 0x2ab62068446953f)) (q (w 0x1be41d4810f12e9 0x2ae638484549563 0x107a4d7c9af0c11 0x2aee281850508de) (w 0x1c72561c00701fa 0x23d44674acd8e16 0x2b5637f8a0891eb 0x16543db4add8b3e)))) (q (q (q (w 0x38c4aa4adf8b3a 0x135c48e4ae18aae 0x24264848826923b 0x2552573c5550b95) (w 0x15742e54aef8aaa 0xc2417e828295e3 0x2c0e103840095f7 0x13ca582c2ff0185)) (q (w 0x24c427a4b0b9262 0x282258ac5cb161f 0x248c3934b2586fa 0x2cae33b8b278b96) (w 0x2cd617f80a70185 0x2cee0878a2d0689 0x18225a0c0a30179 0x2d0e37084070cb2))) (q (q (w 0x189a5a3c471083d 0xd1a5a4c47f08fa 0x7c0614b4d8432 0x91c13a4b4f818a) (w 0x2d4e125834e96a3 0xd12112c2910449 0x4044c042918212 0x2d5e214851496ab)) (q (w 0x79c5acc4b70b9d 0x31400f809896b7 0x78c5254b5d8186 0x2d7e35988c69497) (w 0x241633b86ff1209 0x6ec0dc82cd015d 0x21fc47387fa815f 0x193c37f899c96c3))))))) (q (q (q (q (q (q (w 0xd263798348933b 0x1c6a2ebc5d71309 0x198c38d49858e62 0x1474024880296c7) (w 0x1bec26f8149029a 0x1dec57d883096cb 0x1cb25b3cb13073e 0x23ec4784b69910a)) (q (w 0x18b459b872896d7 0x23ec21486ff0cee 0x10a44084b6d931a 0x2dbe47088c69023) (w 0x16d45b8c049086d 0x14425b9c51b0a3a 0x2dde4138b7591c2 0x52a5bcc8e90b99))) (q (q (w 0x172a5bdc353008e 0x1bfc4044b7796ee 0x277443f48098b3e 0x15741ca88cf0dfe) (w 0xe543598a0893bb 0x20a449786eb0fde 0x17425bec5550b96 0x1ccc5b34b7f896e)) (q (w 0x3b42ab895496cf 0x2e0e2148a5e9703 0x20125c2cb6f104d 0xf1c5904b6f96de) (w 0x21be178886e970f 0x10da5c4c9930a39 0x2e3628d8b8b892a 0x2b725c7c2030291)))) (q (q (q (w 0x109c3134b918aaa 0x167c59046798cf2 0x209c47d8b93878e 0x1a5c51a85d0972b) (w 0x2e565ca85d0972f 0x2e6637c810912e9 0x2e6e50486b316ed 0x94a5ceca410481)) (q (w 0x19b43914b9f8592 0x2e8e19383509743 0x2e7a5d2c4e10a0d 0x2e7e0df834d0096) (w 0xd125d3cb850b8d 0x20645b44ba98df2 0x284a5b4c8c70cee 0x1b40a24a138dce))) (q (q (w 0xb3c59c4bab81fe 0x2eb61e088f49673 0x1d925d7c4df0a39 0x1acc5ba4bb1848e) (w 0x2dd62e787f5104e 0x2ece32684a30d49 0x172a42dc40910b5 0x151437e83b98772)) (q (w 0x18409d4bb58e3a 0x2ee633e8726976f 0x2eee09081270e9d 0x2ef63fc844d102a) (w 0x19f421284870915 0x189a243c8fb11c2 0x2efe28a848b9256 0x209c5e0c8fb1565))))) (q (q (q (q (w 0x2f1625a8bc38b9e 0x2f142e786b31709 0x21ac2004bc5896a 0x252c3494bc7840e) (w 0x2f2633b8ab31297 0x25fa5e5c4b50b8d 0x17f43198bcd8812 0x7c40b94bcf8dce)) (q (w 0x20425e8c1c1037e 0x1845974bd380c2 0x2f5e15f825297ab 0x1c825ecc7e90891) (w 0x1b1428d4bdb8af2 0x2f7e4be84f697bb 0x276241bc213106d 0x13540c54be18766))) (q (q (w 0x2f8e0858b3e8317 0x2dae37f8b6b10d9 0x13ca4f6c9ed09ed 0x18c43054be58812) (w 0x136c5bb4be78bfa 0x2fae2cf8ae697d3 0x25da5f6c82903a2 0x2fbe20083fb06e6)) (q (w 0x2fc627f802f0a05 0x29d24e1c0711385 0x2fce1a08345064a 0x16645254bf58a0e) (w 0x244e29489129497 0xd023afc75f0105 0xec43904bf78462 0x2fee0fb814897f3)))) (q (q (q (w 0xd025fec3b10e3d 0x161c3914bef97de 0x1bc40d94bff8de2 0x146c24a851c8367) (w 0x300e03981449803 0x11bc2824c0583ea 0x198c30c45058a06 0x182446e8692980f)) (q (w 0x1bc40818a7091bb 0xfda538c4df0a4a 0x7442e54c0987a2 0x2d8e3778b629817) (w 0x2b3243ec0f510f9 0x16c44cb4acd8cc6 0x2c7e3778b1e932f 0x26e2606c6d30e35))) (q (q (w 0xbc457649b98c62 0x303e272851a95db 0x1cb2608c9cd0fbd 0x2340634c13924a) (w 0x12443504c15898e 0x1a1c3504c178d52 0x306e12a86489833 0x30761018101032d)) (q (w 0x259e084852512cd 0x1ffe37b80f50ffd 0xd5a60fc32906a5 0xcc43e64c218df6) (w 0x309629c85c09847 0x1254613c04f086d 0xd4436d851b0a3a 0x53224ac6fb069a)))))) (q (q (q (q (q (w 0x1b6c1a841b18362 0x15e437884fe9853 0x42437c83469857 0x11c0248b88985b) (w 0x11442e04b898df6 0x29e637d8a78985f 0xd1a618c1091489 0x512619c3210dee)) (q (w 0x59c06a4c35840a 0x5ac1bd416789d2 0x30de1188c3289d3 0x30e611883230685) (w 0x111a4a3c2f7128d 0x95e3b2842904ae 0x1b8c2aa86ff11d9 0x18ac15c82489877))) (q (q (w 0x1bfc5934c3d8c4e 0x18dc33c4c3f8aaa 0xa0c1d28a9e8cf3 0x37c077874e953f) (w 0x310e2aa8a309883 0x311627180fd0ea1 0x265e2b684e5132d 0xf644ed8ba10505)) (q (w 0xdcc0b94c4787b6 0x312e1b782829893 0x313638f871b054a 0x26c2624cc490371) (w 0x1c524d8c6ff072a 0x7542e74c4f8726 0x4145204c51896e 0x3156295814898a7)))) (q (q (q (w 0x1fda62bc5270a31 0x24ac28a47f789aa 0x282262cc4290eca 0x2cfa62dc55d0722) (w 0xa5c1374c5d820a 0x31861e98b5298bf 0x352631c59f0e55 0xf4c4c14c658d8a)) (q (w 0x9da634ca2718cf 0x72c4aa4c6b80a6 0x31b2637c55718db 0x31c62ab8c6d8b3e) (w 0xfea639cb890299 0x4141a04c7583ee 0xdd61ba862898ef 0x1c9a63cc4710839))) (q (q (w 0x142263dc6ff0b32 0x149c18a45098aaa 0x30260fb8c0898fb 0x31fe37b839b1871) (w 0x19c2640c06b0289 0x53223bc477054e 0x171a641c06b0a56 0x1c7a642c4b50b32)) (q (w 0x5ac06a4c878b02 0x322e22c85689913 0x1472646c327162d 0x14c4e04b8b9716) (w 0x323e33487209383 0xd32648caa31565 0x259a649c14d07ea 0x1bdc5f049678df2))))) (q (q (q (q (w 0x2b363778acc97c3 0x307264ac6fb12b5 0x1bdc61c4c1d8752 0x1f662b887d89873) (w 0x2b0a34cc63d0d31 0x1b841444ac38df2 0x26c637289b08513 0x27ba518c6e31461)) (q (w 0x1be459d49ef8dce 0x21a637988689677 0x20da5fac6f917e9 0x1b8453748378e6a) (w 0x121e2d3848694df 0x2dd2570c1dd15c1 0x1403c4b758b32 0x113c267407780ee))) (q (q (w 0x1c08e407989a2 0x138c5614117822e 0x133e37387f6823b 0x2772268c59916d1) (w 0x129c24347f78dca 0x129e1148a54890f 0x27762a385530899 0x17f410e86e90c19)) (q (w 0xedc58889709587 0x25c63788587021e 0x66a588cc2309ed 0x308e3908b6988ee) (w 0x325e334830b0d51 0x18322ffc5ff0db9 0x2634521883b04ae 0x135450988051016)))) (q (q (q (w 0x1c8212bc6e70bfa 0x4842894c9988e2 0x2a64dc42909ba 0x10a43134c9d80d6) (w 0x1c82650c5fd193f 0x9ca651c669076a 0x46a652c06b049e 0x144a653c009000a)) (q (w 0x6c3e04ca98852 0x24bc27a84f10e2a 0x1dbc078401b91ce 0x3d40a440f18e82) (w 0x1be45ce8c2c8edf 0x8440a747c18212 0x166445d4b9d8a52 0x2e666348b989957))) (q (q (w 0x222e44581e11121 0x222c0e581d51111 0x222e49088d09113 0x2486261857f0bed) (w 0x32b615682b90d2d 0x30aa5dcc6b31771 0xa2c4794caf8a46 0x312a479c6930d2e)) (q (w 0x6540cb82cd0546 0x1462625c1bb1292 0x7f40dc4cb18092 0x173c22c85ca9967) (w 0x1474026800a996b 0x1cc07b86fb0182 0x264445d888f111a 0x1bc428184ff17e2)))))))) (q (q (q (q (q (q (q (w 0x32dc26f88ba996f 0x223c29288ba996f 0x32e465b88c49973 0x1514275856902ee) (w 0x18ac3228b508ad3 0x102421d843f1182 0x230c44684f700e6 0x231c2b488b5111e)) (q (w 0x255c410828505ce 0x128c348847f0f46 0x1aac2e585cf196a 0x15a615982d50d62) (w 0x1a46035824f04e9 0x20bc3ee856907d1 0x1eec470898d127e 0x23540eb87b90f7e))) (q (q (w 0x1c1c43d88cf0e5a 0x15a61e3859f0e56 0x1eee4ab84070c11 0x12b430484610b99) (w 0x1a0c1108957080e 0x230c32288c10d02 0x1f8446d882f122a 0x173631783e90fba)) (q (w 0x22623dfc59f18a1 0x13e40c088b514e2 0x231c23084631176 0x24bc46d88e10c12) (w 0x20cc41488270f12 0x230457484070f7e 0x75c46182f30c8a 0x1ac4355887b11aa)))) (q (q (q (w 0x18bc46788c5111e 0x1cb4159827b0f62 0xf1c2cf872b0e0e 0x1cb42e682871726) (w 0xcec38386b110f6 0xd6c1ac88a70ad2 0x167c4ca872b0d56 0x2b4a203c3c703ae)) (q (w 0xdcc06a8141171a 0x1bec273835107ba 0x209c47088c71176 0x2c44683290f7e) (w 0x9c403880730496 0x6741ef82d504ee 0x32942cf83c711aa 0xc4413b4463911e))) (q (q (w 0x1efc461888d00e6 0xfa43f0882f0cee 0x864447840708c6 0xd6445385690676) (w 0x1cb44ca81d706b6 0xf1c2cf872b0d56 0x1cc628888c880f 0x6b401d874e88c7)) (q (w 0x3a40bc80db0356 0x6ac01d81ac81b7 0x322c06f8c4102b6 0x1e8c3c1882101b6) (w 0x173c65a847f089a 0x20bc3ed878b0b96 0x26c0d640e98fc2 0x26e3c0874b02b6))))) (q (q (q (q (w 0xb9c41987a904b2 0x514100888d18a2 0x1ea20adc89903ae 0x223412c82e70136) (w 0x56c23180731066 0x75c07680df01de 0x231c097409b81ae 0x1d340d581ad0076)) (q (w 0xb9c06a87a902a2 0x964064832909c6 0x1cc419800b111a 0x75c231807100d6) (w 0x32e201dc2b3111e 0x22d401d814b118e 0x3a41f482b30136 0x23540eb89c7111e))) (q (q (w 0x1c1c43d88cf0e5a 0x1cac1ad840701ae 0x56a01dc3c70b3e 0x36c64580df01de) (w 0x11fc3d1844d1042 0x118c2e585cf196a 0x20ac1f482b3111e 0xd6c01d87df0f1a)) (q (w 0x21ec467872d03ae 0xf1c2cf872b0e0e 0x229a01dc40701ae 0xee01d809b86b2) (w 0x36e3a587990491 0x36a074c0cb06d6 0x6bc066803d807a 0x33631180e90356)))) (q (q (q (w 0x30206dc31b0675 0x2a7c3518099093e 0x3a622786ef0cc6 0x1b9437f884d0e25) (w 0x912097c8c50e7a 0x10ec31540e981d2 0x1ba431985fd0c1a 0x2204210887f11b6)) (q (w 0x5e634586a282b7 0x8b4119866301d2 0x92c097815b1182 0x9dc13a8219048e) (w 0x12d444688c300e6 0x173c2a284a318a2 0x171419683df0b96 0x20bc43f88e70b3e))) (q (q (w 0x26c1f482d5110a 0x221c2f4835b111e 0x3a60eb83c70076 0x4be32284b51185) (w 0x1ec406680db04f5 0x103421d82f30c4e 0x28ac305860d0516 0x12d425b85fd02b6)) (q (w 0x221c3ad82590b3e 0x2204210887f11b6 0x4bc46086e90c5e 0x1c0c0ac836c819b) (w 0x18243f2827b0cbe 0x10ec3d887b30e8e 0x28ac31582f3085a 0x1cc13785fd048e)))))) (q (q (q (q (q (w 0x12d425b84ad111a 0x86419782870446 0x4bc46086e9019a 0x2204210887f11b6) (w 0x3a42e7862f05aa 0xd6c1ac809b111e 0x22142f4882f07d2 0x167c1e3803b110e)) (q (w 0x92c1a9403b83ae 0x1c8c54f86c90daa 0xd4c1258282819b 0x36e36486d50e16) (w 0x17f433b863106e9 0x804039814c81d3 0x1e9c3cb824882b3 0x223c0ac888c865f))) (q (q (w 0x16644aa41599132 0x164c2a38b14880f 0x2c035814c88c7 0x17f45e6447f9386) (w 0x15a60f18af089f3 0x2a622e6c39d158d 0x198c354462389ce 0x1d362378c988cbf)) (q (w 0x1c7439087090b19 0x1e0e36a89a08f03 0x66a3c5c2db114d 0x18223c6c2a7054a) (w 0x1b341a847a995ca 0x20842b347b18db6 0x10dc28c45678f46 0xa9414d83fc8f67)))) (q (q (q (w 0x4b6001812c8f7f 0x275a078c0cb01e1 0x44428347df880a 0x49428847e18df2) (w 0x1bfc47847e58b56 0x213633b899c9043 0x1ca446785a515d1 0x195e32b8956932b)) (q (w 0x2e724d0c4231371 0x3fc0a249c3820e 0x2b1e02888a69457 0x52a569c0f70291) (w 0x29b406a4ae581ee 0x1f0619087c094db 0x2fc2578c4df195d 0x2d462bc86f109be))) (q (q (w 0x327a5c9c9930a35 0xa4c3054b9d8d62 0x6d40cb428d851a 0xa4e15d8956836b) (w 0x2f361bf83890f55 0x18c44264c8b93ba 0x32661c78956909b 0x2baa561c4091585)) (q (w 0x264c2904aeb8852 0x1afc3678342995f 0x14745b88146996f 0x11c1348252828f) (w 0x13e027851c96e3 0x2bae470898d15d5 0x99e13582670c35 0x95a135c67b12ad))))) (q (q (q (q (w 0x16645e2467b8c76 0x32ee2a48ae8978b 0x26e265ec3c11041 0x1adc64f4cbf8852) (w 0x22044e38421118e 0x2f0a660c59918f6 0x1ca2661c59f03a2 0x2d8633b86ff16c2)) (q (w 0x28f63048a3d0885 0x255a662c1030291 0x284a328c6530ca2 0x33263888cc7942a) (w 0x327a665c9cb1565 0x332c44086b70842 0x332e21486771566 0x10da666c0670299))) (q (q (w 0x8943044ccf809a 0x1a0439342258c1a 0x169c3fc4cd18b3a 0x137626e874699a7) (w 0x1c0e38183850e25 0x335634b828b0d25 0x29325dccbb912ad 0xc6c1b64a4d8aba)) (q (w 0x335e1ea83fe86db 0x1ac41238b3111e1 0x2fe2598cc9f0c5a 0x1a925fcc7350b02) (w 0x25144244cd98992 0x336e35886289093 0x2c8266ec6771566 0x23544634cdf8782)))) (q (q (q (w 0x338e0388a2a99c3 0x339615a82bb0c51 0x3312673c1070295 0x10244964cc58406) (w 0x33a61948a62925b 0x29e2675c4370a41 0xedc6434a798a4a 0xac42784c878e62)) (q (w 0x1bf439342b1881e 0xea442b4ced8e46 0x10944eb4cef8202 0x80c6774cf18816) (w 0x337459b8b2099df 0x1bf45458350966f 0xf3c5944a8b8d92 0x1e9a679c3511653))) (q (q (w 0x1c1c4f842d985b2 0x1214382844c93e3 0x1caa67ac72d0e56 0x1fe267bc70706ce) (w 0xb6267cc55f0a9a 0x10ac67842d985c6 0x7e444842e3880a 0x224636886168857)) (q (w 0xd02678c0cb0259 0x1cdc1774cfb944e 0x2e7e1ea8b9e99fb 0x3c22fcc6f70bf1) (w 0x1d143e840f18256 0x33fe1878cd68fa3 0x289a48bc9171951 0x199430d4d018496))))))) (q (q (q (q (q (q (w 0xfda681c645045a 0xe7c4a34d05928e 0xfec1e789469a0f 0x251c4184d098802) (w 0x20c6684839f0ef6 0x6fa685c5fd0c15 0x1832624c0ad1892 0x10ac44b4d0d8bfa)) (q (w 0x1cc0a7442b930e 0x261e327860e912f 0x343e17c83050505 0x344637b82311435) (w 0xd04310822919e5 0xf6c1ec82829a27 0x30f62fe8c3c9a2b 0x341266bcd0719ad))) (q (q (w 0x3bc6784d0582c2 0x2c5e3638b169a0f 0x312a68bc2291435 0x1c0429b4c4b82be) (w 0x2eec23e844c9a33 0x3942e78945196a 0x32da072c5990266 0xc84679447d8452)) (q (w 0x25161a086210452 0x92c5ddc3db0699 0x260a68dc9db196b 0x347e4ed8d1d9a2a) (w 0x1cd40ff8cd71a11 0x92c513862099af 0xa0a690c34d1196 0xc041e84d2386f6)))) (q (q (q (w 0x98a63acc750802 0x31d41d7839f128e 0x102c3ef42638e6a 0x25d45208d1e8fbf) (w 0x11f263ac3210de6 0x2b0468a8353145a 0x347e68a834c88fb 0x34964ed82c104dd)) (q (w 0x236c49785fd0561 0x3b421581448563 0x12f42fb4d2781ae 0x1cdc5014d298e62) (w 0x345450c82829a57 0xf5439b89a49433 0x34161ce8d04934b 0x33e2696c67f0d29))) (q (q (w 0x13c406f80ef0e8e 0x238c28740ef89ee 0x1bbc44848e38852 0x22465b186450cc6) (w 0x329434883d912ed 0x1ccc1fc469192d2 0x11642214d2f861e 0x2bd417b839c9a63)) (q (w 0x34ce1018d099a12 0x57c4ba86c50ea1 0x1c4456800b145a 0x8146408ac1028a) (w 0x331c4604d359142 0x158c1c88c37136a 0x52269bc899115a 0x34d469b4d3983f2))))) (q (q (q (q (w 0x34544654d35917a 0x28b41a082290c42 0x7cc4568d3b9582 0x34fe06b85911a7b) (w 0x350644c80e3111d 0x16ac69a88a11a7e 0x135406b85910b32 0x228a69ac599117a)) (q (w 0x22fa44dc89b1302 0x34f445588a398ea 0x2c244ed489b9136 0x242c1a288c51a82) (w 0x22b4450832101ae 0x22ac451889e917f 0x16ac69a889b117e 0x226e2c880d70b32))) (q (q (w 0x34ea44fca350d2d 0x236c68648a383e6 0x3c443f84110032 0x13541658a89024a) (w 0x1bfc0bb8c371182 0x6606b8981118a 0x2d144658a2d0369 0x290468e8a2c81e3)) (q (w 0x15fc07886bf0c42 0x228c2dc85b308aa 0x3c619088a103e6 0x20a406583810035) (w 0x2b9c5bb8a090d06 0x155437f84d5187e 0x223a00dc3e30862 0x6c0e181e918aa)))) (q (q (q (w 0x231400c80f1117a 0x35c28584eb1302 0x29ac46240199136 0x17943048a8b1216) (w 0x236c4428d370bde 0x204c40c81450296 0x1024471850f00a6 0x13542fe83210852)) (q (w 0x33d200dcc371182 0x23ec678874f078e 0x209c49980410562 0x292c2ab8b771052) (w 0x6c62a88bd0386 0x350407180eb01ba 0x13ac46080191132 0x30dc44d84d50a16))) (q (q (w 0x394287401981ae 0x135440c882f11a2 0x6600c88ac8037 0x22c445083d51a41) (w 0x344a071c5ab01ae 0x29da072c3210752 0x33f44618a13142a 0x231461b88c10422)) (q (w 0x8a467d41b5948a 0xac61908cf3168a 0xac40e18b250c41 0x158c0da88bd18aa) (w 0x1bfc07288991a82 0x13ac4588a45118a 0x38c06b84d50a16 0x2904679884481c7)))))) (q (q (q (q (w 0x38c45640e58642 0x6d66308a2681c7 0x238a00cc01901c5 0x5142d580530812) (w 0x230426a820501e2 0xf1c45040e3986e 0x15540e181ed080e 0x13ac07188bd18aa)) (q (w 0x38e4c088c50a16 0x3262158c1250595 0x28243f883c50786 0x15542178463080e) (w 0x22f42cc83e303d2 0x38c44782b101e2 0x260446088c50dfe 0x38e00c84d5186e))) (q (q (w 0x22840f9847d12d1 0x93c19085910b56 0x34545168d1681e3 0x2cdc461438187b6) (w 0x321c57f88850787 0x234446288171032 0xe0445081250562 0xd4c1a686bf0d92)) (q (w 0x93c19084d501e2 0x86446d8d0a81e3 0x286c32688131182 0xedc06688d11a22) (w 0x2b144628545024a 0xe0457784071142 0xd4c1a686bf0782 0x3c445e859903d2)))) (q (q (q (w 0x42c447800b049e 0x64071810101f2 0x2d32066c3df0642 0xc8469b84f91216) (w 0x38e26a8c371182 0x13545258557161d 0x8a462f8cb681e3 0xcf619e8d248703)) (q (w 0x10c6460821909f1 0x231419e8d111436 0xe0468a88a10bbe 0x25a412783530d7e) (w 0x41407a800b00d6 0x2a9a19ec32109aa 0x1e1a1c0c6ff0722 0x103e2b0840f0102))) (q (q (w 0x34545a589831a45 0x286c08a822901a2 0xc842758d1b147e 0xe04462890b067a) (w 0x275a08ac4d51132 0x4c0a98489006e 0x6ac0d784f70e5a 0x96449788850276)) (q (w 0x206c40988190efa 0x170c46885610a9e 0x22842d583c7024a 0xcf444781db022a) (w 0x1354066889901c6 0x138032 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,216055242866692),(9,448185375617299424892437405748),(12,51081395991765378954330133),(13,129660873245405478073344021),(29,436884902009806879),(30,1697280620208058392580),(39,9076770979996205637767),(40,1843241),(59,92369178460297),(60,131956429430928),(77,11274821685),(78,1720443782971269151),(87,67102983767833649421090950),(103,124824616366432827151122451),(105,37782141889192951520952351),(109,139105066647721),(114,135256306262164),(116,508962289538809894),(119,6896328785313374373865621870256134),(120,35062427829034446907219988),(139,954862087519273109),(142,1026939476591943827),(150,1106912743459221716996),(151,1049464618600898641),(163,609131789255712106103094583444),(172,972870430123819024),(173,14130660868557658964004),(179,986386185466314899),(188,72846488539933675269521582),(193,837758051981418645),(197,508954592353239062),(209,4612068869479718101021),(210,5760439563852157033776580529463316),(216,8228220739408004063368),(217,9335065929974743187604),(218,9076667382909178888361),(227,562997787881807901),(274,59156568563266547544185103954687098884),(299,31435797966662248050491433),(300,3547423),(303,37783433390988083551780924),(305,76472859994746112152166553),(307,8707894634869595381927),(309,34156249986664490223484972),(317,216057927548972),(320,1135011022027219100),(324,14020088513049668231213),(326,107598678058756990325727277),(328,9002970478057132277913),(329,33551012259561783922475052),(332,1616849445528829960),(334,10200981545),(343,86441664311034065799340054),(344,4612077876679308206105),(350,124825649438156246720233486),(353,954848893111279751),(354,1724926491542208543),(357,4612077876679308206102),(361,8781442908838572581009),(363,1819489987478298665),(364,1783457341564592145),(365,12080840745),(368,1153027620096835759),(369,3320805793169309999122),(370,8191210148874247463057),(373,4612077878328240087065),(375,1153054008711487648),(394,1013428676367425684),(395,8855301951524280041616),(396,9261364533069014925476),(399,2324523968508660645906),(407,2140029502325107515398),(415,6494006103054195196039),(416,103366241058964),(420,9445872482560035258516),(422,1556646),(426,99517413433477),(430,1720443782971244575),(433,62870636594538024132477063),(437,1612345847780139015),(438,126035017979635242799374362),(442,4058752124459726389286),(444,9076897086833086128283),(462,106115557081245),(466,139100905914525),(476,4501442454832206561312),(481,1720571886343880798),(488,106115691282591),(491,972883633055670408),(497,4612122915425703477313),(501,125355601207437),(503,131401304367238),(515,287231408959926647997627367444),(519,19275854672725841474703588600423022609),(528,3449191),(533,725163659088871452),(536,68914859666052924194832404),(540,10201079849),(546,108313439240333),(550,224306412503116),(561,287231408923033159851550441492),(562,15385147562957692182545),(571,131957302001805),(572,140750441799840),(575,7969754636151019479186),(579,227056735150159),(581,1544795152307732550),(586,14497276094),(595,1139516820744937641),(597,1837530776884428881),(601,1139531116677685405),(615,454911396824776726),(616,508960090045956158),(622,1787976886391980036),(628,75564874335441879278280851),(633,1531274456545656852),(636,35062686146501874765037588),(637,287231408959917638049996210196),(640,990910679573102740),(642,9002984002601856114836),(644,102763306875732796166021140),(652,122060287959238),(655,103366240837765),(665,113260906021007),(667,126035018123768025208995866),(691,29017651170518961356374044),(692,12987070831177568362525),(698,139103053660317),(737,35062317171089103640510484),(742,9445746381770133455005),(746,12544348967910376710169),(747,76473782561664169179316385),(750,968391031027835033),(755,4612068869480053448724),(756,3547457),(758,17282012679044234912215606724978196488),(764,8449478080004806123673),(767,9224480056518830080178),(781,1062977070777794724),(784,135802303979668),(785,122060287959187),(796,9335097462319832473764),(799,125351909728297),(805,7674552683927042113669),(808,34156176249234388490338350),(811,309519165997544756920166334510),(814,33853944789827131569438764),(815,77380587593332633129058480),(825,633901471333153050184327495884),(828,196820165476431),(829,3726656681889508130857),(840,1044928032954065031),(844,13577366650332836798481),(862,15790962430028167135282),(865,124806717800596),(886,14905527722239253446708),(897,14020088509751603191861),(912,1153060608667254972),(914,8560320698775009263749),(928,213856219611140),(929,869298093987987615),(930,213858904293420),(931,218254266122244),(932,11400650838089163833364),(933,222652312633348),(934,1153060606586691772),(935,224851335888900),(936,945855437886095507),(937,1878051627853185044),(938,15532680978203457241108),(939,864796144500588702),(940,35062427851553545898213396),(941,3547445),(942,1711436585461653596),(943,14315015698960621871108),(944,3219725),(946,196819360079910),(947,188022327074841),(948,3514641),(949,3547409),(950,124826092160020613624643610),(951,972877036053012627),(952,7010478906672380321934),(953,1153060608666992819),(957,139101174472878),(958,3547417),(960,5192923329947888899567644306800796),(961,1153060608667254963),(964,3547421),(965,12080971928),(966,8744747577974843482260),(967,12544348966810663755796),(969,3252517),(971,3252519),(974,1153060604975915181),(975,9076811512392852226209),(976,3547433),(977,213861052039244),(978,216060075294796),(979,217707194990636),(980,287234733948715503539032981512),(981,224854020571180),(982,220458121805900),(984,1728702),(985,999917878962143366),(987,222657145061452),(989,484581366492113012503547223543379197804588),(990,2941257),(991,9445800424966601416864),(992,8412674663849263308932),(994,3252537),(996,3350841),(997,124826092304153396034289690),(998,15385134060406556999730),(999,563012082606768166),(1000,19345063877848428137775132),(1001,3350845),(1004,9445872508950864920789),(1007,3320796782121629925382),(1008,8117526774614708363397),(1009,14130498728526183006240),(1010,1540278906819698713),(1011,3252549),(1014,14161346694),(1015,12544348966810663952413),(1016,37783433323428041827393568),(1018,549492486222389279),(1019,4612122919272450531357),(1020,217709342736460),(1021,14020088513050473963580),(1022,633901773896676373164203933900),(1023,1031423831812808851),(1024,959350843269857414),(1025,117108257235078),(1027,210562785665106),(1028,563003283292282909),(1030,37783433354950489835978772),(1032,508954589870039048),(1034,14648255077280829849604),(1036,3514711),(1038,116009819324548),(1039,77380144799411771899838671),(1040,210015110438974),(1041,192970331111500),(1042,1153027620096704657),(1047,3514721),(1048,1153060605781156000),(1051,139103321989265),(1052,3449189),(1053,3481957),(1055,6493974569610130817105),(1057,7047444454062500708488),(1058,1108019661638115476),(1060,58488547110658666822460959487942819872),(1061,9003038032051945513128),(1062,563012082606784560),(1064,77380587534764394274947232),(1067,564567155771003225575670390932),(1068,3136320334185749331972),(1069,12544240884268098887705),(1071,12101573076292473487368),(1072,31435650392705808942235656),(1073,1032498818955718821412696924228),(1074,1080994217999302821),(1075,77380587606836832189685934),(1076,77380587534779238151790760),(1077,106115355779217),(1079,96718234826097955610812433),(1080,869298093987987519),(1085,210013231210558),(1086,968373436022988947),(1092,711654512695975969),(1093,1589822351347458070),(1096,77380587593330983257538729),(1097,689132662241525788),(1099,7969754636150751002769),(1102,117658348167263),(1103,13023910283276955811888),(1108,88521223381022),(1115,134702322122836),(1123,188022797295698),(1124,84122438606985),(1125,16510337205),(1126,846776247090651269),(1127,210015110283326),(1128,1540282755446382614),(1129,6383316631413488566420),(1130,210013029818430),(1131,1098981675118002228),(1132,846774596413595733),(1133,3416421),(1134,2353039321721917269672125079879748),(1135,968373436358566035),(1136,3383639),(1137,3837346153530818854920),(1138,3468379736411123925000),(1139,3416445),(1140,3121505),(1141,309521886338974382107604516944),(1142,309521886338974382107604516896),(1143,106115355779088),(1144,210014909112382),(1145,61147003104704681136616215439278194764),(1146,4612122919274463871008),(1147,123710025072799),(1148,99516071190662),(1149,3383679),(1150,3137917),(1151,37783211921961261162004511),(1152,436899197338763296),(1153,3121521),(1154,37783212016548400826384464),(1155,119858781192347),(1156,194071185047614),(1157,16443154556),(1158,118210453479583),(1159,1013428674085724296),(1160,1612349146718314566),(1161,8302025742199402438809),(1162,34155622684767196247621664),(1163,187472571678742),(1164,88517129011230),(1165,118210453479454),(1166,12544308441011691626564),(1167,1585320401255530525),(1168,77380144799411770892746909),(1169,3137889),(1170,1724931989905735712),(1171,12654988898856275050516),(1172,9335151509363249086587),(1173,2941271),(1174,107598678058756989453492260),(1175,3416405),(1176,2892117),(1177,29319919527919614859722784),(1178,3137845),(1179,14429962418),(1180,210015110414430),(1181,3449173),(1182,16510238783),(1183,3514709),(1184,12581116359116990316576),(1185,210015110414398),(1186,869298094323605652),(1187,106115355779241),(1188,8191070527389791625358),(1189,14130714927699797540944),(1190,84122639433780),(1191,9445872508951536042172),(1192,16980549716),(1193,1855536379099480096),(1194,287231409033736142290602426388),(1195,3320765255823988736044),(1196,16980549684),(1197,135251876978823),(1198,1108004270018969683),(1199,1098981675319402643),(1200,1098995419684708499),(1201,117110136283270),(1202,9445872513898734166197),(1203,990910129817165977),(1204,12752068743),(1205,106114214781063),(1206,16510337171),(1207,891805644482478215),(1208,1153060607123431581),(1209,9445872510600199241915),(1210,134153036538004),(1211,105015844151461),(1212,9445872508950931939516),(1213,2793781),(1214,103065206253218178899132484),(1215,2353017036080758018233946767392788),(1216,139100368904340),(1217,12752117929),(1218,76473782561672966145056988),(1219,881451091183207301929778053156),(1220,123709890928846),(1221,1013428677844189343),(1222,3383655),(1223,1607842248153153574),(1224,887303695062114436),(1225,1728678),(1226,945823973447241348830204362783),(1227,1139534415481462938),(1228,77380587521269540660576461),(1229,77380587593335931865440432),(1230,37783101322570960462135344),(1231,16040648878),(1232,196825936961637),(1233,9224371956933029240979),(1234,8892344059558377029791),(1235,77380587593332631719485609),(1236,14094852755069543628822),(1237,14429864102),(1238,9445872482559699689625),(1239,115154464449364470646194244),(1240,1711436584387518493),(1241,122609976574111),(1242,1711436585662906428),(1243,14020520860264573075516),(1244,196820165500998),(1245,869298093920936096),(1246,707149264137011332),(1247,86321931657350),(1248,118757523628041),(1249,8301994206003068993669),(1250,1540284404713799750),(1251,3449175),(1252,3137879),(1253,1724930340168548422),(1254,3449161),(1255,31435650401713008196976648),(1256,1589827848435712008),(1257,31435650401713008331194376),(1258,12544240880419607183380),(1259,3320765255821304053764),(1260,1099004215777730733),(1261,139100905971886),(1262,1837521980522930254),(1263,13023964333070359429180),(1264,309521886338924839761984585760),(1265,12101519014403300991001),(1266,2793801),(1267,8560081976655388745861),(1268,53199119357155448965939336),(1269,435807185773826451725500874887),(1270,7221379653189542463486212480466964),(1271,126034501659974905484714052),(1272,210013029621791),(1273,1724931989905834064),(1274,3121495),(1275,139100368904339),(1276,139100368904325),(1277,12544308442110800461844),(1278,12544222866021097578525),(1279,1585329197751713824),(1280,115758115495227372037423126),(1281,1153054008711315613),(1282,1535780805556273184),(1283,1585329197751697440),(1284,309521886338924840862301519904),(1285,3514697),(1286,1544788004811014176),(1287,1153027619291390109),(1288,12987016787982039646225),(1289,1531279404817883218),(1290,3121493),(1291,940937193163764738970586939412),(1292,8191138089630942093469),(1293,134153036538020),(1294,1711436585461653564),(1295,12101573072442370629640),(1296,14020088509750529458235),(1297,210014908588079),(1298,107598936367221066481573956),(1299,106115557138606),(1300,103366240018453),(1301,720662262310830213),(1302,103915996954781),(1303,14020088509750529646652),(1304,15385147558010427047996),(1305,3481969),(1306,3023201),(1307,31435650392705809076748320),(1308,12101573074642400837702),(1309,287231408701640696420439924756),(1310,287234733948715503539704086596),(1311,1098981675319574661),(1312,1098977826827509908),(1313,3481929),(1314,139101174407316),(1315,13134604257418583777348),(1316,102762974748764479068676164),(1317,12986944724889839869981),(1318,12987070831177568067609),(1319,1585389670891225120),(1320,1126004373065261210),(1321,3579082729299630407712),(1322,139101174407332),(1323,66497856775239681491239059),(1324,62870636653085369849487502),(1325,1612345847981465607),(1326,1544788004810915872),(1327,29319919505397767626555414),(1328,72845455256526777146785932),(1329,7748434239113395339411),(1330,117108659953811),(1331,9003002018100078477460),(1332,3579060210201176481821),(1334,519992851986659190216787656851),(1335,940942028867007175288410374204),(1336,1139528917520195737),(1337,972864941223780500),(1338,108312969494662),(1339,114852565098911132782731356),(1340,122060220833945),(1341,114852565098911132782338093),(1342,1585320401322639391),(1343,96718234826099057001496593),(1344,623995531359238162279860240532),(1345,13577871053491706593328),(1346,9002984003701568995476),(1347,14429962421),(1348,1720442133703827487),(1350,4612235505416387600413),(1351,74357129229057802643062919),(1352,1026918033095172228),(1353,72845418376549429549342860),(1354,1153027620096835743),(1355,1711471770639171676),(1356,122060287959250),(1357,9445602264933125587089),(1358,31435650392705809076453384),(1359,76473561164703735578198173),(1360,12101573076290661130248),(1361,3137895),(1362,309521886338902317915691253780),(1364,4612068869479717904409),(1365,4612068869479717904404),(1366,12101532542244747280389),(1367,12953370783),(1368,117110941851805),(1369,210014909112414),(1370,210015110439006),(1371,210022828056670),(1372,139105066926284),(1373,73752887684684622807072900),(1374,23576857594774246954082331),(1375,3137893),(1376,122057536045215),(1377,13134550210373489172521),(1378,105565935476894),(1379,1843368),(1380,1535784652907249672),(1381,13171538285660035973180),(1382,9445872508951535780027),(1383,725132322940837952),(1384,1612349146718314534),(1385,972894628239057043),(1386,37783211944483109401493536),(1387,107606942200102011332231188),(1388,123709689569425),(1389,99516339626118),(1390,37783211944482007742152735),(1391,222657614962764),(1392,35062427860559644097486873),(1393,135253286338695),(1394,972894627769245832),(1395,12987070831177568526368),(1396,499949041762123820),(1397,1860043827017605158),(1398,13577312605488242237457),(1400,1139534415213011140),(1401,107598678058756990325923876),(1402,1153027619291398301),(1403,1612356293946572870),(1404,1556519),(1405,132504104681649),(1406,9445818439364976574623),(1407,3481959),(1408,77380144799408473029337248),(1409,9445602263833278390417),(1410,72845455265533976401526924),(1411,16510238759),(1413,1589821251701473300),(1414,118757994471557),(1416,69292905601646413493401385903942180901),(1417,1153054008711544992),(1418,287231409033736142291944603668),(1419,75566903486297736943493277),(1420,74357239941053491283902625),(1421,1108009218291196117),(1422,1107994921686679684),(1423,9445872513900143747260),(1424,210014304976958),(1425,1932101420115869704),(1427,4501501003276764282912),(1428,12953575596),(1429,4501514514075646394400),(1430,124807187701924),(1431,12101573076290526912520),(1432,115465624150921100235825222),(1433,12101532530699741241361),(1434,72845455265533977341075596),(1435,1720571877821055070),(1436,135255970693295),(1437,959366238379032733),(1438,114852565098911130903347229),(1439,1031423832416747653),(1440,53198639737299335484866695),(1441,13134644787616005505101),(1442,16510263471),(1443,130307430326404),(1444,1612345847780614223),(1445,139105066721452),(1447,7674638256168252850309),(1448,9335065929974877429893),(1449,1107989973884592297),(1450,139100368904345),(1451,188022797295638),(1452,1585320401456857105),(1453,1585320401456799761),(1454,515044718053547161499015979150),(1455,188024743510103),(1456,563012082606784572),(1457,9445872513900143747292),(1458,972895731307511961),(1459,139104395731104),(1460,594282856124500891624589729940),(1461,209465354625086),(1462,1860055373164904535),(1463,187473041481810),(1464,97318457368713),(1465,9076811512942943682697),(1466,29319661219447289413885974),(1467,29319919527919614859411478),(1468,14056855885013754445856),(1469,9076770959651415163015),(1470,37782510954692559136620573),(1471,1585320401322639377),(1472,287231409033704604448223133725),(1473,3579091736498750619670),(1474,194070111248466),(1475,1720437186371264543),(1476,118761685328007),(1477,9076802505743688941702),(1478,9076770979996205899910),(1479,972883632921452692),(1480,37783211944478159451455519),(1481,1108007568621101222),(1482,34155733486838724383997983),(1483,279807698175895011507852148768),(1484,959372835650085017),(1485,2535588431865492539136796390588438),(1486,1612356293946572887),(1487,999905231423930527),(1488,76473782561666368001245357),(1489,16510337211),(1490,9003002020299101733012),(1491,3579091739247999860816),(1492,959370086871089300),(1493,720662262310903941),(1494,7047219239443092963360),(1495,1108004270019092678),(1496,196823789379671),(1497,9445818464103182475345),(1498,42540427918933105754469532497816829984),(1499,10330320810210796666897),(1500,7748160271456894146607584924516396),(1501,11745411231),(1502,846779399948766841137961050116),(1503,33249297403574080259014678),(1504,227057339342942),(1505,4501514514075646296096),(1506,62128917241888),(1507,9445602263833949479057),(1508,4501514520123631452240),(1509,1585329197751713884),(1510,1842007985816510510),(1511,454910297111822356),(1512,549711271021176837991572848782),(1513,508954589870104593),(1514,12101573076290526978065),(1515,97318054715526),(1516,1855540226450571272),(1517,9445872506202488479932),(1518,1108020213407482071),(1519,2353026940507877405000005461770260),(1520,125906229502109),(1521,1031423832416821381),(1522,1531279404817883156),(1523,13134604260167631282212),(1524,29319919527921814218211350),(1525,12987070831176964112415),(1526,15348254072611786711065),(1527,77378373745324965554774164),(1528,9003002018649834406021),(1529,9002898420463094104198),(1530,66498779337639292866560134),(1531,1031427680908943508),(1532,1139540463197888669),(1533,972883633055670420),(1534,77380587633871626241056925),(1535,9335178530960543547549),(1536,1108004270019068111),(1537,761196308224704657),(1538,761195758468890769),(1539,76473561187228334476247204),(1540,7121289985950399848601),(1541,12986944728738600050713),(1542,9445872510601273245907),(1543,1108007568822436055),(1544,2695489),(1545,4058720597062372016160),(1546,72845344589573134576918664),(1547,9445818463007429746864),(1548,77380144848956864486310063),(1549,15638233129),(1550,8117436686676624883865),(1551,16510140563),(1552,118210252128422),(1553,5192923328738667914020240177209492),(1554,1008928926910234782),(1555,13826056359),(1556,16510509246),(1557,9335065929974743187652),(1558,959366238378950809),(1559,1008928925903593630),(1560,1139527816666587289),(1561,125906229428372),(1562,1013396238090010760),(1563,125906229469332),(1564,1031427681311695017),(1565,4612172460519766794272),(1566,108209708009454543634235398),(1567,4612181467719021535264),(1568,1842018980395655174),(1569,126035128903314407644758076),(1570,117110136324243),(1571,626473226745170886666403356831),(1572,549711271537550549223010877575),(1573,549711874266461908909560070291),(1574,77380587633871626241040558),(1575,114852565098911131373051949),(1576,1585320401456848913),(1577,9002826357370961207429),(1578,8265105231901107626132),(1579,1013431976379072665),(1580,454915245249708054),(1581,309521886338924840860489351197),(1582,1031423832416788613),(1584,1107991623152033961),(1585,1720442134374891551),(1586,1103479775576621203),(1587,12953444521),(1588,106115557138601),(1589,1044931881915940873),(1590,287231408959917628151908507668),(1591,287231409033704604446746714132),(1592,35062427820014600987058196),(1593,972895727750684807),(1595,846776246755074181),(1596,130306356584580),(1597,1720443784515035223),(1598,1013428126611611796),(1599,1031430430090764457),(1600,761196308224704647),(1601,67707742059738821945401479),(1602,1585329197751697495),(1604,7748474781955536355475),(1605,240188478282967622498522669102),(1606,9224227824150619873437),(1607,9445872508950931800237),(1608,197370525392990),(1609,9482599337520234963080),(1610,118209446748295),(1611,77380587593332631719485585),(1613,188022327025683),(1614,761192459464155268),(1615,1612349146718290007),(1616,1612349146718314583),(1617,9445872508950931742893),(1618,1044928033289609351),(1619,954862087519248519),(1620,188022327492630),(1621,14362091615),(1622,13577312602188096593959),(1623,1108007568553853094),(1624,999917878961578119),(1625,8302034719708084838542),(1626,11745435807),(1627,135802303979684),(1628,119311306506264),(1629,37783027477041821476405292),(1630,210019539722353),(1631,196820165501015),(1632,563010433540956247),(1633,4501514514074706370585),(1634,972894630453682329),(1635,1715926989540073554),(1636,309521886338974384306493497426),(1637,549501283926261847),(1638,972865490711093383),(1639,13826056335),(1640,210014908981327),(1641,1783477685281546316),(1642,13577312605488242360365),(1643,1139534413736255647),(1644,77380144857966263972266129),(1645,1612356293946572838),(1646,14094924823110083133478),(1647,210019539624030),(1648,1720563080452825150),(1649,761196308493181061),(1650,1612345847780466735),(1651,972894627769155717),(1652,945843343459516563),(1653,9076798001593970180230),(1654,945862663575195233759448121438),(1655,68916889154720540321357977),(1657,135252883685548),(1659,210013029638203),(1660,1783494178157273166),(1661,869294245563105428),(1662,1085491218207908000),(1663,9445818439363701506207),(1664,869298644079419559),(1665,1085493417432424617),(1666,477902285560816614956411887771),(1667,25691629156803867679301638),(1668,1153027618821636253),(1670,13134604255219358924836),(1671,132503634845865),(1672,125906699329705),(1674,12819202207),(1676,126035128804232467466305562),(1677,1139514621721649311),(1679,11544084639),(1683,46246430547039911959314453),(1684,76473450434700800018735264),(1685,1085491218207735965),(1686,13577312604388730470447),(1687,9335137974922853712041),(1688,12101532537847171039300),(1689,1153027618821611673),(1692,1013428674085724308),(1696,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695201,get4 s2695201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0201bc7df09ed 0x2ca2066c34513b6 0xd4c1a68cb70452 0x251407c800b049e) (w 0xc8445883a9119a 0x2a5c4a240e38026 0x158c3c7893f10ee 0xd7208aca45118a)) (q (w 0xf5440288a111f6 0x242c465878f0782 0x2a19ec4d50d7e 0xa0c127837b01a2) (w 0x2ca43648983069a 0x28fc50d822919e6 0x226408a8c69067a 0x45619084d51162))) (q (q (w 0x4520dac3210369 0x4e00c801301c6 0x6604e85ab100d 0x22b2071c2c50139) (w 0x272c54440138026 0x346c45084290b56 0x8c452a88b11a22 0x33ca08ac8c51182)) (q (w 0x1b9c08a42c5894e 0x45626a86ab0dc6 0x22b219ec22d0c71 0x1fea009c013022a) (w 0x7ac5bf41159206 0x57c632834486f7 0x9d21c0c32501f2 0x34a223ec2f9049a)))) (q (q (q (w 0x1a1c35244898b72 0x15864ed871905f2 0x32040a280710015 0x17be03489ea8bbf) (w 0x2bda3c3c73116c5 0x191430c478f8cee 0x19b414148078cc6 0x2cb431c82829137)) (q (w 0x9dc15f89db1872 0x81c1fb463984e6 0x22ae66387149147 0x327245fca2514ed) (w 0x28b41a0490380e2 0x78c5e249458202 0x27ae34784429397 0x155c52589311425))) (q (q (w 0x24c64988c849427 0x18e2512c85315d9 0x1b9c5ef46398462 0x29de5118d2c94d7) (w 0x272665489c911e1 0x31e2143c2870d29 0xbe30e8619005e 0xd0419182290505)) (q (w 0xc0c2f7461d868a 0x2a2e0e88b768bdf 0x115232bc6550cad 0x13c22bfc56f0afe) (w 0x166c545497d92fa 0x2a5e1058d089517 0x230a2b0c4bd0ac1 0x240c31c4aa7861e))))) (q (q (q (q (w 0xba31cc7ff0c8a 0x25f2017cbf7165a 0x24bc588497d8812 0x135465484cf1026) (w 0x2bbe2fe84090dd6 0x1f3427b83310c19 0xcc6375892f11b6 0x113410c8c4109f1)) (q (w 0x2d24123826f09f3 0x110c3b2836b00a6 0xcc43f58841088e 0x17f42af854d15de) (w 0x1a7420484291156 0x1a7600986eb09aa 0x2d2412384f904e5 0x110c3b2836b00a6))) (q (q (w 0xcc43f58841088e 0x13542fe8aef0852 0xcc620480130dd6 0xcc21b5c35b111d) (w 0x1354455855f0a9a 0xe3437f869d0dd6 0x300a198c8c10026 0x1a6427b888d01ae)) (q (w 0x1bac26a82050812 0x21d451988731276 0x2314198873a89f3 0x10bc5df433187be) (w 0xd6c00946998b4e 0x21d662585de8d3b 0x25a4652822d1a29 0x21d407980ff0016)))) (q (q (q (w 0x2bbe10285e30bb6 0x2bbc23f80f31a71 0x226410280191142 0x191437f84d5151a) (w 0xf7c009873b06d6 0x2a00cc8c50662 0x1c41368331983e 0x312a23fc1451902)) (q (w 0x5242ef85e30bb6 0x39c44781f383e6 0x1ac44e445df81ae 0x2bfc1a68c9f0782) (w 0x32a40c58817048e 0x1cf20c5c67709aa 0x234200cc01907be 0x15542cc89b513ea))) (q (q (w 0x21cc68387548e77 0xf8c01d89b50082 0x15541c686eb09aa 0x1d561c686eb0e76) (w 0x3c24e4c21917cd 0x231a078c6eb01da 0x249e26a8409124e 0x7ca4fac05311c5)) (q (w 0x844671896b137a 0x22842d58cca95df 0x1bfc546889915de 0x22f445887371186) (w 0x255a577c0190026 0x1c9c4f883cb0cfa 0x239c4428a7b06ba 0x204c40c855f0a9a)))))) (q (q (q (q (q (w 0x1bac2d588d10b86 0x14ca1aec6ff01ce 0x6ec0db830d0b72 0x1c9e1ce8d0507ee) (w 0x1c9a554c3951551 0x82c1ea8aaf1306 0xd76092835c8e4f 0x22641ae87271141)) (q (w 0x223c39b88c31552 0x1c9e00984d51162 0x1c9a557ccbd0699 0x231457788bd0032) (w 0x233c1be88708e4f 0x24fc47d88770e2a 0x315406b84f5100a 0x1bfc26a850b09d6))) (q (q (w 0x80c5be889890e3 0x166418788710386 0x15542e286eb0e72 0x1c9c009888f118a) (w 0xfda438c0191162 0x2b9c1e0837d0386 0x1664467830f0e2a 0x22c42e287390dfe)) (q (w 0x24bc414880511f6 0x39c27a893f10ee 0x1bac26a88c50aaa 0x1c9c00c801310e2) (w 0x20644428ab48033 0x31ec347880c8e4f 0x171c2aa84d50dfe 0x201449788fb1052)))) (q (q (q (w 0x1a3e2aa84d509ea 0x10a446386b10915 0x122e33b85991996 0x2cda347c5990d1d) (w 0x205c40c8aff110a 0x155c0ee8a04901b 0x2afc55a487193fa 0x9bc3228430940b)) (q (w 0x93c1ec8d0f04ea 0x349c079800b12d2 0x81467186eb028a 0x19ca218c8a1117a) (w 0x10742f083ef1a06 0x8144908c4b1292 0x1aa21f7c15f01e6 0xfbc2e985d90f1a))) (q (q (w 0xd4423f82691a2a 0x52406a86cd1326 0x2c19480f302be 0x13ac218806b00e6) (w 0x228445e820519c6 0xe3427c87fa84d3 0xfbe37f8a8d1132 0x220c4468a3315d9)) (q (w 0x9bc33b88f10606 0x93c1e08d15045a 0x514079800b12d2 0x2042218c8c319c6) (w 0x1cc23fc88d05e2 0x230421884f980a6 0x228413488c307de 0x13545468899040a))))) (q (q (q (q (w 0x9a646286ff117a 0x143c21282e301dd 0x22042a6892f138e 0x23fc094812b10fe) (w 0x9a4165809d0b56 0xe3400c86eb09aa 0x223c4588013118a 0x4c46288b10eaa)) (q (w 0x1fba077c8b10d3a 0x1354695889916de 0x9a667f88a10b56 0x1bfc5468d331131) (w 0x12dc4a042cb911e 0x226444689fd05c7 0xfbe0e18203041a 0x231400c82cb0025))) (q (q (w 0x130c2fd42cb81de 0x17660ff8cfe8ba7 0x158c44c820b04d1 0x228409285ab0b86) (w 0x9a607386eb0bb2 0x1c442e386751765 0x21dc37f859918f6 0x23ec4978829127e)) (q (w 0x135407384f5100a 0xc3c13488bd0aaa 0x231400c80130dd6 0x2262134c2cb01de) (w 0x4c26a8aa91a12 0x3bc462801903fe 0xd7446140198596 0xb2c00c88a1118a)))) (q (q (q (w 0x22f200cc2690026 0x9a446180190d1e 0x4c37582cb01ce 0x19dc6504019918a) (w 0x32844f58a6a81df 0x263452185fd0852 0x9a627b88051016 0x2262165c88b1421)) (q (w 0x9a41aec0ed0bbe 0x230c20486eb09aa 0x3bc5518b2084d3 0x9a445085ab078e) (w 0x1cd439888b11186 0x3be00c8013117a 0x135449389c111c5 0x171429585990812))) (q (q (w 0x3bc37584eb0a16 0x10c2077c88f0026 0x19b40a087230dfa 0x1bbc50c81f3074a) (w 0x178c39a88b10e62 0x7ce0fc85db1582 0x10a44c688fb1661 0xc0c13742698cee)) (q (w 0x10c60398d1f045a 0x1ca433682a31251 0x3440dd83c11a2a 0x9e37780270236) (w 0x31c16a8a8304cd 0x18b457f8883004e 0x1cc6028431048e 0x13dc5768403111a))))))) (q (q (q (q (q (q (w 0x7cc134880510a6 0x178c2ed84290cee 0x22c426a84eb0bd6 0x7e439888c30e6a) (w 0x9c27c890e804f 0x22c4375832d06ba 0x9e39888c30e6a 0x7ce214880d0a1d)) (q (w 0x22842d582679186 0x9e26a8731004e 0x231c0f584b714b9 0x1ccc45880f102b2) (w 0x22f42cc84d504ce 0x33b20acc88f004e 0x15142a9888515d2 0x10a446389331032))) (q (q (w 0xe241bf89010cc6 0xec1e3873f06fa 0x166437783df03ae 0x5621aec8bd09aa) (w 0x142c44780270a56 0x44223402789d6 0x3bc01388c08023 0x2a013c0130032)) (q (w 0x315467180f30d22 0x166445e40ef83da 0xd6c0acc8b10e6a 0x10c600980270032) (w 0x1cd427cc35b1161 0x4c0138019117a 0x341406d8a508a1f 0xfdc4c18301128e)))) (q (q (q (w 0x1d0a2ecc3d503e2 0x74444688a1061a 0x27fc2efc1c303ce 0x230c46888e1104e) (w 0xd6c45887330762 0x178626a88711132 0xd6c45883b10bb1 0x22642f081251142)) (q (w 0x9c218850f10e2 0x9e00c801309aa 0x228219bc337099d 0x16042c885ab10ea) (w 0xcdc0094431840a 0x133e2d588a0866f 0x1354204891709ed 0xcea287c0130dd6))) (q (q (w 0x1766375897f0d72 0x115219bc3370a1d 0x133a287c56d0afa 0x223c458821104c6) (w 0x3b4218889884c7 0xc0c68f443181ae 0x67c0ef88a1111a 0x86413782d507d2)) (q (w 0x160444c838b0bb2 0x128c02983c10bee 0x2ec42218447069a 0x17a43ad898d1486) (w 0x13dc40788051016 0x164437584d50812 0x17620cfc4310a1a 0x104411184f712f6))))) (q (q (q (q (w 0x4ac094844d0e9e 0xe2c20785a30b52 0x7e444c888d1142 0x13540e18205041e) (w 0x67c131440f8dd6 0x10c4207888f117a 0x4c45e8263066e 0x166444780270032)) (q (w 0x13544fa8144833f 0x226410280d7033e 0x223c45e840901da 0x1bac49342638026) (w 0x98c0cf8013066f 0x228419a803a84c7 0x3154078889903da 0x142c275840f81ae))) (q (q (w 0x16a600985c50823 0x31540798c830015 0x4c078889919c6 0x1766275850b0b8a) (w 0x91c2fe8ae906e9 0xdd635f86c706a6 0x36c1a8827d07b9 0x1c7c36486d50e16)) (q (w 0x25542a2855306ea 0xf1c1be838906fe 0x7b423188a10076 0x22642d485d90386) (w 0x4c37584d501e2 0xdd61ef80270032 0x20c444c855707dd 0xdd445884d51a66)))) (q (q (q (w 0x64009819f04c6 0x223a0cfc88f004e 0x22f400980190862 0x22440c588c284c7) (w 0x13dc27a84030a8a 0x13546548813125e 0xdd60fc84ce8317 0x9c00986eb0315)) (q (w 0x98c00c819f1182 0x1e1c2618ab88317 0x101447942638912 0x19dc3f488530886) (w 0x128c13188c304d2 0x98e460870f0bee 0x1a7c68a849f037d 0x191433184bd134e))) (q (q (w 0x122413488c28913 0x15f427a8455100a 0x228413185450ada 0x13542d385ab0b42) (w 0x10c41ba85911182 0x4c0c5850d0dd6 0x640cf888f004e 0x1b44403418b917a)) (q (w 0x36a131c6ef0f0e 0x198c4c28263045a 0xbc448a42698dde 0x3b45b784f486eb) (w 0x9a42a285811132 0x22f437584d504ce 0x67c46080130316 0x10c62cc818b8032)))))) (q (q (q (q (q (w 0x142c077864504cd 0x12ac15587aa84cf 0x230c33687f50506 0x253c39086fd0e16) (w 0x101a255c6ef0e3e 0xdfc2558545081e 0xf1c480837d0712 0x99c45081d70076)) (q (w 0x142c27580f11132 0x6400986eb09aa 0x17140cf88c1004e 0x99e44784310316) (w 0x12ec461830f0cbd 0x20a42e484a3025e 0x2284446892f0b36 0x7dc10689fd0aae))) (q (q (w 0x34cc41888990386 0x62c13388b109aa 0x4c447819f1182 0x2262097c0270032) (w 0xd6c09740f181e2 0x1df45db418b8026 0x67e07388d11036 0x70c41b888d0026)) (q (w 0x4bc09280271062 0x22c466b88a10b56 0x67a133c0190316 0x99c45e419f824a) (w 0x27f42ab82e284cf 0x7ec0f8888d1132 0x166441881c309aa 0x101e59483f885c7)))) (q (q (q (w 0x1c84207c30f0cd2 0x170c16585451186 0x70c1d88207111a 0x170a165c5991062) (w 0x49416588990aae 0x1bac2cc82e31142 0x22c413382cb81ce 0x4c013812f0316)) (q (w 0x121c01b40198032 0x173c4148827125e 0x1bac26a8463096a 0x1a4c51a85ce804f) (w 0x4be1608866806f 0x2cca133c93f13f9 0x24c427a42e3896e 0x1bac076855709aa))) (q (q (w 0x2ae05582828863 0x80c231c5571131 0x2b1c45e43ef87de 0x230431e88c2890f) (w 0x14363778c06897b 0x29122d4c94704e9 0x23ec66e45d981ae 0x16641f745fb931a)) (q (w 0xfbe26a8211117a 0xf0446184d1090d 0x13541f783fb1626 0x18dc55344d184aa) (w 0x134445380190802 0x95a268c88f07de 0x180420488690a8a 0x2ca212bc63b04aa))))) (q (q (q (q (w 0x1b541fc8343046e 0x197e5668b1f15f6 0x197c461848b090d 0x230431d825509aa) (w 0x18e4461425784ae 0x4c31986371182 0x25644568257114e 0x121a009c88f09a2)) (q (w 0x22b412a842914d2 0x230c167899a84af 0x18cc31b83ff1182 0x229c00c89470c5e) (w 0x226445683ef04ae 0xe7c1d883ab0ef6 0x122a009c88f0026 0x1cd446188bd0c6e))) (q (q (w 0x4e26a80130e66 0x228212bc599159d 0x494450439f87aa 0x15143ce85c3152a) (w 0x230443482410dce 0x4c416d43ef94aa 0x2302268c01305b7 0x129c59445c38dde)) (q (w 0x197e3198018894f 0x246444685ab033d 0x22f441888370386 0x22b426888a70596) (w 0x177c013419f8026 0x229c2f081270242 0x10c444c83b105b6 0x56446188bd01ce)))) (q (q (q (w 0x1cd43998013115a 0x2b3457d4027833e 0x48424588c28243 0x2ca41fc8ac7117a) (w 0x295412a83ab046e 0x214412b83ee824f 0xc842ec8a3f024e 0x4c26a82550c76)) (q (w 0x4e01383ab0de6 0x2302017c231005d 0x18bc01781278c66 0x13ac00988a70032) (w 0x4e01383ab0de6 0x9e26a864303e5 0x9c45386370031 0x4c39981591186))) (q (q (w 0xcf406d40139162 0x19a414140278da2 0x36e6468282805f 0x1a7a0cfc3590025) (w 0x67c45342578d0e 0xa9c0c9419f915a 0xb6e385889a8597 0x1c8c3368d1501b5)) (q (w 0x1c7c16d872081b7 0xdbc1dd42db874a 0xa0c33787208777 0x16450f43ef874a) (w 0x122e29f81748863 0x2dc2268c02b1321 0xc8462e45d9857e 0x17862918b508bbf)))))))) (q (q (q (q (q (q (q (w 0x313a339c52515c9 0x190456146918dca 0x1d5637d8b928d3b 0x261a3adc6e514f5) (w 0x82c695478d8dc2 0xb6e37782da8f3b 0x310a3f7c1d716e9 0x2462447f58dc6)) (q (w 0x103e399840e900f 0x332a406c6ef188d 0x18dc0f948118c6e 0x1586398856083e7) (w 0x2d1a06dc6ef01b5 0x141c30a8bf5000a 0xd1436a87230db6 0x43c1a086f30b0e))) (q (q (w 0x18cc6504615876e 0x17be0f785ee90a3 0x201a33dc4090cf5 0x7dc5cf480788a6) (w 0x21c60928a8a90cf 0x275206dc3a501b5 0x1c2c01748758812 0xe94017c71f0e42)) (q (w 0x226e1ad80129117 0x223a468c5ab170d 0x3c244dc8ad1136 0x142c27588bd01de) (w 0x4c0c5862f115a 0x1152077c89b033e 0x15b42be88f70912 0x18dc46187870e62)))) (q (q (q (w 0x7e431988c1004e 0x62c317889b01de 0x22b2013c013033e 0x9c45085ab066e) (w 0x15141ae84aa81df 0x25541be837f0712 0x22f40eb803b1202 0x23041e385ab0dd6)) (q (w 0x4c01388a101de 0x100c44840f1915a 0x24bc27a84f70a8a 0x135439888c71026) (w 0x23040cf85ab0dd6 0x22b401388a101de 0x7cc46140ef81e2 0x228426a85ab01de))) (q (q (w 0x10e40094027804e 0x22645c28a4a81df 0x166401384d516aa 0x1b9c49340f18026) (w 0xedc2318a52866f 0xcdc4608d110852 0x223c0f4859909aa 0x229c013801301e2)) (q (w 0x3be45e80f101de 0x18cc0c540f1958e 0xcde0778ac70026 0x344413185610a1d) (w 0xcdc46080f10462 0x2862013c0ef004e 0x62a078cd1505ca 0x3bc0098ac70c6e))))) (q (q (q (q (w 0x2a013c0271186 0x23344af861d08fa 0x10e445340ef876e 0xb5c1f4418b8026) (w 0x4b43a583c713e2 0x2ddc2f488fb0082 0xdf4419882714a6 0x37452581e30aae)) (q (w 0xc8444c834501d6 0x9c06b84d516aa 0x1bcc09880130b32 0x229c45e818b033e) (w 0x1bcc1d1884a8083 0x1065638040825b 0x22f40738411111d 0x35c4c08d408317))) (q (q (w 0x1bcc077419f804e 0x98e4ed861c81df 0x62e009818b004d 0x3bc4fb88cd1939) (w 0x284c44c40ef876e 0x67c31c88c101de 0x4c01380d709aa 0x22f402080190c5e)) (q (w 0x230a009c18b115a 0x6400980ef8c6e 0x9a446040138082 0x226400c85810c66) (w 0x9c020801301da 0x22b4020801901de 0x9c06b89808027 0x197c460418b8026)))) (q (q (q (w 0x62c6a080410c72 0x640778013004e 0x1b641a840138082 0x1bcc13140278d96) (w 0x276c4b982828083 0x227c2e740ef8de6 0x67e43580c28317 0x66a131c4850525)) (q (w 0x6fa134c087021a 0x6da149c5b90152 0x4bc20042d7920e 0x160c22a412f87f6) (w 0xb0414142e58ae2 0xd76233841e866f 0x295a208c32706ad 0x105422a446381f6))) (q (q (w 0x1d1c095881488fb 0xc5e5628316890b 0x1dea05fc0a3017d 0xb1e1ff8401058e) (w 0xfe435486691651 0x12ae4c1877a8913 0x21422b0c3af1652 0x1cbc46088810842)) (q (w 0x1a944d386750c8a 0x18bc5838aea8b03 0x12442e486a1104e 0xf0459485810946) (w 0xb9436486d50dfa 0x1c740e183f90a8a 0xc3c20788310e42 0x2d9a248c5990de2)))))) (q (q (q (q (q (w 0x1304352458183ee 0x2ca41f68c8e8c3b 0x91c2e4834d0a8a 0x1fa45218aeb105a) (w 0x223425b80630892 0x18ec5b381c3041a 0xcb4453878b0852 0x158424846398b32)) (q (w 0x8a41a144918c72 0x18e6030888c8ac3 0xb9426086490911 0xfe45948ca3046e) (w 0x295417782150626 0x171461883ab12e2 0x7dc084834885df 0x122633584548693))) (q (q (w 0x197e378858717f9 0x2d8c448870908f9 0x1b54432871c8d97 0x126c352472f8682) (w 0x295451f82408f17 0xd5a432c3ab0642 0x1dec01743579652 0xa0a448cc67005f)) (q (w 0x1c2c19e8d0f1832 0xcf632286630da2 0x1b2a3b3c8e10ecd 0x19c45ed433d867a) (w 0x1ff436a83ab0ac2 0x30aa365c6f10af2 0x1bc423e8489181a 0x18dc45244898af2)))) (q (q (q (w 0x236c4e447fd8c76 0x3be65180ee9137 0x2d9a44fc2fd0ef5 0x156c2e848a5841a) (w 0xa8c5ae48e3895a 0xbfc14148f38186 0x1efe3df8670922b 0x7ce40886b303e5)) (q (w 0xa42408c1090a0d 0xa4637881090e5e 0x121640a81290909 0x217a397c0670289) (w 0x2ffa02fc05f081a 0x211240ac58716d2 0x16640f949178d9a 0x249e1e5872c9243))) (q (q (w 0x24a647088fb19c1 0x129e1d584a71a5d 0x24c623584670c2d 0x250647088fb1351) (w 0x238454485ab16bd 0xfb45a9497391f6 0x25ee36d86cd0ef6 0x1e1a4bfc05d1559)) (q (w 0x1a5219ec579067a 0x2e7439442e985d2 0x260633b898d11f6 0x7ca4c1c7331161) (w 0x5664c188c302b2 0x12444c2c1f31185 0x22f445688b10b32 0x26c456449182b2))))) (q (q (q (q (w 0x16644e9409b8922 0x26e563809a8923 0x1122177c34905dd 0x2bac4e684a304b6) (w 0x1a1c413882b0d3e 0x151417287190b96 0x29d414187ed0fc2 0x314c0968a3f185a)) (q (w 0x1f041908007000a 0xbbc45881e30b32 0x22f4324888f1132 0x18ec4b884290de2) (w 0x22c2096c09b114e 0x325c432825b86be 0x274c25184b7111a 0x18d403281dd0b32))) (q (q (w 0x230445386491132 0x25c421486f1117a 0x21a2096c12d0136 0xa461d582910b06) (w 0x230c14889cb1161 0x1242148c9711132 0xa44447806503ba 0x229c4618899096a)) (q (w 0x1ff44b88429117a 0x141a096c09b025a 0x1401887170fda 0x4243e08c2d068a) (w 0x229c21c83210de2 0x2b1c09681590136 0x4b6613834c8137 0x145a0acc111167d)))) (q (q (q (w 0x146a148c4df0a46 0x164439642ef9852 0xd261a687550782 0x145a248cb390d49) (w 0x193c61d45178d8a 0x19261ca8a088b07 0x133234fc6c1162d 0x22d422884530fb2)) (q (w 0x17f43268a3c8e5b 0x1c6c37384090c66 0x1e1c35f84231182 0x22ec2668c0f0a32) (w 0x1144229872d0026 0x7f42f884a30e12 0x10da2f8c56d0bea 0xdc40b785190012))) (q (q (w 0x1c7c35f851a8e37 0x1cb238dc71b0e5b 0x17d42728997030a 0x1c6a0c2c56d0e12) (w 0x17c42b6870908a6 0x22ec0c2899709ca 0xdc40c141858026 0x1c2427081b30a86)) (q (w 0x254438f88b50ada 0x17c42b685f50e12 0x2c405e4183830a 0x12ae1f684aa830b) (w 0x1c7c3638c9519d5 0x2a2f8c6fb0956 0x106c11f8033151e 0xddc04b871f0dde))))))) (q (q (q (q (q (q (w 0x5bc13f837306e2 0x139437d870908a2 0x19a41d787208067 0x5be0048cea812f) (w 0x1bec22980770066 0x1c244b2811709ca 0x148c2938997106e 0x20c42d8856d0306)) (q (w 0x333c29040338e6a 0x1bec22983d5037e 0x2ca41fe407789ca 0x61211fcafb0cd2) (w 0x46401083d3000a 0x1efc338808b10d6 0x1bbc11f84cd16d2 0xec45fc81690e3e))) (q (q (w 0x114c03b80331346 0x265c384896508a2 0x17dc0c185230a4e 0xce2d8856d0e6a) (w 0x16c401985f1158d 0x1c24229873509ca 0x1bc429640338ada 0x14fc0c184ab0e3e)) (q (w 0xcc2b687090e6a 0x1c7a03bcac70422 0x22d208cc6c512f6 0x1bc40b4c8bb0026) (w 0x4642a180330bae 0x15b43848735158e 0xce56384ab00ee 0x1de39a8831158d)))) (q (q (q (w 0x1cd444840338066 0x26c4c286f10af2 0x1cd419e8984830b 0x24642d58185158e) (w 0x22d403b85c507be 0x178408981b2830b 0x122211fc4df0a46 0x137c2918a990b6a)) (q (w 0x61401987351176 0x6160c288ba867b 0xeac253874d0d95 0x1d3422a43778e6a) (w 0x188c1a885b507da 0x2a5c418823f0652 0x1bec2918af106ee 0xcc39a833d030a))) (q (q (w 0xc841624185958e 0x6160c288b4847f 0x5c211fc6fb047d 0x139c1a880d5079e) (w 0x1ea2162c6fb0652 0x23042fe86330812 0xcf41508c6a867b 0x1934336840f0c8e)) (q (w 0x16d428d85e50e42 0x1bec3cf8423184e 0xcf21bbc7351062 0x108c323827700a6) (w 0x1934336840f0a32 0x1c742eb822b0bca 0x1b4c362881d0232 0xfb41f888d906ee))))) (q (q (q (q (w 0x1bec1a88cf306a6 0x2a5c66b82c51062 0x1c7a019c0330e6a 0x1b6c25585d71632) (w 0x1bec01986d50d8e 0x291a019c7351062 0x45c01941198812 0x13ac39a8a97047e)) (q (w 0x125c3524033830a 0x61400988ba822f 0x1da019cac70066 0x1152019c0330422) (w 0x16c40c14077891a 0x61635f85168307 0xb04193894707b9 0xf4211fc34d06a6))) (q (q (w 0xf5449b42c1875e 0x1b1c36d8504858b 0x8ec3618724867b 0x5ae0b583bc8477) (w 0x6360c683710779 0xdde273832901a9 0x19821f8c9350e51 0xd121fec7ab109e)) (q (w 0xcb41be83911126 0x103e1c5803a868b 0xea20dc0750289 0xc9c57d4489871a) (w 0x12ae25b89d2892f 0x231a282c39d07f5 0x7ca28bc4db0b42 0x7fc4d2453f8b56)))) (q (q (q (w 0x211c505897e83ff 0x113c23381788adb 0x6d42b08b2882f3 0x34c2233ca870642) (w 0x208c2d7456188be 0x1bec5c58a788b5f 0x110a2ebc52509be 0x255a2f0cb49084e)) (q (w 0x12640dc44838906 0x6e2057c519015e 0x123421b417382e6 0x179647d8aae8373) (w 0x2ad22f8cb0b0b8d 0x45434a45f78b22 0x193c31886770dfe 0x16c42b585f4822b))) (q (q (w 0x17d6293898a8ad7 0x1482304c43b0c11 0x29c1ce46318df6 0xfec4bb84008cc3) (w 0x1b0e37c84fe8ce3 0x141a365c5550b8d 0x1c6e37c854512c6 0x29ba38fc6e31991)) (q (w 0x239c43a860f0672 0x1024375892f11b6 0x183e33b8c9e8673 0x256a390c6f91021) (w 0x201a392c6c70d7e 0x23122dcc5b903f2 0x2e92396c0130dc6 0x1aac4be47358df2)))))) (q (q (q (q (q (w 0x1eaa358c6b30d62 0x1d361c3839714ee 0x52a3c3c6b10e21 0x4245d4479f8a56) (w 0x1eae0808c348f53 0xcec35a86bb1549 0x13c235ac6e30e92 0x1b9c49788db125a)) (q (w 0x31c24980bc8e93 0xe723e0c2070f7f 0x16ec60747d985f6 0x165c2528a5e8b77) (w 0x33cc19382828fc3 0x119e37d84668fdb 0x5d22e9c5770ba5 0xa7c26841758a76))) (q (q (w 0x115e22b84128ffb 0x1eca403c5b1181d 0x234c11e47b38b6e 0x20462cc8ad4847b) (w 0x1c7a168c2d10161 0x10dc28e46b18d62 0x337412383488a3b 0x18b412387548693)) (q (w 0xd242c885190846 0x278a1a4c98d11f6 0x17f431d862b0f7a 0x1ef61788bd28e3f) (w 0x179240eca1510b5 0x2c6a2f2c62d048e 0x1824488462d8df6 0x21b4439898d1072)))) (q (q (q (w 0xc344f346098bfa 0x1b8c26a8b149047 0x277c2e348318aaa 0x213e3718555106f) (w 0xbba24bc49707f1 0x1adc4d742ef87aa 0x2bd43ec882490cb 0x1b742a0870c8fb3)) (q (w 0xf3c208437986f2 0x1dec09044118df6 0x1f8c467412185fa 0xcae19580d48a83) (w 0xb4236ec6fb1801 0x15c3a342d1893e 0x19840de449f80ba 0x1ccc090466187ee))) (q (q (w 0x7ec05388f28243 0x7442e7470d85f6 0x113c61747e38b3e 0x224e2028a489123) (w 0x171a46cc4230c61 0x209a479c59d094a 0x1bec60f492d8bf6 0x155426a8870926b)) (q (w 0xc4c39b8cd890e3 0x231c26e87f892b7 0x302a26ec5990d02 0xe3c1e649638b3e) (w 0x24e415d8cf712ae 0x1edc3eb86ff0e56 0x114c24c8bd08faf 0xb141938329086e))))) (q (q (q (q (w 0xfda21bc3d512d6 0x10645334965873a 0x1b9432444198dea 0x140a324c6ff0aba) (w 0x239c537496b9972 0x11cc20e497b91b6 0x193c4f6402b8056 0x11ce46d892f0812)) (q (w 0x25f65c38aa31371 0xa5e1b78297066d 0x137219bc1e318b5 0x145420684db14b6) (w 0x10845a1860d118e 0x21fc44088db138e 0x10a42fe86e10b32 0x42306c6331982))) (q (q (w 0xfc26d84dd081a 0x231c42885151686 0x10a430686330eca 0x271c43f88db0b32) (w 0x17f44408421139a 0x47c0918746807f 0x58c2d98cb2823f 0x2ca451389d8881b)) (q (w 0x239c4db44dd8dee 0x113c22885be8c1b 0x325437d851c930b 0x233c15d89388a3b) (w 0x6f60b081bc930f 0x18b24b0c6f912c1 0x7f4149498b8b6e 0x26460fb8c808527)))) (q (q (q (w 0x1c0a11dc1110475 0xf4c26e47038dca 0xfbe2c483ee89bb 0x462017c733005d) (w 0x1b9c57941198dce 0x183e31b860e8b13 0x3c234cc6810d31 0x18dc4c040f183de)) (q (w 0x17e320805e9303 0x1f820bcc47102f1 0x10243a44471884a 0x182631986088e93) (w 0x1e1a0a3cc01028d 0xca40b347878dce 0x1f860b1845482cf 0x220409989c70a21))) (q (q (w 0x166433b8ab3164e 0x5be37d816e8267 0x1eca288c08b0331 0x149c0fc814d0092) (w 0x132458245f58bea 0x128416786888f67 0x1132167c433037e 0x115c22344a18fa6)) (q (w 0x135443a44578892 0x1f4e10788968d13 0x225e49788db15ad 0x150e0b1856f0a85) (w 0x8c463f894704e1 0x265e35583b88adf 0x2c724cdca271435 0x268e190810501ea))))))))) (q (q (q (q (q (q (q (q (w 0x1f7a4d2c1f50e5d 0x13cc27a84d709b2 0x26a619089aa934f 0x14024d7c89d0b95) (w 0xc2c48a4417882e 0x75c2cf83b88617 0x114c2c54915878e 0x109c51b458b889e)) (q (w 0x136c49949b7894a 0x22c53049c18b26 0x272e3778ba09393 0x2d624eac4a50b9d) (w 0x1b1c39149d983d6 0x171c22d871093bf 0x10dc129445b8ab2 0xd3456085210096))) (q (q (w 0xf540df86fb0f62 0x1ec60928514886f 0x112a1fec28b07f9 0x126466749e780ba) (w 0x31423680988933 0xbee13e82fb1086 0x2bea236c6ab12a9 0xeac37981211096)) (q (w 0x253c43446f3861e 0x212e51388ac9087 0xd32434c3ab1159 0x148c2b5494f9652) (w 0x266639889988ad7 0x6f248bc6c5122d 0x6f6435830707a2 0x105a183c78f1565)))) (q (q (q (w 0xc8461644178aee 0x1e3e01f88ce8aef 0x2a4f5c55509e9 0x97a4f6c10d01f6) (w 0x1664418425f8dfe 0x2ddc35983b893eb 0x16cc2a143b98b32 0x1be45f98a848a87)) (q (w 0x15be680856e8b67 0x12760dd849d036d 0xd3224bc49706a1 0x7fc56349ff808e) (w 0x284655888ac83ff 0x1ccc25383ab1085 0x210e37a8a66894f 0x255a2b7c56f1a21))) (q (q (w 0x8d463b4a138796 0x15542ae8894846b 0x287e2ac8cba912b 0x9ee13d87d50799) (w 0x234c30c82a50595 0xf364f284f28597 0x1f5637280e70a11 0x1452469c9090b95)) (q (w 0x28543c34515941a 0x193c31e86b08f0f 0x158c3c3885a8d63 0x2b7446247878c9e) (w 0x19221d5c37d0756 0x1b8c347490983c2 0x5d60ba81928d1f 0x22ce37186e11165))))) (q (q (q (q (w 0x1b8446d88e7117d 0x1c0441b48bf8c9e 0x1b8c45547018a92 0x11cc27683389157) (w 0xce631e864f117e 0x13b6327840912f5 0x22b2146c28d0f75 0x1d243f545b38b66)) (q (w 0xdf43fa42e385c6 0x28ea3ddc55510c6 0xe4417547f583c6 0x1d7443286b0917f) (w 0x1332358c64f0dce 0x13363f08195010e 0x28a233ec67d1825 0x13b4239878d06fa))) (q (q (w 0x18f420486e711b6 0x11ce06b847289db 0x1ac23c3c63d0f0d 0x155431ec4090c7a) (w 0x164c2a58be88d63 0x1f861868b028b27 0x219655a88fd1439 0x155426a81330d1d)) (q (w 0x155427841338dfe 0xea445644f189aa 0x13fe23e84fe8753 0x22b2347c6b3164d) (w 0x28fc456471b8e36 0xffc44f83fa91fb 0x194c143860a913f 0x2f402481b8850f)))) (q (q (q (w 0x194e24c808b14b2 0x1db2087c10f1159 0x130c4cc476d82aa 0x25ee2a489c08987) (w 0x22b22cbc59713a9 0xc9445641018202 0x224e4978892864b 0x105a18cc6c10631)) (q (w 0x1a5a083c529020e 0x25a20bc67f1446 0x21e450b40978e66 0x60233fc6e3101e) (w 0x26662b1867f0f12 0x22b21d9c3b31159 0xd0c45642298452 0xd1e1a388ac8687))) (q (q (w 0x22b21aac3551159 0xe6c45648cb9196 0xe9e1d388ac8737 0x22b2084c1091159) (w 0x233445643418682 0x44e1968112919b 0x46a085c10b1159 0x3e4456411b865a)) (q (w 0x3d607a88ac81f3 0x22b207ec0fd1159 0x4444564105820a 0x1be637c88ac8223) (w 0x22b237bc6f71159 0xc84456422f845e 0xefe19683be8643 0x22b2191c3231159)))))) (q (q (q (q (q (w 0xe8c45643a18742 0x8c611888ac8747 0x90a11bc2371159 0xcb41224243865a) (w 0xede1db88ac848b 0x22b21dac3b51159 0x286c456490b9216 0x27964fc88ac9383)) (q (w 0x22b24fcca2d1159 0x1774456451f8a3e 0x283652088ac8bbb 0x22b250bca811159) (w 0x211445649db93b6 0x286e5a288ac908b 0xa02513ca9b1159 0x246c4564281865a))) (q (q (w 0x237e46f88ac9237 0x22b2431c8631159 0x291445648b7916e 0x28b652a88ac9453) (w 0x22b24bac9751159 0x2434456411d823a 0x28d659d88ac921b 0x22b242bc8571159)) (q (w 0x2fcc4564a3797c2 0x28f65f788ac9477 0x22b2489c9131159 0x2f8c456487d90fa) (w 0x23e647c88ac947f 0x22b2406c80d1159 0x1d444564a41983a 0x291662288ac8ea3)))) (q (q (q (w 0x22b2524cc371159 0x259c4564a4b9866 0x1ffe3ff88ac92cf 0x22b2310c6211159) (w 0x1dbc4564a519732 0x25c64b888ac8edf 0x22b252ac32d194d 0x177c4564a57996e)) (q (w 0x296e5a588ac8bbf 0x22b252ecb551159 0x3944564a6199de 0x6d60da88ac81cb) (w 0x22b22fcc5f91159 0x3344564a6999f6 0xe061c088ac819b 0x22b2535cd111159))) (q (q (w 0x25144564a6f99fa 0x257e4af88ac928b 0x22b230ac6151159 0x1ea445649f793ee) (w 0xeee19683ba8f53 0x22b2020c0411159 0xd1445640ef81de 0x8ee11d88ac868b)) (q (w 0x22b2233c4671159 0x1b0c45647ab8f56 0x1c8639088ac8d87 0x22b24b0c9611159) (w 0xcb411e47358e6a 0xcb626e88ac847b 0x22b226ecadb1159 0x26a4456415982b2))))) (q (q (q (q (w 0x266e4cd88ac9353 0x22b24d1c9a31159 0x15bc45645778aee 0x245e48b88ac8adf) (w 0x22b211ac2351159 0x129c45646f38de6 0xeae1d588ac894f 0x22b23ddc7bb1159)) (q (w 0x29540a444ed89da 0x141623c8504915b 0x82415f82c90189 0x14ec0b842bf93f2) (w 0x137c23e86c28a77 0x1b9445a89890a46 0x11f6228844f0dc6 0x148c26f86f509fd))) (q (q (w 0x15142b188b509ff 0x1144227847d0e2a 0x22f42ae8bca88a3 0x221441786ff08a2) (w 0x21fc4738a1d1182 0x1c344254451919e 0x7dc549841a88fb 0x2641de845505fa)) (q (w 0xdc40af816d0506 0x2e9a04cc00b0ea2 0x22d465c86af0b32 0xef644c855d0dc6) (w 0x10417c82d31141 0x26c12386751512 0x2234300876510a2 0x12d425b86ed1186)))) (q (q (q (w 0x173c471854b0f6e 0x15a446289330b2e 0x13ac35786ab03c6 0x209c40b8aff0852) (w 0x10640c888511c2 0x91c1908a0d129d 0x2944453863b0c56 0x1ab436f80411162)) (q (w 0x205c57f8429117a 0x14e423484548083 0x15745bc89b08137 0x1abc359833685a7) (w 0x2314502878c8837 0x1bfc4ca44699182 0x15a611788228a97 0xa0a009c0131189))) (q (q (w 0x1b3c1a345979746 0xe5459e462b8d7e 0x10fc2e346ab8dc6 0x2384497882709e2) (w 0x1cb426a88c71026 0x10fe00c80130aaa 0x1f541d486f712e9 0x35c009888f1a82)) (q (w 0x22640e583aa8d5b 0xc8437b85f912ea 0x3b45c788988757 0x142406b86ad0756) (w 0x231c4608813125e 0x14ac21f88a70cf6 0x13ac2e2859b0aaa 0x1cb400984d50a16))))))) (q (q (q (q (q (q (w 0x142629f88c2887f 0x1ab621f88bd0f3a 0x4a0d1c4d50345 0x71e3568899038e) (w 0x8440e38a6f0a11 0x2262284c43f117a 0x1ab62a2856314c2 0x64317856f024d)) (q (w 0x22f40e38ac70033 0xcb44654127887e 0x22ec21fc6fb038f 0x28b4462456f824e) (w 0x216c2f685630432 0x17b632080650812 0x129c45e885f1185 0x11cc46146df8066))) (q (q (w 0x22f4105879d10ae 0x151436f88c50aaa 0x17b444c83a910c6 0x1ddc3bc892f1486) (w 0x19412a84090dce 0x121a239c8c10c82 0x293c0c244878aaa 0x1fac41489e30846)) (q (w 0x35041d4886312ea 0x14c40e8813b01ae 0x13ac2438051117a 0x19412a81310812) (w 0x61623988c10c82 0x22f406b81d10275 0x61446280331452 0x1dda0c2c06508e6)))) (q (q (q (w 0x18cc239c13b10c6 0x22646a081c50ac6 0x17b60988409119a 0x22640e2856308e5) (w 0x18cc1a080d701f2 0x17b400587ed0452 0xc846308c950812 0x119c48586fb036a)) (q (w 0x17b659483f688e7 0x35041a082070452 0xd0236fc30d01ae 0xfdc07c8b290452) (w 0xc3446682070016 0x20c3178b428ddb 0x5f42b486b9072e 0x54c00580cf02fe))) (q (q (w 0x1d8400180c909b2 0xd843c4883b0f86 0x13cc40788051016 0x1bb444c81c50ac6) (w 0x15c03086390dbe 0x119c485847300ba 0x6144538c95036a 0x49c45d86fb07be)) (q (w 0x15bc46084090642 0x16943e540038262 0x1a0c3db8abd09ae 0x1f1c56885e11686) (w 0xd843f588411076 0x13cc43188051016 0x18cc37f84090ac6 0x3e400540838bfa))))) (q (q (q (q (w 0x35c0418899119a 0x119c114890b0682 0x23041ef88a7192a 0xa144d482470ade) (w 0x22ec37d8cf3074e 0x13ca041c321024e 0x95441e893f090e 0x24bc5f688bc819f)) (q (w 0x1adc46184f70f3a 0x1b9c06785890f1a 0x4d4067c6410812 0x3e446283410432) (w 0x20c1d3800b13ee 0x33cc1aa856f1182 0x49c45d86fb0006 0x1e7455b417d8642))) (q (q (w 0x218c298859110fe 0x1b1467c804f0a42 0x86410f8343023e 0xe9c09884eb019e) (w 0x1bec571864119e6 0x91c204871f084e 0x2f3a067c3211352 0xcc10c853112ba)) (q (w 0x33c462890b1336 0x13ac0be8ae3026a 0x4c42b788c10642 0x22ec37d80031436) (w 0x22f2001c083024e 0x218c4148ac717d6 0x2b82067c1c50ac6 0x231401988bd0b3e)))) (q (q (q (w 0x19040018899019e 0xf041d3808304aa 0x22ec37d88cb19e6 0x10243738321024e) (w 0x22f2001c56f1182 0x1b9c462803318e2 0x1bec46583c11182 0x33e2b18c6c8107)) (q (w 0x22f40bec21114dd 0x21dc3ae88c3019e 0x20c2b184f3127e 0x232c1e088c10dce) (w 0x318c45e40838df6 0x1bfc431852710fe 0x40446285450292 0x226452e820314c2))) (q (q (w 0x286c42584090106 0x223c37d88cb0782 0x20e460864104aa 0x162c25180b114b1) (w 0x11c03a85270896 0x29840a2814900a6 0x33cc4d48a1b0406 0x33e51483210df6)) (q (w 0x22f20c2c1cb14f9 0x33c44c818518fa 0x1ab443187eb1052 0x28a453488c51522) (w 0x954320808301ae 0x2304204819d09d6 0x212c67982350ade 0x49c45d86fb1436)))))) (q (q (q (q (q (w 0x20e1908003111e 0x8a400580f514d1 0x8d404188a7192a 0x223c50d8cf31096) (w 0x49c45d86fb0006 0x23c0cf40038642 0x147422a8075098a 0x201c0a68c010162)) (q (w 0x9f427382110a4e 0x2c1948cf304fe 0x3b463740838df6 0x24d2047c59f0dd6) (w 0xca4679827d04a6 0x2312067c6fb0016 0x23ec46188cf0e66 0x75460988270cee))) (q (q (w 0x1cc44684b718a2 0x226469989bf028a 0xd441e080cf011e 0x20c45e859f0df6) (w 0x23e0058329033a 0x70c1018b811131 0x20c45e859f011e 0x2c19483510782)) (q (w 0x20e0ce86eb0df6 0xb641e483830ed9 0x102c04f87470172 0x269c35d86b309b2) (w 0x1dac49789fd09e6 0x17244198829104e 0x3b425b86eb0b3e 0x229c047c0630aae)))) (q (q (q (w 0x83444681c3006a 0x84445e82031132 0xa8438e88c48173 0xfd41f6826f1012) (w 0x1c9436a87ed047e 0x319c127890312d2 0x22f444c80b9192a 0x67437d82110406)) (q (w 0x23c44640b98012 0x32040a288a700ce 0x13ac0bb81cb0236 0x1d22067c0350012) (w 0x2304414821d0c82 0x1514153861f0b92 0x8f40cb8193083a 0x12dc0ea848b1122))) (q (q (w 0x19c024888d0a42 0x240ce84eb0282 0x149c45e859f114e 0x21d433688c08237) (w 0x23ec46288d50e46 0x209c2a28555125e 0x75462889551052 0x26c0cc41418b3e)) (q (w 0x1f0402685210916 0x23bc04580bd018e 0x51406b8141111a 0x1b1c36c83ad0236) (w 0xd4c1e08b290daa 0x1bec2088993069a 0x22f4004819d0dd6 0x26e0418c730a4e))))) (q (q (q (q (w 0x9fc44688ef13d1 0x15545b388c48237 0x109c2fd89a71186 0x274c4148827125e) (w 0x12dc0ea806318a2 0x1fb431d80d70236 0x12c0238251028a 0x1bec2cf809b048e)) (q (w 0x33c44c80350dd6 0x2e46398527117a 0x191a04dc8a70106 0xa7c44680c70d36) (w 0xf041378141045a 0xe7411f85a901ae 0x34cc36a83270fda 0x240c64089690e4a))) (q (q (w 0x26c64a8c67049e 0x149c45e80cf1132 0x20c00480b918e6 0x20e0ce86eb0df6) (w 0x9fc1d681750335 0xec45c888c48137 0x1fb41a689bb06fa 0x7c0ea809b1652)) (q (w 0x26fc5d58145111a 0x7e0028007033a 0x167c25a85fb12a5 0xa0431d8b671186) (w 0x319c4dd8247114e 0x72c59487ed069a 0x2024462409b9132 0x23ec5dc40b9875e)))) (q (q (q (w 0x135c1e483cb080a 0x2c544aa85f1104e 0x2d9c46184b50b9e 0xa142cf8809118a) (w 0x3b40e585570136 0x149c45e801f1132 0x20c37586fb161a 0x187c1fa8026803f)) (q (w 0x8e433683190e3a 0x2f9420188c10b86 0x2314414892f09e6 0x70c2cf88090b92) (w 0x80c44c855701da 0x22f4106888d096e 0x80c44c80b90422 0x274204dc211117a))) (q (q (w 0x167c04785c9085a 0x319c453863b00c6 0x12dc2ab809b0fda 0x80c45e888d1132) (w 0x7c0e18211041a 0x49c45d86fb0106 0x20e399889e803f 0x1ccc44f82c115f9)) (q (w 0x26e0eb8b94811f 0x235a05cc83b1a19 0x2042067c3b70202 0x138422a411b83ba) (w 0x199411b861a824f 0x5d607e83468283 0x67e38b825713b5 0x2f720dac32d0699)))))))) (q (q (q (q (q (q (q (w 0xe43a7421d8d7e 0x87e2cf89f08073 0x1b2a021c043065d 0x16b42264235896a) (w 0xab466d42398b4a 0x22fc009423d9446 0x94601a89a6847f 0x95e37d84e70a41)) (q (w 0x22ea153c57d12f1 0x16c422a42ad96ae 0xb6611783408583 0xc6608489171225) (w 0xbc445387d31119 0x123c325432f85da 0x58c0af85bf0016 0x26e21c1c1b7037e))) (q (q (w 0x2e440543af9922 0x1b9c5f284090c66 0xede23b81988173 0x27e44af88fd0015) (w 0xc844658cb50d7e 0x1a400543f592d2 0x2f4208c8a700de 0x30f2176c2d505da)) (q (w 0x336c47844678f32 0x11ce33b898d11f6 0x46223bca6b114d 0x3c01c41198c66) (w 0x22ea007c44b0886 0x14cc3b8403983e6 0x1632225c1ed093a 0x2c52227c44f08a6)))) (q (q (q (w 0x252c39444878d1e 0x16b404f81ac893b 0x1386500872a813f 0xea41cd853b10f9) (w 0x259c37c8a3b0016 0x4242928bfb0bba 0x1884434858e89ef 0x1246588baf0a72)) (q (w 0x5240a58cc50422 0x177423785250212 0x9dc453446f92ce 0x14ce1d483408a3b) (w 0x100229cc231114d 0x14ca17ec73705fa 0xc941a345338202 0x7dc0a2453b81ea))) (q (q (w 0x149423785b28ad3 0xc450456f8212 0x191448182768007 0x25da118c7ff0462) (w 0x17e420083fb0646 0x13da13bc2030a66 0x1bec50d446f88de 0x15a400144f79096)) (q (w 0x13dc2b7851f116a 0x231227bc1051176 0x12dc27d451f9452 0xb8a299c6e70812) (w 0x22ea171c6410812 0x11bc45a8003121a 0x3332001c8bb09ee 0x1da442e446f841a))))) (q (q (q (q (w 0x271421d84f089ef 0x21b443988e11276 0x1b8c26a8715109e 0x6fa278c6ff0b32) (w 0xc285847d130a 0x7dc42580a70752 0x49c11d809888fb 0x11f426084c70d36)) (q (w 0x13c445a894d0e5e 0x23bc51387390462 0xc0fb85c5111a 0x15741cd837d07a2) (w 0x21a446283a91132 0x20441de81488133 0x15741be8131096e 0x7dc4a6889903c2))) (q (q (w 0x21a446283a90006 0x49c3718810824f 0x15741be800303c2 0x21a446283a91132) (w 0x128c3708836824f 0x223404c847d1182 0xf4437f855d024e 0xea41d388c51132)) (q (w 0x16642e2837d10d2 0x248446140998006 0xc0fb808f024f 0x230401f872a8463) (w 0x30241fb82370782 0xc8c338873915f6 0x17141a081f70f52 0x231437f80030b32)))) (q (q (q (w 0x7dc45e8c550462 0x235a118c0030a16 0x160a11dc6c10daa 0x22d446085990396) (w 0x22f446188a11132 0xc844ba87a90dee 0x2521cdc51f0006 0xa41f584750fc2)) (q (w 0x28f413f8a410326 0x80c1a082770ce2 0x28a41cd8739012b 0x8a41908cf28327) (w 0xe6e1a0862104ef 0x178c42b83210bf1 0xe6c0a480950422 0x64a04ac1930422))) (q (q (w 0x114c0584315862a 0x3542f580c302e2 0x11c005867100ea 0xd4c011827f052a) (w 0xfac0a28cf31436 0xc844ba86c50dee 0x8441a08621062a 0x188413b80950326)) (q (w 0xc9427440958682 0xf44604800b128e 0x8ec11482d91322 0x8c2058c0950682) (w 0x2560588095158e 0x14ac058c6f901c9 0x52400186210a16 0xc843d4879e81cb)))))) (q (q (q (q (q (w 0x1d20b8c0030a16 0xc845bd8cf30452 0x50c1a080230c42 0x5f4072820d02e2) (w 0x26445e4095812a 0xc33d88c08133 0x21a446288bd112a 0x39645380950752)) (q (w 0x22541d580991141 0xea443488c5117a 0x231437180e5012a 0x22d4633809510d2) (w 0x2262072c0951096 0x1bfc46241438aba 0x22820b8c09510d2 0x21dc4178099030a))) (q (q (w 0xdf444c81710e2a 0xea443488c50286 0x1044e24143812a 0x142c3578099113a) (w 0x39421483a91132 0x22f40a18003012a 0x25423c884a8083 0x133a04cc0410422)) (q (w 0x5242ed81f310ce 0x29bc46180031492 0x26604c80410422 0x2644608af90f9d) (w 0xdf45948a6f1186 0x25443488c5074e 0x1792020c0410422 0x29bc4614095931a)))) (q (q (q (w 0x219c45040998422 0x7cc28480190b22 0x10404c8003129a 0x2664a680408033) (w 0x4c37188950eb1 0x42408080d70852 0x22f400180990082 0x1ac45340038032)) (q (w 0x10637f86aa8033 0x2312035c59f05a5 0xd3416983d3189a 0x223445e84b71926) (w 0x1704612853d1132 0x146c0278c010b22 0x844662846f0006 0x19cc005814d0386))) (q (q (w 0x2eba04cc6fb07ae 0x1afc36380e5963a 0x229a04cc6730132 0x1cbc005414384e6) (w 0x5c65d5810111be 0x125a0bec3090551 0x22820c9c0971652 0x2232118c8990392)) (q (w 0x8ee033889903be 0x2234051896f158d 0x10d411d889903be 0x8ee11885b90bea) (w 0x77c4468c05158d 0x8c411d88f91132 0xd4c35f8a0c8463 0xc844ff80471a2a))))) (q (q (q (q (w 0x345431588ca8477 0x8ec00583550046 0xf7c3d5891719d2 0x2282139c2310202) (w 0x9cc039888d03a6 0x8c40808145158e 0x9ce45e82318386 0x9de0f181011131)) (q (w 0xa5613981e31131 0x8ec1ed80a70705 0x149451a88a1111a 0x5140f582310642) (w 0x9cc13b81c30292 0x5c462a423b852a 0xa5411d88a1111a 0x70c13981eb04ee))) (q (q (w 0x75c45e41718462 0x2fa0b8c23102e2 0x6dc22a8189098a 0x150c1a580470526) (w 0x8c605186cd0d92 0x5c445e81e9111d 0x13142bf84cc8477 0x21c5a787b3097e)) (q (w 0x2232139c0a70216 0x7960b8888f03ca 0x2fa13bc171111d 0x3c44ff88f7011a) (w 0x132405189c91a2a 0x3c60468454817f 0x1b341298543166a 0xd3414983f50d92)))) (q (q (q (w 0xa4e05f84c91196 0x27e41aa83810015 0xa4c14ac3db1a2a 0x9cc00540bf817e) (w 0x1b341298bd719d2 0xa54465834d07ea 0xafc310427389ba 0x232c1a689ff0462)) (q (w 0x267448583428463 0xbb44538a910c6a 0x22c2f78a591182 0xf6c68a89f9146e) (w 0x19dc56c82310782 0x2400280a3081a 0x228405f88c304e6 0x8ec0f28277039e))) (q (q (w 0x223a004c1c30642 0x5c4004889903b6 0x2fe39882a68013 0x4a0b8c5d50025) (w 0x8045d541cf87c6 0x7963ea801283b7 0x245a118c9f50025 0x2564067423b8006)) (q (w 0x9ce5468012819f 0x4a13bc2eb0025 0x81c3ec429395ce 0xa9e4188012852b) (w 0xd5a15fc8710025 0x139c0b742d98642 0xbae37189ea82df 0xd120c2c55d0309))))))) (q (q (q (q (q (w 0x7c40de42ed871a 0xbee16682fa837b 0x21ba11ec2b30479 0xc18c431583a6) (w 0x6e2cc801a8633 0x67a1a2c32914d9 0x7ec330419f8e32 0x2b605682ce83f7)) (q (w 0x99a167c6e50671 0x1bfc355887709aa 0xc0445342678026 0xc0e18188a68603) (w 0x229a182c305114d 0x8a4453422b8456 0xbde17b88a68453 0x229a186c30d114d))) (q (q (w 0x1914453430f861e 0xc4618888a68673 0x229a17cc2f9114d 0x1c4453407380e6) (w 0x1be03788a680e3 0x229a034c069114d 0x9b4453422f845e 0x92e12588a684db)) (q (w 0x229a126c24d114d 0x8cc453422d845a 0x93e12788a68467 0x229a138c271114d) (w 0x9d4453426f84de 0x94e12a825284eb 0x90a120c2550481 0x95403a424384aa)))) (q (q (q (w 0x956187827480eb 0x259209ec13d0a39 0xc843d4434b9652 0xfdc125839c86af) (w 0xffa1c0c3d5069a 0x1bc0634383861e 0x2a044c0890606 0xce4351439b849e)) (q (w 0xef634089108757 0xf8e18282f90505 0xfae4428847060d 0x1c400c826d0661) (w 0x22ec21487b084db 0xb062da82c08663 0xfd644686391541 0x30a206c24f0699))) (q (q (w 0x10a022c0c7008a 0x20843148627056a 0xe4c47d898d0cee 0x1c44e142b5870a) (w 0x92c045834a886b 0xd2e186826f018e 0x2a237c08b1651 0x11e60a684758032)) (q (w 0x5245868c731379 0x26224bc20308fb 0x300409644bf8032 0x4b637d84df175e) (w 0x2a262c0730299 0x59419544cd81ee 0xcae117857682cb 0x1472267c07119cd))))) (q (q (q (q (w 0x2e345d744e98622 0xd2633b834889e3 0x137c0028b890131 0x1426f84be8133) (w 0x9d419383e2897f 0x8bc1a043e39356 0x137c2784509820a 0x584055800a89e3)) (q (w 0x2ae0dd81bf02be 0x292a0ddc5390aed 0xbdc141451f8a72 0x150e0348b408a7b) (w 0xd3e1a7829704e1 0x250a274c06f09d1 0x120a2b7c3c50d06 0x1ca4488893919ca))) (q (q (w 0x120e37f85fd15d2 0x1b9432d82210c15 0x1b941c9865b1596 0x45e24681168afb) (w 0x45c260878b0a41 0x123618789ac822f 0xe9c425824b05b1 0xe9e10c826e85b3)) (q (w 0x11c14182290a39 0x16d440f4047849a 0x15fe1808282849b 0xcf2023c04704e1) (w 0x1152089c3290226 0x10d423c433d8ba6 0x11e6294821115a6 0x148c580856b0679)))) (w 0x67b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,12953264180),(4,4362502177),(7,123624766588126532854784018),(8,12101532525202183069701),(9,8322211925),(12,84121834545192),(13,15827743312241110491157),(15,869278846426718239),(19,1859774),(21,14228693133),(23,9335151512112028197038),(25,16980385985),(27,279807698323500492044639010848),(28,14362222686),(29,436884902009806879),(30,1697280620208058392580),(31,1724947383538425943),(32,1711436583582212125),(33,2619698892536864374823),(34,7674638256168252833927),(35,70124560519167615516966952),(39,9076770979996205637767),(40,1843241),(47,12101573074643205824517),(52,79723788034088),(53,37782510891624570758094877),(55,79723788017704),(56,84121834528808),(57,84122371432488),(58,648593671881523241),(59,119860794851527),(60,131956429430928),(65,1139543209829449888),(68,7674624745369370665000),(71,1139543209829204127),(74,15237573616967300743238),(75,1139543211641413805),(76,7969961830873352577159),(77,4169401060405117722655),(78,1720443782971269151),(79,86441110967250403264249873),(85,67102393526067036335349892),(86,594278322173007958098568274055),(87,549710667369788647087642116230),(88,135254225616948),(92,454914145603846164),(95,1139543211977056444),(102,604172774658065048909860995124),(103,1139508572796952628),(105,37782141889192951520952351),(109,76473782494107422701117597),(113,4612077876679644028959),(114,74356907868130566590316676),(116,508962289538809894),(119,9445872508950931685428),(120,981897979001708685),(122,84122639949876),(124,86321663205428),(126,117107988783156),(128,86321931657268),(130,84122639835188),(131,1013427027905290373),(132,117108257234996),(133,86321663090740),(135,117108525670452),(136,117107988668468),(137,534854479835150058086298845237),(138,563012082606768176),(139,5192905997880644498999327881298065),(140,195720318328917),(141,309520072249196622269001211929),(142,1026939476591665204),(143,1787946096174227460),(144,1139543212245393585),(147,16106922071),(150,118761685950654),(151,77380587606836832525320352),(153,4612194978517433884697),(158,70124191530241297738801192),(160,8892375604548789968948),(161,1044926384022028328),(163,74356907868128916114972820),(172,1031441424602669108),(173,14130660868557658964004),(178,945858736622305427),(179,120407060545683),(180,16980295892),(181,623979815212817127169307402387),(183,122060220776595),(184,1531271707766267929),(185,549711270762787298127209709710),(186,9002970472558433034292),(188,8892375591354717569198),(190,72846488364282292471103628),(193,9445872500154771898583),(194,1585335794820964381),(197,279807698175895012607363776544),(198,9298154414233064145051),(201,77380587615855578464133308),(207,626470506219318860588716105780),(209,4612077878328240283677),(210,5760439563852157033776580529463316),(216,8228220739408004063368),(217,9335065929974743187604),(218,125907034751028),(220,14027382918),(221,1031441422924283944),(222,67102504229048926839382158),(227,135255299727412),(231,436896998315573313),(237,86321931624581),(242,12544222867120810532889),(249,7584071767),(253,549703715124060716878649311377),(255,132506252222623),(270,134705074340055),(271,210013230948383),(274,59156568563266547544185103954687098884),(276,95118829191208),(277,95118829854760),(278,125905692565544),(279,90718635196456),(280,436896998315261972),(281,125905155432488),(282,12987070839973862948949),(283,125905692565556),(284,224306748031007),(285,116008745599028),(286,1720571877216624687),(287,391859901187727385),(288,1026915284114505769),(289,1026911433608568873),(290,1026915284114505781),(293,11745419304),(294,77380144799410672119767247),(295,11208286248),(296,102763675810611521443708948),(297,95668719894569),(298,8892375584755567099944),(299,122060220711059),(300,3547423),(301,12885237785),(303,4612208495364099522620),(305,33551012250551835888664620),(307,436896998315434013),(308,66498779238544706290983045),(309,34156249986664490223484972),(310,1108013611706556456),(311,792724804889280552),(312,1044931881714614312),(313,549486988999696413),(314,1044931881714384936),(315,391859900852183065),(317,2361467000100271521822),(320,1135011021691519029),(323,7464808182514804135206361469042733),(324,14020088513049668231213),(326,484581366492113012503547223543379399229486),(328,9076811516241478590662),(329,12986944728738264948768),(330,140750441652369),(331,12819341489),(332,1616849445528829960),(334,10200981545),(339,3579091736499086163988),(342,188030850416662),(343,86441664311034065799340054),(344,4612077876679308206105),(346,1022576255551019653128155209768),(350,124825649438156246720233486),(351,436896998315253785),(352,123710025162956),(353,954848893111279751),(354,118210453455007),(355,9445872482559699771552),(357,4949482416688577880360226479358100),(359,126035128889805807785902133),(360,131402243891334),(361,37782510954689810357551133),(363,65893467737977604552229006),(364,1107991623889223720),(365,9445872502353861918877),(368,1153027620096835759),(369,30528956027997584028368913),(370,139103053717710),(372,111225344864161882050142253),(373,12544348973407935283220),(374,73751042726502088359551037),(375,9076798002144061431967),(379,106114751782952),(380,132503030849576),(381,477902587829124472164515381380),(382,8892344059559652221088),(384,106114751766568),(385,97318390079528),(386,132503030833192),(387,14094924823110083133510),(389,132503634845841),(390,106114751537192),(391,132504104607784),(392,132503030603816),(394,11806425149670160588817),(395,8855301951524279926928),(396,1013430876732858420),(399,2324523968508660645906),(400,1466420),(401,12550823988),(402,12013690932),(405,959350842195345448),(406,125907034955828),(407,68010047035894848035495985),(408,1540348726613368857),(411,37783433390982036237852701),(412,132506789388328),(414,9445818456958974992544),(415,6494006103054195196039),(416,103365100077108),(417,1098981675118133300),(418,63475689939775533016580243),(419,1098976176620339252),(420,1860105407789146216),(421,515041393064767318654222139432),(422,1556646),(423,74357498046828092725690408),(426,95118292983860),(427,117110606078004),(430,125358352932996),(433,62870636594538024132477063),(437,10201079861),(438,126035017979635242799374362),(442,34155622684767196247490577),(443,118207835963539),(444,76171403532808471092543643),(445,1585320401322909713),(448,7121235933957905948712),(449,9445818439365110792232),(461,91819019894824),(462,106115557081245),(463,12953575454),(464,103916399468596),(465,139100906020916),(466,139100905914525),(467,792724803009445925),(468,106115556941876),(469,72846562344935913623519272),(471,549501283724935238),(473,103915459944500),(474,139100905906228),(475,594282856124500891624589729946),(476,3579082729298287919126),(477,7084410015748688412725),(478,1612345847981924422),(479,9298010295745312423989),(481,1720571886343880798),(486,1481734860644581396),(488,106115691282591),(491,972883633055670408),(497,8892375596850195005480),(501,1927602769901633606),(503,9445872489157440684189),(504,169882734673982),(506,12101712692829194076185),(510,37480722248663321169764398),(515,1153027620096835756),(518,12751790120),(519,436884901539864605),(520,80274080735272),(523,115465993126336620340576303),(524,8449599695888791535749),(525,4612122919273859915805),(528,3449191),(533,725163659088871452),(536,12101573072442370629639),(538,8301994206003068969000),(539,999917327729557663),(540,10201079849),(543,125908511367220),(546,108313439240333),(549,57430138360374167539490960),(550,224306412503116),(551,1008927826794635420),(552,532376178953163744818315624477),(555,812186592599971418775486529540),(557,940940819941250617650820399181),(561,66498779238544706425299091),(562,15385147562957692182545),(563,122114716118264213965963270),(564,76170738859983188368326692),(566,304562569583731466139190165524),(567,869299741980237965),(568,436896997912608790),(569,1860048775490813990),(570,689131016531509288),(571,125906698272808),(572,1013427027099983912),(574,972895727750717593),(575,648580474587324424),(577,7748766871445835674862216548925484),(578,14648255077280829923332),(579,287235338153339365326766473236),(580,563003284097769503),(581,1004404982089474194),(582,77380587593311187820027944),(584,633899657944414607843815456943),(586,14497276094),(587,972895729965310105),(588,1630351),(590,36876406957862187805835326),(591,218254735982601),(592,174278633439308),(595,1139543211641413684),(597,31435650401707508222795784),(601,1139531116677685405),(606,16107995241),(607,65289927318514504312086568),(609,9335137992517187469517),(610,972865490711093288),(614,959350843269759108),(615,972894627769131048),(616,108313439338637),(622,86321663098932),(624,36875705765372818387845142),(628,8892375568811239186472),(630,15385147569556373020724),(632,1108004270019092614),(633,1531274456545656852),(635,3023121),(636,12885336089),(637,287231408959917638049996210196),(639,69219305198682468769243342),(640,990910679573102740),(642,1153027620230922397),(644,846760851511083048),(646,9335137996365948010660),(647,139103322218702),(648,66497856833787026402918545),(650,29319919527919614054105110),(651,22951977047),(652,122060287959238),(654,1044931881580167208),(655,125904013918248),(665,30528956027997583424258065),(667,126035018123768025208995866),(668,125905154768936),(669,1098968479300739124),(670,869296994543566888),(671,7584014367),(672,37782400143611083771740192),(673,53198639737299335484858408),(677,115457027801523174005637151),(688,1477237858623922246),(691,29017651170518961356374044),(692,869282149525782664),(694,13245230674814739619845),(695,210015110045743),(698,139103053660317),(699,117108995465268),(702,37783433336941040000999469),(703,869296994543583272),(704,1139543209829195929),(708,13134550210374361849892),(713,3579078225696647258134),(715,135252682326188),(727,29017724957496355706208286),(733,1108005919353659551),(737,16980549732),(742,9445746381770133455005),(747,118211795427462),(748,11879637129),(751,125904350126132),(755,4612068869480053448724),(756,3547457),(758,869298093988085920),(763,210021687206001),(765,1860048775491076134),(767,9224480056518830080178),(772,14056941462203841421393),(774,15385579921719079895100),(775,196820165476439),(778,139102516387892),(781,1062977070777794724),(782,77380144857966262764306577),(784,135802303709236),(785,122060287959187),(790,123709958054101),(792,122060220809414),(796,9663881225),(798,563012082607030357),(799,125351909728297),(804,4612122919271846379549),(808,34156176249234388490338350),(809,7342596869989313257617),(811,37783101318059662709833774),(814,33853944789827131569438764),(815,9445872513898264404125),(825,968391028141875336),(828,196820165476431),(830,34155733495845924578508832),(831,15938549880221713530900),(836,1531279404482338836),(840,14020088513049064284205),(844,468428243155410966),(846,1603336998385786921),(847,9039760383413524357277),(856,563012082607071317),(858,37782326446705681499455508),(862,15790962430028167135282),(865,8117540287063797563444),(878,118761685926095),(889,1139543209829343284),(891,16443547700),(892,16443416628),(896,37783211944483109334548540),(897,1711436585125765173),(909,7859258839083149664308),(912,8117526774614708133940),(915,188574633697374),(919,720660062952104071),(922,8117553797861739757620),(925,37783211944479260641034262),(928,213856219611140),(929,869298093987987615),(930,213858904293420),(931,218254266122244),(932,15385052987366524493860),(933,222652312633348),(934,67964530076134071287726443417920053277),(935,224851335888900),(936,945840594076459060),(937,1878051627853185044),(938,122060287959206),(939,864796144500588702),(941,14020088513050473570349),(942,1711436585461653596),(943,14315015698960621871108),(946,196819360079910),(947,227054989860889),(949,3547409),(951,972865490711109684),(953,1153060608666992819),(957,139101174472878),(958,3547417),(960,5192923329947888899567644306800796),(961,1153060608667254963),(963,4612194980716322463769),(964,3547421),(967,4612140935322375217214),(969,3252517),(971,3252519),(974,132506252222621),(976,3547433),(977,213861052039244),(978,216060075294796),(979,217707194990636),(982,220458121805900),(984,12617996332615759814681),(987,222657145061452),(989,1032479775533247790653549084724),(990,508954591010955281),(991,7637744768020833730696),(992,62569032400989367489888392),(994,3252537),(996,3350841),(997,124826092304153396034289690),(998,15385134060406556999730),(1000,19345063877848428137775132),(1003,945823972414286739894553780254),(1007,3320796782121629925382),(1009,1585320400517324825),(1010,1540278906819698713),(1011,3252549),(1014,135252883652780),(1015,3579060207452061687830),(1016,37783433323428041827393568),(1018,287231408701640696422654517268),(1019,4612122919272450531357),(1020,217709342736460),(1021,14020088513050473963580),(1022,108312969576589),(1024,959350843269857414),(1025,117108257235078),(1027,1108009218089877719),(1028,563003283292282909),(1030,76473782494107423841968180),(1032,37783211944482009554321440),(1034,5132068672287477158941551637012628),(1036,3514711),(1038,14056873898312282120217),(1040,210015110438974),(1042,1153027620096704657),(1047,3514721),(1051,309521886338924840862301683772),(1052,3449189),(1053,3481957),(1055,6493974569610130817105),(1057,8449599695888791928980),(1058,1108019661637845044),(1060,58488547110658666822460959487942819872),(1061,106115557081140),(1062,563012082606784560),(1063,37783433305411993446514748),(1068,3136320334185749331972),(1069,12544240884268098887705),(1072,31435650392705808942235656),(1073,1032498816114906718314271637556),(1074,563012082607046716),(1076,139101174472756),(1077,106115355779217),(1080,4612122915425703157785),(1082,1531279404348096532),(1085,210013231210558),(1086,968358592548855860),(1092,711654512695975969),(1093,77380587606848379209236637),(1096,123160269267102),(1097,15385107028362559897677),(1099,15385052987366054330388),(1101,15385327715191540777061),(1105,7121298999746992775313),(1106,1139543209829146769),(1108,88521223381022),(1109,37783433323425292444385340),(1110,65289816399338940839026741),(1113,125358553669749),(1115,134698496589876),(1123,188022797295698),(1124,84122438606985),(1125,16510337076),(1127,210015110283326),(1128,1720437185901502495),(1129,4058720597063177322528),(1131,1098981675118002228),(1132,122060220809287),(1133,3416421),(1134,2353039321721917269672125079879748),(1135,968361341596360756),(1136,3383639),(1137,1585320400316006429),(1138,3468379736411123925000),(1139,3416445),(1140,3121505),(1141,309521886338974382107604516944),(1142,309521886338974382107604516896),(1144,210014909112382),(1145,193520556802127),(1146,4612122919274463871008),(1149,3383679),(1150,1098981675117879348),(1151,37783211921961261162004511),(1152,436899197338763296),(1154,37783212016548400826384464),(1155,119858781192347),(1156,4612122919271846354961),(1157,16442687540),(1159,1013428674085724296),(1162,549492487027695647),(1164,88517129011230),(1165,118210452422686),(1166,12544308441011691626564),(1167,1585320401255530525),(1168,7584096343),(1169,3137889),(1170,1724931989905735712),(1171,1720435537103675423),(1172,227055460081726),(1173,2941271),(1174,1589832797848846374),(1175,3416405),(1176,9003056068993060839629),(1177,29319919527919614859722784),(1178,14429765779),(1179,14429962418),(1180,210015110414430),(1181,3449173),(1182,16510238783),(1183,3514709),(1184,1860038328989499414),(1185,210015110414398),(1186,783716505653289012),(1188,8191070527389791625358),(1190,84122639433780),(1192,16980549716),(1194,287231409033736142290602426388),(1195,3320765255823988736044),(1196,16980549684),(1197,8892402629996791210129),(1200,117110606028852),(1201,1585320401322631193),(1202,7121298993149788815517),(1205,73752592523266991143436312),(1206,16510337171),(1208,1153060607123234868),(1209,227054990139423),(1213,4612122917624860950560),(1214,4169419075902467743775),(1215,12101532542244747419653),(1216,227056735150142),(1217,141304224686144),(1219,210015110283311),(1221,123709488275615),(1222,3383655),(1223,1607842248153153574),(1225,1728678),(1227,4316975014095111045152),(1228,37782068079683264107937804),(1231,16040648878),(1232,196825936961637),(1233,1107994920008982580),(1234,716156463324733575),(1235,102762974726246480662921222),(1236,14429765684),(1237,14429864102),(1239,12987471685079710531616),(1240,1711436584387518493),(1241,122609976574111),(1242,1711436585662906428),(1243,3837359667078278709280),(1245,869298093920936096),(1247,86321931657350),(1248,134153036398644),(1251,3449175),(1253,9335178527112722612397),(1254,3449161),(1255,31435650401713008196976648),(1257,31435650401713008331194376),(1258,1585320401457242144),(1259,3320765255821304053764),(1260,1585320401457127441),(1261,139100905914420),(1262,1837521980522930254),(1263,9335178530961013309619),(1264,309521886338924839761984585760),(1266,139098758094900),(1267,12101532530699741110277),(1270,117108525670534),(1271,126034501659974905484714052),(1272,210013029621791),(1273,1724931989905834064),(1275,139098758209588),(1276,103915527053364),(1277,12544308442110800461844),(1279,12751806599),(1281,1153054008711315613),(1283,1585329197751697440),(1284,309521886338924840862301519904),(1285,3514697),(1286,1098976177224319028),(1287,1153027619291390109),(1288,117110941655092),(1289,27203708975712865310048287),(1290,3121493),(1291,623995531359238160629116338228),(1292,8191138089630942093469),(1293,16510214196),(1294,1711436585461653564),(1295,4612185971318581575724),(1296,14020088509750529458235),(1297,210014908588079),(1298,15200626083974682779665),(1300,139101174136884),(1301,720662262310830213),(1303,14020088509750529646652),(1304,15385147558010427047996),(1305,3481969),(1306,959364588843016244),(1308,12101573074642400837702),(1311,1031422181739896884),(1314,117108324327476),(1315,13134604257418583777348),(1318,12987070831177568067609),(1321,3579082729299630407712),(1322,954848892909838389),(1323,135802303840308),(1325,139105066647604),(1326,139098758258740),(1327,29319919505397767626555414),(1329,7748434239113395339411),(1330,117108659953811),(1331,9003002018100078477460),(1335,1085491218207735860),(1336,1139528917520195737),(1337,972864941223780500),(1338,108312969494662),(1339,115465993126336620609208367),(1340,122060220833945),(1343,96718234826099057001496593),(1353,72845418376549429549342860),(1354,1153027620096835743),(1356,122060287959250),(1358,31435650392705809076453384),(1359,76473561164703735578198173),(1365,4612068869479717904404),(1369,210014909112414),(1370,210015110439006),(1373,73752887684684622807072900),(1374,23576857594774246954082331),(1376,122057536045215),(1378,105565935476894),(1380,1535784652907249672),(1388,123709689569425),(1390,37783211944482007742152735),(1391,222657614962764),(1392,35062427860559644097486873),(1393,135253286338695),(1395,12987070831177568526368),(1396,499949041762123820),(1397,1860043827017605158),(1405,132504104681649),(1407,3481959),(1408,77380144799408473029337248),(1414,118757994471557),(1418,287231409033736142291944603668),(1422,1107994921686679684),(1423,9445872513900143747260),(1425,1932101420115869704),(1427,4501501003276764282912),(1428,12953575596),(1429,4501514514075646394400),(1431,12101573076290526912520),(1443,130307430326404),(1453,1585320401456799761),(1456,563012082606784572),(1457,9445872513900143747292),(1458,972895731307511961),(1459,139104395731104),(1461,209465354625086),(1462,1860055373164904535),(1465,9076811512942943682697),(1467,29319919527919614859411478),(1473,3579091736498750619670),(1483,279807698175895011507852148768),(1485,2535588431865492539136796390588438),(1494,7047219239443092963360),(1495,1108004270019092678),(1498,42540427918933105754469532497816829984),(1501,11745411231),(1502,846779399948766841137961050116),(1504,227057339342942),(1505,4501514514075646296096),(1507,9445602263833949479057),(1508,4501514520123631452240),(1509,1585329197751713884),(1510,1842007985816510510),(1511,454910297111822356),(1514,12101573076290526978065),(1516,1855540226450571272),(1522,1531279404817883156),(1528,9003002018649834406021),(1533,972883633055670420),(1536,1108004270019068111),(1540,7121289985950399848601),(1543,1108007568822436055),(1544,2695489),(1545,4058720597062372016160),(1546,72845344589573134576918664),(1547,9445818463007429746864),(1549,15638233129),(1552,118210252128422),(1553,5192923328738667914020240177209492),(1554,1008928926910234782),(1555,13826056359),(1557,9335065929974743187652),(1565,4612172460519766794272),(1566,108209708009454543634235398),(1567,4612181467719021535264),(1576,1585320401456848913),(1578,8265105231901107626132),(1579,1013431976379072665),(1580,454915245249708054),(1604,7748474781955536355475),(1605,240188478282967622498522669102),(1613,188022327025683),(1621,14362091615),(1622,13577312602188096593959),(1623,1108007568553853094),(1628,119311306506264),(1631,196820165501015),(1632,563010433540956247),(1633,4501514514074706370585),(1640,210014908981327),(1641,1783477685281546316),(1642,13577312605488242360365),(1645,1612356293946572838),(1647,210019539624030),(1652,945843343459516563),(1657,135252883685548),(1660,1783494178157273166),(1674,12819202207),(1676,126035128804232467466305562),(1683,46246430547039911959314453),(1692,1013428674085724308),(1696,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b404583030551 0x19b411686188ad7 0x1c400545838dde 0xa8428e458b8032) (w 0x8a44e0429b8536 0x163607a88448543 0x1a6127806904dd 0xa822c7c24f1351)) (q (w 0x3a150c959076a 0x18a2007c0df09de 0x29422a40df93f6 0x2b6402280c5011a) (w 0x2a60548454814b 0x2cba1dac3010a79 0x19b42b5405b80b6 0x239c51782ea89df))) (q (q (w 0x228a175c555125e 0x11ac265453d861a 0x22c06387bf0552 0x132e293875488d7) (w 0xd0a167c409059d 0xb5441f43438646 0x10c22b5c6950d26 0xb241294431885a)) (q (w 0x9f613e82528593 0x76c435833f0015 0x12c16445a9811a 0x16602c87de8593) (w 0x4b22d9c3851441 0x914137412d8a4a 0x43608684188b73 0x9e613c865d0e05)))) (q (q (q (w 0x1cc3398801029d 0x53e29281c31112 0x32ba2dfc96d0015 0x10ce37d8433049e) (w 0x162c224842304ad 0xf5420645c180a6 0x1236399848c8ba7 0x9122eac1f10701)) (q (w 0x2a406242458672 0xc44054c1ef182a 0x130422a41ef80e6 0x2a61888c150152) (w 0x3024049866f0551 0x28ac00540938762 0xd4419485dd8b16 0x162a2f0c6fb081a))) (q (q (w 0x15a42f1c19702be 0xc0417b87ec8bcb 0x17c6125877a8bdf 0x17d61ea834d07ee) (w 0x8b40be802b0c35 0x584225402b8cca 0x112e10183f682fb 0x16622180590891)) (q (w 0x110e574892712ad 0x19f215dc2bb04f5 0x10cc4df45f98b3a 0xfbc61189b308aa) (w 0xf6c1ec83a505b6 0xb6e25981ed0bc2 0xf1c60985f904d5 0xec0eb838906fe))))) (q (q (q (q (w 0x1cfc16d88a10b3e 0xf7c2a284b5111e 0xd6c2a985470b8a 0x32b4021426b9186) (w 0x1cc25980a88bf3 0x7ac0eb888d1142 0x22a42f040a98386 0x304a305c3c1078e)) (q (w 0x18662ce84a50d02 0x51230fc6d513bd 0x26ac12789bf0bc6 0x34541d286690c3e) (w 0x178e0f685e107b6 0x170c33184ef153d 0xcd444b44ef9182 0x21fc25b888d09de))) (q (q (w 0x2ba422182ab1826 0xccc1c4837f179a 0x22842cf803b06fa 0x182c30c89dd0bc6) (w 0x154c135835b111e 0x223a19ac5450a8e 0xcd4054c1e90152 0x7bc446433584d6)) (q (w 0xea0f7c4a3096e 0x182c45086191916 0x2a41ad888f0bc6 0x1b442c144438a8a) (w 0x170c3318723153e 0xaac31983a51182 0xcd431785450886 0x24c422a426b84d6)))) (q (q (q (w 0x1aa435086d10d0e 0x22d4538836a866b 0xd6c65c426b84d6 0x6c409643a58a16) (w 0x137c07b858b1532 0x22d20d8c40f1142 0x6c41b543a5874a 0x254444c83a50a06)) (q (w 0x22642ab88b509be 0x51a135c26b0a8a 0x40c0f685030d7e 0x137c285888f1972) (w 0x151424488a106b6 0x155445a855d1132 0x165a0a3c26b118a 0xd640a3426b9a2a))) (q (q (w 0xe9653988a0828f 0xd342c1824b04d5 0x1acc4784443804e 0x294043800a89df) (w 0x29620882090f7e 0x2b6405280f1018d 0x11f2078c4110412 0x22f4104c527040a)) (q (w 0xeea2a3c36b028e 0x93422a43bb958a 0x60e39884c30306 0xeec3338783126d) (w 0x1cc42db82c1017e 0x60e29383df0306 0x2232126c20f0989 0xe2c028824d06ea)))))) (q (q (q (q (q (w 0x7242c888c30a4e 0xdd62db88a1078e 0x60c1ba8a791169 0x18bc23944c39132) (w 0xb418b87db027a 0xf040a5890f14fe 0x162c1238b0d111a 0x1d5458e824d06a2)) (q (w 0x2a6431186db00a2 0x230c1c583df0df6 0x6e209ec5270a32 0x70c2f9814914aa) (w 0x130c2758519027a 0x22642a2818306ea 0x22f41b585270a8e 0xb542dc413d828e))) (q (q (w 0x2b141f185410672 0x1440968b73184e 0x22841e384df07be 0x4b629386fb175e) (w 0xb0445081070392 0x22f42c885b50b6e 0x22d41b5838b028e 0x226409e88c50ac6)) (q (w 0x22d41b58a790a8e 0x226409e88c50ac6 0xf1c22841078a8e 0x16442db82c11142) (w 0x41c53c88c30716 0x4f44628563116a 0x22f41b585471132 0x198c19a4107828e)))) (q (q (q (w 0x2c8c1f5413d96c6 0x92c1a641478c6e 0x1c1c1e583fc8373 0x330c60980370316) (w 0xde2cf867703a2 0x273a0c5c6770939 0x1412030c40900c2 0xfaa18bc3d503e2)) (q (w 0x3440cd43358086 0x11ac04584110332 0xc3429e8b29045a 0x92406f40d1840e) (w 0x4205892f0842 0x1ca4113887f1102 0xc6c1c283c90676 0x16bc4ab87930f2e))) (q (q (w 0x153437f86eb19f2 0xf241f840018abe 0x16bc37f89570002 0xb82000c55f0a9a) (w 0x330c46140df85ee 0x22340c988a1096e 0x1c2c0978bc703e2 0x151432f86c90dfa)) (q (w 0x41c45883b10de2 0x16fc4f684188327 0x66637d83d50ba6 0x9264618cdf0819) (w 0x210c2018637139d 0x209c47d824913da 0x22840f3859f0fc6 0x3440cc888d0c72))))) (q (q (q (q (w 0x22c41d88545096a 0x22f40c989831186 0x1b5440a40d1820e 0xec42e982c513da) (w 0x167c1e1419983e2 0x209c4c688fb1142 0x228425a84bd0fc6 0x260c46180d10332)) (q (w 0x41c45888bd0326 0xce4384813c81a3 0x260c017830f16c6 0x7600e8412827b) (w 0x92c141877b1395 0xb141a686d5064e 0x41c458819387aa 0x18dc01b41998a8a))) (q (q (w 0x12d40cc88a1006f 0x1514300813d1186 0x1bc438781071162 0x34444c88bd0ab6) (w 0x840128a6681a3 0x1dec135861f0536 0xd342df824b0c8e 0x1bc41ea82c50ba6)) (q (w 0x91c2fd40218df6 0x87c14385f8804b 0x19dc2fe85fb07d6 0x236c51988fb0b3e) (w 0x20a4413882d105e 0x12d401088a10fc6 0x22c42a288c3097a 0x230437488bd020e)))) (q (q (q (w 0x346447829d01a2 0x25c0178b290371 0x22c42a2829d01a2 0xda068c6f1020e) (w 0x18040c988a1096a 0x1c3c08388b10a8a 0x34445a8553111e 0x1c8a01bc8bd1186)) (q (w 0x1c2c0b0869f076e 0x584560857e82c3 0x22840f883d50702 0x6661d885910b3e) (w 0xc3444b8025074d 0x2234414882700a6 0x102403085cf139e 0x230446184bd096a))) (q (q (w 0xe040b083b4804b 0x1861d881f107aa 0x22840e880e70049 0x151401b819900c2) (w 0x22d42ab8899111e 0x41c45888bd01a2 0xc3c2034025853a 0x260c14e80970762)) (q (w 0x155c44c8545004a 0x22c445e80d1116a 0x12ec5e14025820e 0x2284446859f03a2) (w 0x41c4588317052a 0x230c37f855d1132 0x223c0128739118a 0x17544504037917a))))))) (q (q (q (q (q (q (w 0x226408388b10b3e 0x249466840d18aba 0x12412a4161894a 0x1dc1d54199849e) (w 0x18440b38415133e 0xddc42183790496 0x2c07d8329126a 0x1bec18784df0332)) (q (w 0x1de08683390dea 0x1034138822d1651 0x123c1d541b9849e 0xde422a86110936) (w 0xca41bb81671086 0x22440dc800b01f6 0xce408680770a42 0x175437d84df0dea))) (q (q (w 0x18e42554077861e 0x1a6c12a410d911a 0x1bc1ce80c70496 0x81c14a8269010e) (w 0x15f42414167861e 0x1bfc2fe863313e2 0x2d6c41388fb131a 0x59e0b381b9911a)) (q (w 0xa7c08682070179 0x6641378b290c5e 0x1034211804d0092 0x59c0058521049e) (w 0x22840e886fb09be 0x1442024c30f0baa 0x122c0dc83ad040e 0x2c2068b29079e)))) (q (q (q (w 0xc3c2ea88a102ce 0x12645e88c10092 0x11343a7822302b5 0x20bc0d687e30902) (w 0x221c442812304b2 0x5441e088cf09c2 0x24d41bb8351048e 0x12406480fb0652)) (q (w 0x22840e880771182 0x1bfc45a86fb0baa 0x34418788c5117a 0x41c4588545061e) (w 0x157444c85490ab2 0xa7445e88c50aaa 0x964478025006e 0x22642b1862d1169))) (q (q (w 0x41c4588033118a 0x16d427f4037804a 0x1bc1a540498b62 0x194c59440778466) (w 0x10cc05285bf04ae 0xc3437d820b08a6 0x10342378044814b 0x19dc2b540bd861a)) (q (w 0xda037c08700de 0x158c45a85450092 0x22c401988c51132 0xa42043c025020e) (w 0x158c45a86fb1342 0x23043fd886d131a 0x1bfc44c8395010e 0x41c4588033118a))))) (q (q (q (q (w 0x164443240c9804a 0xe5404388c10192 0xcc46288c31132 0x21e01281071162) (w 0x1d6c55a84170001 0x1de447388fb1466 0x47c09d87770eea 0x19dc07386ff19f2)) (q (w 0x16b421381468003 0x223431c81cd0002 0x17ac40340018c6e 0x82c37d807701e2) (w 0x12e40004007800e 0x1c14a4001911a 0x142c0068001061a 0x22c401988c50b8a))) (q (q (w 0x1e30088c3020e 0x4ec55a81a91041 0x1fcc3f4877d11f6 0x40e6840b00b6) (w 0x18dc073888d0c72 0x16e20589e68003 0x2f4052816f0015 0x303c56c40778416)) (q (w 0x403b82950bd6 0x23142e2850b000e 0x22d437d88c30066 0x10dc450862d0c02) (w 0x1e08388b10416 0x19dc2fe84a311b9 0x231432786e500ee 0x223403788c30066)))) (q (q (q (w 0xb3c3f5885517aa 0x22d410584bd0812 0x2314460864f0c5a 0x230c08388b10066) (w 0x2dcc0634007800e 0x2b6404685db09ce 0x4186829501e2 0xcc46285c50a16)) (q (w 0x22c410586fb1186 0x228416085b1020e 0x12445a86010b6e 0x11a2000c0070a8a) (w 0xebc5e483330876 0x230432786ff10ca 0xcc46184bd118a 0x21c00385910002))) (q (q (w 0x9408388b1111e 0x1e7401b4001853a 0x408388b1004a 0x140898ae2800f) (w 0xb0437d84f1175e 0x22d42918007006f 0xcc46288990ac6 0x1e7401281071162)) (q (w 0x9408388b10002 0x2fc425f84cc8003 0x254426f8cb912d6 0x1e098850b116a) (w 0x24c18083f30155 0x12cc10180ad08aa 0xc0417b8a9e804b 0x1be377866b0126)))))) (q (q (q (q (q (w 0x25240de81890a85 0x1154012849300f2 0x1bbc097806f1366 0x3fc25982030762) (w 0x19ac4d94025937e 0xf4417b80ab153e 0x3fc012822d1812 0x226410183b10bca)) (q (w 0x22f42a280070aae 0x1bbc00081071162 0x1be00f88a0804b 0x15144628007004a) (w 0x9600081071162 0x22f42ab80611131 0x151408388b1000e 0x2314003806f0002))) (q (q (w 0x9408388b10a8a 0x26400540258002 0x32e44b58bf101ee 0x142c45a895109be) (w 0x22c400081310a8a 0x1de4628061820e 0xd3436a89bb01b5 0x80c1d883d5058a)) (q (w 0x1dc2ab88990002 0x151408388b1118a 0x7c0004079917a 0x1e445081071162) (w 0x3c43a407980ee 0x28e421389dd10b2 0x282c49f805f0862 0x154c25a869d107a)))) (q (q (q (w 0x1e4460863f1186 0x22f4461802500ee 0x22641018a02801f 0x3c4c180610aae) (w 0x41c4588001118a 0x524000400f917a 0x226465c8496804b 0x3c2aa855d116a)) (q (w 0x4098850b117a 0x1332007c1071162 0x17e29384bf086a 0x22644df80190299) (w 0x9402f88b50ac6 0xcc46282110a4e 0x41c4588001001e 0x214a000c00f00a2))) (q (q (w 0x3e33b86970692 0x26c443b882f140d 0x231446181dd0002 0x860c98020804b) (w 0x87c66d8043060d 0x844508cc30b3e 0x23ec519823d19aa 0x2e5c413882d131a)) (q (w 0x18dc25a8a070cee 0x22640ee88c30002 0x14c428d405f911e 0x167c45082c50db6) (w 0x433b84870b22 0x1bec07081dd1186 0x22d4375888f117a 0x226445e805f00c3))))) (q (q (q (q (w 0x223c44c88bd004a 0x87c19a8cda80bf 0x1de33b8cc30b3e 0x148448384990381) (w 0x22841ea82c50b7a 0x28cc11e8cd500ee 0x20b4417898d11f6 0x12d45038b97104e)) (q (w 0x19dc37d889903ba 0x137c31b857105ca 0x223c03088c30002 0x9402f8899117a) (w 0x9645e888f1132 0x17ec10f8cd50bf1 0x12d431b867707d6 0x20bc51988fb0b3e))) (q (q (w 0x22844b18827105a 0x22f400085870042 0xbdc13540219186 0x17e37d85d50602) (w 0x2c5441386b31781 0x230c000859f12c6 0x22840e880e70dd6 0x223c01088b500be)) (q (w 0x2caa010c025117a 0x230c00086ff0b3e 0x231402f88a103a2 0x22f444780250042) (w 0x198c60b82e48043 0x260c187813d0672 0xfe2012c6f107be 0xf54030c34d0be2)))) (q (q (q (w 0x19a408b82e480ef 0xc3c0308b29012e 0x137c1ef89830df6 0x1a94263878080f3) (w 0x113c3458c25043a 0xf4c1f680970cd2 0x1e429880611652 0xf7c4c18077042a)) (q (w 0x60203bcb67061e 0x12b425b87a30ebe 0x27842ca859d0f12 0x26c437f864910f2) (w 0x403cc3950dca 0x2c141800d050a 0xd3419483270496 0x21e2e983d5058a))) (q (q (w 0x77404388091141 0x38445e8077118a 0x1de010888f1132 0x2c046c24f06a5) (w 0x1dcc15483770456 0x19a40c78191030e 0x2d9c1fc8b29012e 0xf7c1d889830df6)) (q (w 0x24e03b8021061e 0x25e2c2857308a9 0x2961c283930f4d 0x2c048822b0551) (w 0xd4412583290fda 0x2eb437d840d069a 0x2b74475837d0c9a 0x744187859f0dfe)))))))) (q (q (q (q (q (q (q (w 0x223425b805f1142 0x167c5d6853c8123 0xdf4048805f1142 0x22840e886e515ba) (w 0x24c462800100be 0x22f4447802100ee 0x8614e888f09f2 0x71441081a51565)) (q (w 0x1e2447d898b1142 0x1bfc38a887910da 0x38446186e50002 0xcc4628395111e) (w 0x269a03bc8990042 0x24ec3138679085a 0x21b44398677131a 0x2aac02086370d6e))) (q (q (w 0xe5446186e50002 0x231444c80e10083 0x1dc45a80210066 0x1243164077911e) (w 0x23142fb862c8093 0x21b447d88c30066 0x402488c10eba 0x15ec4618033118a)) (q (w 0x16a024c0770042 0xad202dc40b079a 0x1dd449784f50d6e 0x1df433f86e50eee) (w 0x4ec21e86268123 0x13cc0d481a10d6e 0x24ec3948ab309ea 0x21b4439898d11f6)))) (q (q (q (w 0x13dc05d40938cee 0x29404282df0d2e 0x4ec02d811f0ec6 0x223431c81cd0972) (w 0x8b4154405b81ce 0xc3429e8b290116 0xdf4326865500b6 0x24c3ad87150e22)) (q (w 0x228431b86770122 0x1bfc31e88c100be 0xcc46286e50002 0x1dc0bb88c30042) (w 0x22c402488b501ce 0xb246104049911e 0x16e24c86310db6 0xbba024c29d0091))) (q (q (w 0x2a6203bc6fb0b6e 0x1e7426f8523006e 0xde01088b10092 0x288c05086850579) (w 0x1d043d182470796 0xce43c882710e8a 0x541478227080a 0x1ad427988c10432)) (q (w 0x54c01b88b510b6 0x5fc0c0815502ae 0x24ec0ff88a1038a 0x21b4439878911f6) (w 0x1b94000871510f2 0xe5444780e1061e 0x1bfc024879d1132 0x844588033118a))))) (q (q (q (q (w 0x30c168895a8043 0x2ca415182a5008a 0x84c41283ff07aa 0x8201bc7370992) (w 0x13bc27a4021853a 0x82024c92f11f6 0x1b72010c88f06b6 0x142c0988cb909be)) (q (w 0x22c445a800705ca 0x17bc2fa40078042 0x1bec00f88a103ee 0x22c400380858042) (w 0x32e404c85d6800f 0x4c4049c8b50123 0x24a04cc50b0042 0x6fa049c1310a16))) (q (q (w 0x24b42e3405b80b6 0xd34123805b0b22 0x22840fb80a187aa 0x12d40108001003e) (w 0x230c45e80990c86 0x162a003c8b1000e 0xf5c5fd809981ee 0x22840a7806a814b)) (q (w 0x142c65c84bf014a 0x12d444c80210262 0x29646188bd118a 0x22d446280ed0081) (w 0x1c44c88b1014a 0x4c465c8b648083 0x29601081f70a16 0x2282035c1cb00d5)))) (q (q (q (w 0x12d4462806b014a 0x162035c899117a 0x165426984d911b2 0x8d455588f30b22) (w 0x20bc03588b501da 0x26c44398877139a 0x22641ca84b50002 0x10432188bd118a)) (q (w 0x1e45888c3000e 0xf9437580ed0091 0x2e5c45a8829104e 0x42858cb90ba2) (w 0x19dc0f180210262 0xd2441385d08083 0x12d40f180010082 0x230c00388990c6e))) (q (q (w 0xf0424a4007917a 0x1c5443688fb1042 0x1b9429380010dfe 0x230c0108033118a) (w 0x22c401988c5072a 0x1262bc84c28083 0x1041788637001d 0x149c126888d0972)) (q (w 0x226400388c30042 0xbea003c00700a2 0x514137877b005a 0x1cc16380830802) (w 0x242007c30f041a 0x13a2016c1310a16 0x223411580890d36 0xffc0f0800b077e)))))) (q (q (q (q (q (w 0x23142e9808707ee 0x3b4003830f010a 0xca41ea81f71132 0x7c45082c5064e) (w 0xa8c19f40418042 0xa041df888d04a6 0x23142c883f71212 0x1042c0805b15f6)) (q (w 0xf54162834d064e 0x22d400f88a103ee 0x840038899005a 0x1ba020c8b1117a) (w 0x22d4010852700ee 0x1041088737067a 0x10600380211162 0x12627580490041))) (q (q (w 0xb944b583590361 0x13ac44c804112a2 0x840988cb909be 0x7d416b40598a16) (w 0x16ec1e0888d1842 0xb4c45087f7096e 0x10444c81e3081e 0x16445d7804d009e)) (q (w 0x32e46008059118a 0x1bec26f850b0262 0x22f401085d714f2 0x12b44248a46809b) (w 0x13ec4db883b1052 0x18cc110880b125e 0x1bac05c8be50812 0x1c40bc841c809f)))) (q (q (q (w 0xc14116851d0c36 0xce422183db1a2a 0x13c46040598cc6 0x22d4346870f00b2) (w 0xa3c00a8078809f 0x13c46289990d6a 0xe2c20788a106b2 0x13445a80ed03c6)) (q (w 0x1c02086fb117a 0x5600080211132 0x17f4319898f0231 0x2c7c38e88c10c9a) (w 0x108c12383510776 0x7e436986c50db6 0x2c046008c570996 0x22d40c1850f0b6a))) (q (q (w 0xf7c00387310092 0x5429386fb0082 0x164409640498042 0x29e44c584cf1802) (w 0x8429386fb09be 0xf1c0aa854a809b 0x7e445680ae80d7 0x20403588a10b6e)) (q (w 0x5fc0c0815100fe 0x21e4436878911f6 0x149c1c58001136a 0x1b9444681df0042) (w 0x13444c88b501da 0x22340ef8049118a 0x1041c58007049a 0x8400a85271132))))) (q (q (q (q (w 0x2522003c04106b2 0x139c0af85210932 0x15a4531858a802b 0xfea020c6cf0d9a) (w 0x1bc45a404987a2 0x1c010802d00be 0x4050402d9162 0x22c410184b50c6e)) (q (w 0x22f40168021000e 0x7c049402d9186 0x84458802d1142 0x1362c58144805b) (w 0x26cc21980150bb9 0x1bec16d83ef0aea 0x7b42f083db07b2 0x26d202fc021000e))) (q (q (w 0x17c462838d16d6 0x149445a86eb0c16 0x230c00380210002 0x1c01081ed08fa) (w 0xd6401683df0e7e 0x4016809b1142 0xb645e88c3096a 0x17e06b8251137d)) (q (w 0x5340a480f30b15 0x230419c802a80d7 0x2ba41be86591812 0x1c542d987110d22) (w 0x23ec43b894310f6 0x1b941878805127e 0x248c479402b8dfe 0x27cc467407799a2)))) (q (q (q (w 0x544468591096e 0x15a4020858b00e6 0x22d4372802b00be 0x231437f80770a4a) (w 0x40108007091a 0x1e625b884e8057 0x1cc00a888d0b22 0x17c2b480410b16)) (q (w 0xdf438a88731276 0x80c01583c107ee 0x149445a86e5061e 0x123446286ff00ee) (w 0x1bc0008021000e 0xae0108525116a 0x84003820300d5 0x1e2015c8b10056))) (q (q (w 0x16a41fb888d06fa 0xca42c889b315f6 0xb141a6805b064e 0x23c46286ff07aa) (w 0xac00388b10406 0x1bc0108525116a 0x844588525116a 0x22c40038021092e)) (q (w 0x51431985c08057 0x15d406b88c10b7a 0x1bec2f1804f00b2 0x7bc2e8882b139a) (w 0xac00080a90966 0x8400381ed0a4a 0x51400a858a8083 0x24ec467805f0b22))))))) (q (q (q (q (q (q (w 0x21cc37d860b11f6 0x1bfc4da807710da 0x7b402088c5071a 0x1bac01580070002) (w 0x560108525116a 0x20a4341889312ad 0xe241bf86190d66 0x245448085cb11a6)) (q (w 0x75c2cf803b078e 0xd6400a403b8dd6 0x149445a803b1142 0x5601580210002) (w 0x40c46284890749 0x106003802114e2 0xec45081ed08f9 0x840008041116a))) (q (q (w 0x60158015000e 0x564d281db0015 0x82445e80010059 0x122000c0070042) (w 0x1e50781f10602 0x2412010cac909e5 0x193c3ae86770c12 0x33cc13e83528057)) (q (w 0xee09388ba805b 0x14fc48c40418002 0x42024c0011176 0x5ea008c227003a) (w 0x206400b8513026e 0x574423844708ae 0xc6c18e860f093e 0x4419d86b90d76)))) (q (q (q (w 0xe543c987e70efe 0x159c3fc87ad01c2 0x1ee43f4875b0ac2 0x14d42d3886d0f0a) (w 0x18dc21481f316da 0x1bfc37280011176 0x180445e8033118a 0x58c0fd401189d6)) (q (w 0x5c42f9889915b2 0xf5445a852d061a 0x2014450801107ea 0x2db42c885ab0fd2) (w 0x22ec31b842903e6 0x231444780010a8a 0x230c02088bd0066 0x1c0c53b828c8023))) (q (q (w 0x20d442988830ff6 0x14d42d38aff10da 0x7cc65f85fd16da 0x5e32786ff0dca) (w 0x223431c81d90275 0x230425e8016803b 0xcc46280490022 0x22ec4618041117a)) (q (w 0x22f2008c0011162 0x445d80331242 0x4614e8010802f 0xe741fb83011431) (w 0x116446e404987aa 0x169c1d7404f88be 0x1f9202cc6ff085e 0x16e26a85ab0e4e))))) (q (q (q (q (w 0x42027c461009d 0x22c2008c88f06b6 0xd6c46188c5002e 0x2544364017911e) (w 0x19dc37f86e50e2a 0x445d84290c6e 0x195c257818a80bf 0x1be37f895704f6)) (q (w 0x22842c8829d0091 0x445d81f30b56 0xe4c44c806f0556 0x246402f8395070a) (w 0x24842d085a70b56 0x445d81f30c6e 0x230c00b80111162 0x22f2008c88f06b6))) (q (q (w 0x260c030401783fe 0x7c44b2405f861e 0xe542ae811a80c3 0x231437280611132) (w 0xc3c1a6824b00be 0x22c444783d50022 0x5c14e80011176 0xfda00bc8b10022)) (q (w 0x1104233406f8626 0x297c2c988c10f6e 0x10a401288e308e2 0x117425289d6804b) (w 0x6042e4815702a6 0x23141ca855d02fe 0x4ec02b805d004a 0x494458801101c2)))) (q (q (q (w 0x22842cd888f03a2 0x9600088bb002e 0xec42c380df1115 0x230202bc9511306) (w 0x1c4c326865b0756 0x19d450f84a30726 0x24e452f86ff043e 0x15c46286e5135e)) (q (w 0x4418780251132 0x223c0e881251162 0x10a400b88a10b36 0xa7445a80011176) (w 0x2bfc413888503ca 0x1df43c4892f11ce 0x204c40b88e11032 0x166c44783311036))) (q (q (w 0x445d80171142 0x743b38774804b 0x1e7401b889901c2 0x22ec00b88a1024a) (w 0x9445e888f0002 0xa7400888b1061e 0x512008c88f06b6 0x12dc5c1401780e6)) (q (w 0x2d9c45281c3111a 0x445d85990022 0x7645888c50082 0x15744d888e91795) (w 0x1c17b839c804b 0x23841564007941e 0x22ec2cc89b110da 0x40c0a240578002)))))) (q (q (q (q (q (w 0x7dc02b889900bb 0xeb422240778022 0x138c2318507032a 0x151441b407982be) (w 0x35425b86c700f2 0x1cc271815f111a 0x1b9408180770b16 0x445d859903ee)) (q (w 0x4402b88990dfe 0x1dc295806a80ef 0x40fb80571132 0x17203bc5c50022) (w 0x7545c1405d8406 0x22d203cc59b096e 0x2234039805d003e 0x228402b889900f2))) (q (q (w 0x4400088bb00ee 0x32aa03bc01d1162 0x17445a407f8002 0x4402b873b1132) (w 0x17600088bb0dca 0x10a431d8aeb17b1 0x54123888d096e 0x561ea8a65069a)) (q (w 0x1cec44c88b50206 0x14c372801100ae 0x445d807f00ba 0x100c306850680ff) (w 0xab447286bf1026 0x138c19488bb005a 0x40c033806d0016 0x1e444c88b5111a)))) (q (q (q (w 0x4402b873b0dfe 0x22ec2cd80530dca 0x17403f88a10002 0x76458801d00ee) (w 0x24a202bc8030289 0x314402f88270782 0x1234450800f111a 0x166402089830b02)) (q (w 0x22ec00888b1118a 0x1c44c400f8002 0x171439c8599004a 0x445d88c30e1e) (w 0x960398056800f 0x99c48488b5111a 0xc3c03088990b32 0xd34127824b000e))) (q (q (w 0x4445881f707aa 0x1e00780011176 0x69c4ab807d016d 0x24a413c8485130e) (w 0x1dac47388e111f6 0x209c2ac87f90c66 0x5844e988331052 0x75462887011022)) (q (w 0x14c039888d096e 0x22641018103028a 0x166c37286ff1012 0x10a4008801f116a) (w 0x10434680011176 0x22c400780071142 0x18ec4e94007803a 0x18c25b800f8852))))) (q (q (q (q (w 0x22940e1888d00af 0x166445888c516ce 0x514029801480bb 0xbd200ac2030206) (w 0x1e6c38982650516 0x1d457580b310da 0x14c1a689ff048e 0xfc32e405f8c76)) (q (w 0x2ca4467825f050a 0x3410d805f0782 0x1fe43d187470f5e 0x18ec66086810d06) (w 0x4ac37f86e50b32 0x51400a88a10252 0x22d444c82030206 0x15242ac85550aba))) (q (q (w 0x22c402e85990d1a 0x4400e80070082 0x2baa006c0011176 0xf041a682470c76) (w 0x1c5443688fb119e 0x17437286ff001a 0x445d80110b32 0x2ed2003c0070082)) (q (w 0xf04594802f0cd2 0x2d9c1fc80df0386 0x231400989511306 0x36458830f0b32) (w 0x314408180171119 0x221400f882f116a 0xf041ea88cf1142 0xe5444c82030896)))) (q (q (q (w 0x4401d830f001a 0x1664003837d1162 0x17b2006c0011176 0x138200ec3130116) (w 0xbe2cc84711426 0x23ec05b81a7119d 0x20cc413802f0ed6 0x18c25b81d518a2)) (q (w 0x54450801d111a 0x65c0cd815100f6 0x15242ac88b50206 0x1bfc2cc85450aaa) (w 0x17641eb402f8406 0x541a683f70a56 0x80c2e288bb07aa 0x12dc0ea800e802b))) (q (q (w 0x74446803b80c6 0x7c45a81030336 0x80c2cc80151142 0x10402e83951132) (w 0x22c4003837d001a 0x5600088bb0022 0xfdc189817d15f5 0xfe10183d5069a)) (q (w 0x197201dc5990075 0xaa412186010a2e 0x20bc22d87110c9a 0x220444288e7138e) (w 0x2ca403688cf10fe 0x741fb87c10782 0x11ec01d888d0626 0x228400f88b5012e))))))))) (q (q (q (q (q (q (q (q (w 0x80c0178015007e 0xe541c283931132 0x1a3402e86e50dfe 0x442cc800d0082) (w 0x22ec003837d1162 0x28c40140078002 0x7d403980c5028a 0x173c16a888d0946)) (q (w 0x1f6c41383e913b2 0x3222006c5991252 0x1b3c1418a7501ee 0x110c2c1850d0c2e) (w 0x18bc26988c10cc6 0x263457588c70eca 0x93c123802711c2 0x9200ac34d0496))) (q (q (w 0x209c4ec888d03ea 0xf041a6824f002a 0x22d44628951001a 0x103c13386491142) (w 0x166400381e30716 0x4402080011176 0x7b4532804c801b 0x80400b40158206)) (q (w 0x25cc41389d9111a 0x22d408180151142 0x16640038429039e 0x226400880011176) (w 0x1e0038359001a 0x24ca006c1eb00ad 0x560f1855d0836 0x5e2d181571a31)))) (q (q (q (w 0x7e469c80990299 0xf1c4c0401d8a52 0x230c3ed80011176 0x7445084791162) (w 0xc540088007117a 0x228444c838b1186 0x22d423c88b1003a 0x9600388bd0022)) (q (w 0x2232013c0d31189 0x14a40a6820f004a 0x1c45e8011116a 0xcbc0d98026804b) (w 0x942c580f709c6 0x22ec44c838b0392 0x22c429488c30002 0x22d400e88a108f2))) (q (q (w 0x960088007117a 0x14a4012820500d5 0x4400388bd116a 0x16440248898804b) (w 0x92c37f81f304e6 0x7c45083d5069a 0x4400388bd0422 0x22ec01280131186)) (q (w 0xe340d140278002 0x9400980271162 0x2892017c0011176 0xc0c44686771302) (w 0x8b40a1826f0c5e 0x287450a86888077 0xf0468a803b1182 0x349c4df824f069a))))) (q (q (q (q (w 0x22ec009838d028a 0x1c45e82050002 0x11fa01dc011033a 0x22ec01d805300e6) (w 0xe201dc0110002 0x22ec01d88a10b56 0x22c401788990002 0x964618025004e)) (q (w 0x22d41c1801f073d 0x4410884790e6e 0x7e0128007117a 0xeec19c80bf083d) (w 0x264c1a682751856 0x133c0a58803049e 0x14a40a68205003a 0x24a43ed83e905aa))) (q (q (w 0x445d83c70b56 0x70c00e88a1004a 0x53410288990716 0x4400388bd0a52) (w 0x9d2013c01f1162 0x34c16a826f048a 0x9400088bb158a 0x93c1a688a11162)) (q (w 0x74267814b1006 0x81444c838b0386 0x1c45e8529029a 0x231400f88b10022) (w 0xdb44ab4027804e 0xb741738259013e 0x221c43f85510aca 0x27447f86ff01a6)))) (q (q (q (w 0xe3437281d3078e 0x23140a882051132 0x22340d980d50292 0x1cc07b84e30652) (w 0x7445080270b16 0x22f400088bb0a52 0x7c4588011000e 0x8b45e788c0803b)) (q (w 0x3454182826f0432 0x5144df824f069a 0x22842158d271132 0x1c37f80e304e6) (w 0x4c26a801f1162 0x94214801d116a 0x9600088bb0022 0x102431982990ec9))) (q (q (w 0x91c68a82cb1182 0x1b5c4c9826d06a2 0x26fc06a86cd0d8a 0x2284215889902be) (w 0x1c37f80e304e6 0x4c26a801f1162 0x64029801d116a 0x942c584290652)) (q (w 0x14400088bb0022 0x5a2000c007117a 0xcc45840078af2 0x12b454e4011918a) (w 0x16740b0401d8ab2 0x2d8c368850c803f 0x9e2638454804b 0x152a017c0511179)))))) (q (q (q (q (q (w 0x27543db40398782 0x78c471891f15be 0x1bec1948cf28077 0x1062cf8926807f) (w 0x5941a8824b07b9 0x1bec19484e7126a 0x42437d80b08093 0x40dd404d8002)) (q (w 0xfa4130844680bb 0xf1c4b987db0fd2 0x115202fc63b0852 0x2a4c00581b702da) (w 0x20344d280a703ea 0x10543fe805f1142 0x297402e85070806 0x296c4ed837d0012))) (q (q (w 0x177c11d8577046e 0xe8c18581090dee 0x187202fc00106ae 0x17c17287170d0e) (w 0xe8c006888d0616 0x174331835713b6 0x22ec09380010b32 0x134458805d005e)) (q (w 0x1760008003118a 0x147c0ac80fd0015 0x17e00083210b1e 0x10fa030c32d07f1) (w 0x11c00540638002 0x276c1d180fd05f2 0x11dc28f833902b2 0x14e449088c30642)))) (q (q (q (w 0xce401240478002 0x9600085390e62 0x11dc0fe8ac113b5 0x22342c885ab1142) (w 0x9446187bd03e6 0x22c2012c0010af2 0x1bec02f835f038e 0x402e888f00bf)) (q (w 0x21a4090806080cf 0x11c1af88b11306 0x17444789211186 0x403388bb118a) (w 0xcc01288b0808f 0x22ec02388bd00a2 0x231402e888f00ce 0x136c2a88016804b))) (q (q (w 0x41928174802f 0x50c14b89fe8067 0x9ba023c24f04e2 0xcb442589ff05ee) (w 0x412784770a72 0x1a9c309872080bb 0x3c3a884a3031a 0x51417f80531192)) (q (w 0x223444c8201146a 0x3400a88c30cea 0x1cf42cc89211982 0x22ec2148051117a) (w 0x8ec31d804d0012 0xd5c28f8a0d1162 0x223c08480030aee 0xc84012870f0dee))))) (q (q (q (q (w 0x402f800d8002 0xfd46088a7e801f 0xf0414b8069111a 0x18bc19c88c3081a) (w 0xcc1be800b008e 0xd7c004853908ee 0x3419081590dee 0x400788bb0852)) (q (w 0x174019800a802b 0xc840ac86f70a72 0xce00080151162 0x49450488fb0fad) (w 0x293428a86af104e 0x294c00f897b003a 0x77421486ff0b32 0x18ec02888bd0aba))) (q (q (w 0x284444c803300ca 0x3c45d80151162 0x360008025001a 0xd0a007c7b505e5) (w 0x1af200ac0010742 0xe3c31283c5063e 0x23d461f80d90036 0x16641188811039e)) (q (w 0x13540f486e30dfe 0x41d9401b8002 0x7e0008346803b 0x232a012c00106a9) (w 0x446b40338002 0x17e000834080bb 0x3d2030c001021d 0x407e40658002)))) (q (q (q (w 0x1ae000810480cf 0xe62036c0010221 0x41b240758002 0x1e6000836080ef) (w 0x1be203dc00112b1 0x437b407d8002 0x206000832080ff 0x8da041c0010645)) (q (w 0x443440858002 0x226000890a810f 0x2702045c0011299 0x44f2408f8002) (w 0x24e00089f88123 0x283204ac0011095 0x450b40978002 0x26e00089da8133))) (q (q (w 0x246a04fc0011435 0x446f40a18002 0x29600088628147 0x28a2053c001116d) (w 0x408e40a98002 0x2b6000831e8157 0x23f2057c0011469 0x443e40b18002)) (q (w 0x2de0008a3e8167 0x188205cc0011489 0x43b740bb8002 0x2fe0008970817b) (w 0x177a061c00114ad 0x452d40c58002 0x3260008a5c818f 0x29ba066c0010199))))))) (q (q (q (q (q (q (w 0x43e840d18002 0x366000894481ab 0x3ba06dc00113ed 0x430a40df8002) (w 0x39e00086c281c3 0x1c6a076c0010e41 0x44b040ef8002 0x3ce000873481e3)) (q (w 0x211207ac0010659 0x411240f78002 0x3f600089a881f7 0x15da07fc0011345) (w 0x411d41038002 0x41e00086f2820b 0x2842087c001094d 0x407c41118002))) (q (q (w 0x44e00087ba81f3 0x422080c0010201 0x41d441098002 0x46600084dc822f) (w 0x42a08dc00109d9 0x40da410b8002 0x33e00080ce823b 0x50208fc001033d)) (q (w 0x429c41218002 0xe00080028247 0x22093c001045d 0x418c40098002) (w 0x4ae00082288253 0x11da096c0010a75 0x428f412f8002 0x4ee0008356826f)))) (q (q (q (w 0x163209ec0010a11 0x415041418002 0x51e000858e8287 0xcaa0a4c00105b1) (w 0x55c29b40018002 0x1c142d2854f09ae 0x53e0b488c48297 0xce404d824b069d)) (q (w 0x48c04088c3118a 0x340a786fb025e 0x314096800a82a3 0x22d2096c12300fe) (w 0xdbc1a84159801a 0x13cc20181210506 0xdf44da88731276 0x158c371813701ae))) (q (q (w 0xd3c12580931132 0x1bec04081230672 0x5640a888c3025e 0x2dc07c800a8243) (w 0x226205bc1370102 0x11c05b80f98bce 0x22ec46184d50672 0x4dc06b812f0246)) (q (w 0x11e0ac812102a2 0xc3c04a824b04e1 0x4bc09183391162 0x26a023c8c3008e) (w 0x4bc4628121813e 0x24f441041518df6 0x2044da886d11f6 0x1b8c44c85630df6))))) (q (q (q (q (w 0x51c05b815902a2 0x2de023812f06fa 0x54605b800d029d 0x93c206829704dd) (w 0x4bc091812d0032 0x4641ed840c8247 0x16c44c88a10126 0x11c0978137047e)) (q (w 0x2dc45d815102b2 0x472023c123111e 0x3445780950496 0x22f202dc047025e) (w 0x9dc44c40958266 0xc08b88bb111e 0x11c097837d1162 0x2452023c05b016e))) (q (q (w 0x3454450859f08da 0x35c2ab808f010a 0x3dc44c83c10136 0x1fc0648033013e) (w 0x22f40ac86fb0012 0x11c462843907be 0x269a02dc04700a2 0x23ec49d88bd19a2)) (q (w 0x26d4436887300a2 0x40444c83910ac6 0x2c07b803501ae 0x11c03f80c50282) (w 0x56437186fb07be 0x11c21c805b0dfe 0x304260802680b7 0x2164cb8954804f)))) (q (q (q (w 0x2de06b837d00b9 0x282202dc05b1175 0x16641188555016e 0x4c37f808100fe) (w 0x35c08080f880ff 0x3066a080f8816f 0x1fe00986e300fd 0x56403f802f008d)) (q (w 0x22c2017c00900b6 0xbc02dc88f0006 0x22c403188ba818b 0x21c445e4063805e) (w 0x3445a88a1029e 0x144031850b018a 0xbc45840f9808e 0x223408b806e805f))) (q (q (w 0x70c0ee81e71132 0x3140ff88bd00fe 0xbc07a806301f2 0x252017c00d116a) (w 0x11c01788c300a2 0x22d4062850b029e 0x47a006c063001a 0x2c4005402f8982)) (q (w 0x902023c07d01e2 0x1b400540638162 0x49c00f406f80ce 0x3da00fc07d00da) (w 0x51c00f800b00ce 0x134447835f00cf 0x20437d88b500fa 0x93c04d8046809b)))))) (q (q (q (q (q (w 0x50c68a834d0496 0x13445d407f8102 0x1f40408066809b 0x13445840678df6) (w 0x2563ca80fa809b 0x3404180630029 0x18e1be80a4802b 0x27bc3a586030129)) (q (w 0x37402a88db0e92 0x14cc430882901d6 0x155c37384b706f6 0xd8a02ac40903c6) (w 0x1ac3fa800b0946 0x7d40a280d700ca 0xa0a039c31100e6 0x2cc02f83730256))) (q (q (w 0x19609e800b00ca 0x2b1409f84e502e5 0x1464290804b04fe 0x3fc047800b0482) (w 0x50407b809b00d6 0x1bec019809f01fa 0x3452025c00d00f6 0x28c1a8800b004a)) (q (w 0x960a386fb0102 0x41439783450015 0xcc080820103b6 0x2a035c6fb013e) (w 0x230a041c0db0122 0x154358888d00e6 0x18cc44c88c507ba 0x24c04d836f0812)))) (q (q (q (w 0x1b9c458814700ca 0x223c04f80331182 0xb8a02ac00d0df6 0x231410c888d0aaa) (w 0x20406780d900d6 0x1bec447809f1182 0x212035c00d00aa 0x12c07b859101ae)) (q (w 0xcc1e088c50112 0x9742c4404b8df6 0x1adc43983e91072 0x44c45589b50fba) (w 0x190402586ff0722 0x1ac44c85570812 0x223c01983c100aa 0x1b9c45880090df6))) (q (q (w 0x23d2025c00d1182 0x23141e3859f0aaa 0x2401280831142 0x20449e4055828e) (w 0x2d4007406b8df6 0x11741f4856f15be 0x26644f087dd10fe 0x1ac437f839105d6)) (q (w 0x34541428143118a 0x2b842cf88a106a2 0x22646a0855700d6 0x12c098835f00aa) (w 0x230445e80090dce 0x13404086fb1162 0x17a007c8bb001a 0x524023404b824e))))) (q (q (q (q (w 0x11e04086fb028e 0x12e005806d0095 0x20437d814319e5 0x49c01f800a809b) (w 0x12a01fc1470256 0x18143a9404b81e2 0x1562e588ed1052 0x263447d83870905)) (q (w 0x196c02a88990296 0x464414882715ba 0x2b9c2aa8c3b01ae 0x52445a805f0fe2) (w 0x11c01f81d10b3e 0x223c05086fb028e 0x230437086ff0006 0x15600688bd118a))) (q (q (w 0x1d402086850941 0x4d40d5406d81aa 0x7441e48369010a 0x4e413240738b3e) (w 0xacc15c86050c0e 0xf2c020891d010a 0x23ec03980d500da 0x209c3d08259125e)) (q (w 0x2b7432d88331052 0x22d42aa8c3b15ce 0x1b841ef81770222 0x223c0e8859f0fe2) (w 0x3437f88c10006 0x1bec01c80328083 0x209c1cb838711f6 0x22642ae818515ba)))) (q (q (q (w 0x7442cf87f10082 0x1bfc37080550142 0x22ec45e88c1118a 0x340078003111e) (w 0xe402688ba8073 0x63c0874041801e 0x230a026c0a916ce 0x2304026805581d2)) (q (w 0x91c37d80330782 0x392026c00d01fa 0x1bec04080f109fa 0x1b4161802c80db) (w 0x2a437d8003021e 0x1ec04380810162 0xf04123804d00aa 0x1bec2cf803301fa))) (q (q (w 0x22ec01c80410142 0x3400788c1117a 0xb61c888aa801f 0x28c201cc81d1369) (w 0x158c01c404180c6 0xec3e340398722 0xf1c4948077104e 0x32444c807f1142)) (q (w 0x4c458888f116a 0xee0078599118a 0x92c1a683c10f1d 0x2e41cd404d8b32) (w 0x2bc0668371069a 0x4ec04b804d0506 0x20403e81090002 0x196c05687cc8003)))))))) (q (q (q (q (w 0x2ddc06588290d06 0xa4c61f8c3b11ea 0x22d426a85550462 0x1bfc2cc85fd0002) (w 0x2446086e1111e 0x3c01d800d1162 0xee1258bba8003 0x134408683110089)) (q (w 0x39c21486330016 0x4c44c9852f0156 0x5a400f80e11182 0x340a180810a16) (w 0x93c04d804a808b 0x1514022404d8496 0x4943f783b90946 0xd3445082170782))) (q (q (w 0x7a4098859900fe 0x5a402680e11162 0x230c462800f0a16 0xd7424840458002) (w 0x140c28086cd168e 0xdf440885450a5e 0x184057805d05f2 0x3c285807d003e)) (q (w 0x6a026c00d0102 0x226402688b50aaa 0x22c437081e9066e 0x1bfc39e88c11186) (w 0x409880450e1e 0x6006800f0b32 0x1b3401382cd06a1 0xbfc04080ed01e6)))) (q (q (q (w 0x6c01782e48037 0x26c02b8c1b111a 0xa4011800d0276 0x40c04b82410062) (w 0x223c04580810012 0x166446288c31162 0x3c00980a70002 0x22d4000825b001a)) (q (w 0x3ba00dc00f0026 0x20440028031020a 0x40c04b82ed0482 0x1b8404580810012) (w 0x13ac00788c1111e 0x4458800d00fa 0x16000825b0036 0x228444c81ed18a9))) (q (w 0x155405b8915066e 0x142c45a888f09aa 0x22cc37f800f0b32 0x14458835f001a) (w 0xc0010036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123158188130401),(1,1581209),(3,139103322218710),(4,532513),(6,229),(7,1835094),(8,15100510272),(9,8322211925),(10,9002857887516088049705),(11,15385147557460805148701),(12,84121834545192),(14,12684992669),(15,117109934825512),(16,31435465893739874455027720),(18,118208171581480),(21,4612208498113550000220),(22,309521885785499995704404746269),(25,2015422),(27,1085491218207867025),(28,37783211962492558296457241),(29,11745353768),(30,1697280620208058392580),(31,118210453348392),(32,126035128849273411609468996),(33,2619698892536864374823),(35,118211795755048),(36,64986847065665685328912424),(37,117110605922344),(39,287236245327364463160044789837),(40,1843241),(44,563012082606989391),(45,524312),(46,134153036513428),(47,12617810068),(48,14295474325),(50,64986810307294872915197992),(51,118211795746856),(52,792723704102576168),(53,1761343),(55,14295408774),(56,84121834528808),(59,20938293272),(60,20938489896),(61,2072821),(62,2007253),(63,139102516404264),(64,179),(67,16980123837),(70,135251876700200),(71,16376103076),(73,12685000861),(75,134152365383828),(76,76171329511625752029921428),(78,1720443782971269151),(79,2015407),(87,117109935161501),(88,134153036513413),(91,5645374791624782659649),(92,14295449747),(93,16577429652),(94,118757994471571),(95,140754468642973),(96,5756068766865922080833),(97,16577429668),(99,16980598956),(104,132506252222624),(105,37782141889192951520952351),(111,1153060609002799278),(112,16980287645),(113,4612077876679644028959),(116,508962289538809894),(130,14161223828),(131,139104395731121),(132,14295441557),(133,10537312389),(135,139104395952321),(136,14295769245),(138,563012082606768176),(139,12953559197),(140,10537312390),(141,1878069771674361941),(144,16980558013),(147,11074052136),(148,123709823819929),(149,11611185192),(161,16979959848),(163,14429511720),(164,135252883775528),(181,623979815212817127169307402387),(255,132506252222623),(284,224306748031007),(295,11208286248),(300,3547423),(305,33551012250551835888664620),(311,792724804889280552),(324,14020088513049668231213),(339,3579091736499086163988),(343,86441664311034065799340054),(344,4612077876679308206105),(349,4095465449378181120030),(351,436896998315253785),(372,111225344864161882050142253),(382,8892344059559652221088),(386,132503030833192),(391,132504104607784),(408,1540348726613368857),(476,3579082729298287919126),(478,1612345847981924422),(518,12751790120),(528,3449191),(550,224306412503116),(562,15385147562957692182545),(570,689131016531509288),(606,16107995241),(624,36875705765372818387845142),(633,1531274456545656852),(650,29319919527919614054105110),(691,29017651170518961356374044),(694,13245230674814739619845),(713,3579078225696647258134),(742,9445746381770133455005),(756,3547457),(767,9224480056518830080178),(796,9663881225),(808,34156176249234388490338350),(844,468428243155410966),(847,9039760383413524357277),(929,869298093987987615),(931,218254266122244),(934,67964530076134071287726443417920053277),(939,864796144500588702),(963,4612194980716322463769),(964,3547421),(971,3252519),(978,216060075294796),(984,12617996332615759814681),(987,222657145061452),(994,3252537),(996,3350841),(997,124826092304153396034289690),(1016,37783433323428041827393568),(1032,37783211944482009554321440),(1038,14056873898312282120217),(1062,563012082606784560),(1074,563012082607046716),(1101,15385327715191540777061),(1127,210015110283326),(1128,1720437185901502495),(1139,3416445),(1146,4612122919274463871008),(1151,37783211921961261162004511),(1168,7584096343),(1172,227055460081726),(1173,2941271),(1184,1860038328989499414),(1214,4169419075902467743775),(1215,12101532542244747419653),(1221,123709488275615),(1222,3383655),(1251,3449175),(1254,3449161),(1294,1711436585461653564),(1305,3481969),(1354,1153027620096835743),(1369,210014909112414),(1373,73752887684684622807072900),(1374,23576857594774246954082331),(1405,132504104681649),(1407,3481959),(1414,118757994471557),(1427,4501501003276764282912),(1456,563012082606784572),(1459,139104395731104),(1485,2535588431865492539136796390588438),(1502,846779399948766841137961050116),(1566,108209708009454543634235398),(1580,454915245249708054),(1613,188022327025683),(1631,196820165501015),(1641,1783477685281546316),(1652,945843343459516563),(1660,1783494178157273166),(1674,12819202207),(1696,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695201 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x22841e081250771 0x2a540e1854507f2 0x1ccc5b3810f020e 0x223c46188c5010e) (w 0x1600780010006 0x14541b3839704c5 0x2e6c3f888f5164e 0x16640ee855d0b26)) (q (w 0x223a00dc6e10dfe 0xe5c15d40238006 0x2c9c47a812506ce 0x7742ae801b1022) (w 0x230437081111132 0x166400286ff0046 0x34007800107be 0x6e00988b4800b))) (q (q (w 0x22646a081dd054d 0xc2434f8014804f 0x7c43a1830f15f6 0x22841ea8027022e) (w 0x8c46188b5057e 0xc0078599000a 0x22f400789210002 0x20401d80ae8003)) (q (w 0x3e00688c0800b 0x2f40a68b0d08e9 0x17fa00ac52703f2 0x2c400584e7018e) (w 0x20437d81470286 0x1732011c00d00f6 0x1cdc105811705fa 0x1240054027861e)))) (q (q (q (w 0x24a014c1470232 0x49c085805f013e 0x14401386fb0052 0x1d5c03240298002) (w 0x51c37d8033013e 0x1441ef888f005f 0xc01740318002 0xbe018805a8007)) (q (w 0x2314011c1210045 0x207438a40318df6 0x22d437383910ac6 0x1bfc44c88b100ce) (w 0x11600080510062 0x1edc0ab84d70f95 0x12c425488050472 0x35042b1802109e6))) (q (q (w 0x1f2444686390812 0x1e410988b50f8e 0x1141ef80d1008e 0x228444c80310dfe) (w 0x3c014802f0262 0xe2010c00100a2 0xc445a88990dc2 0x223c458898b004a)) (q (w 0x3c010801503fe 0x8645d800100a2 0x3a001c0150005 0x230c01080158c66) (w 0x962b1802c8043 0xe4402e80611131 0x2e2014c07d06fa 0x1bc005809702d6))))) (q (q (q (q (w 0xb600f807d0096 0x103408c80bb0065 0xbc01d8092805f 0x17c0468118805f) (w 0x3454095801d0186 0x16ac4a0401d805e 0x15b461e402f878e 0x9601288988063)) (q (w 0x42429481051575 0x20400f807d111e 0xf200fc00d00a2 0x9640d581af02a6) (w 0xcc462c897f1036 0x49428586330852 0x4941e3802f0fd2 0x226445082ab0b56))) (q (q (w 0x1c05f807f01be 0x24285800f0e62 0x84000801f00a2 0x109455e8566800f) (w 0x1c4c15787b10cb2 0x21b41448259138e 0x1384443888109b6 0xac401788ff01a6)) (q (w 0x16ac09283c7013a 0x1bfc01080010b8a 0x2ef2017c00f0dc2 0x271c210897f077a) (w 0x233c49488810fd2 0x84214800f0c66 0x1e5c01887468067 0x334c01940318c66)))) (q (q (q (w 0xce01085510aca 0xfa40c080b50891 0x21cc2f48789139a 0x326a01cc71510f2) (w 0x1e5c0188c3d1256 0x14c44680390066 0xc1406b826f00d2 0x26431984290256)) (q (w 0x93c20683c11a2a 0x1444c802d006a 0x1b84014802f1142 0x7c00388c50dfe) (w 0x8400784eb00fa 0x2041ef800100a2 0x6c01040058012 0x109467c8040800f))) (q (q (w 0x5404e80e310fe 0x135400784091142 0x33a401240158042 0x51403880190016) (w 0x2dc00a81f9020a 0x1dc45a87c509aa 0x3c44780070dfe 0x1400080510042)) (q (w 0xac400e88a0800f 0x22d400984d50182 0x8400280070262 0x16040800100a2) (w 0x11943d2400780b6 0xcc434c8813002e 0x49444685fd0c66 0x226445080370b56)))))) (q (q (q (q (w 0x9c0ff830f0f86 0x4400388b100f2 0x144010850b001e 0x1646180050002) (w 0x40288003111d 0xf9c5b040039176 0x8a003c005109a 0x446280510df6)) (q (w 0x1c460400b9176 0x45200ac00d00d6 0xf84426401787ca 0x1a00cc00507ce) (w 0x22e400c8005002e 0x1e006800b002a 0x17c08c87871131 0x11c01f8149116a))) (q (q (w 0x1bec00181471162 0x2c0028007001e 0xe45d800100a2 0x10a003c1290001) (w 0x55415b865105d2 0x28cc0d581af02ae 0x221c441842f04b2 0x19dc468897d01d2)) (q (w 0x2446080050c6e 0xf1c2d580e11132 0x1c44781250022 0x22d403f88a10af2) (w 0xc00088c50026 0x1e0008051001a 0xdf443f889b011d 0x1b8437f88651566)))) (q (q (w 0x230400280070c9e 0x1d3450e4009801a 0x214c441844d0ace 0x2bfc02785a111ce) (w 0xac0048841131a 0x19dc02c85fd197e 0x1bfc00180010b8a 0x2304003864f0dc2)) (q (w 0x34002868d097a 0x32fa000c4eb00fa 0x445a811b1082 0x1400388c10006) (w 0x1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h51 h60 h63 h64 h75 h91 h100 h115 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2695201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,Z814,(R Z1658 u92 92),Z2541⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,(R u85 Z1066 85),(R u37 Z1962 37),(R u63 (R u51 Z2823 51) 63)⟩,⟨Z497,Z1219,Z2165,(R u57 Z3111 57)⟩,⟨Z697,Z1504,Z2371,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,(R (R Z1762 u97 97) u100 100),Z2593⟩,⟨⟨Z319,(R (R Z3978 u60 60) u124 124),Z319,Z319⟩,(R u85 Z1109 85),Z2009,Z2907⟩,⟨Z516,(R u121 (R u91 Z1265 91) 121),(R Z2222 u75 75),Z3208⟩,⟨Z734,Z1532,(R u63 Z2394 63),Z3515⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3786,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z932 u81 81),(R u36 Z1837 36),(R u36 Z2663 36)⟩,⟨⟨Z402,(R (R Z4145 u60 60) u124 124),Z402,Z402⟩,(R u85 Z1157 85),Z2047,(R u121 Z2931 121)⟩,⟨Z606,(R Z1335 u92 92),(R u101 Z2322 101),Z3317⟩,⟨(R Z776 u75 75),Z1553,(R Z2432 u127 127),Z3570⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3840,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u28 Z1006 28),(R u37 Z1913 37),(R Z2778 u53 53)⟩,⟨Z471,Z1193,(R u121 Z2096 121),(R u57 Z2951 57)⟩,⟨Z647,(R (R u28 (R Z1416 u27 27) 28) u60 60),Z2347,Z3373⟩,⟨Z792,(R u28 Z1607 28),Z2472,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,Z818,(R u36 Z1726 36),Z2562⟩,⟨⟨Z285,Z3896,Z285,Z285⟩,(R u21 Z1078 21),(R u37 Z1974 37),(R (R (R Z2854 u115 115) u117 117) u127 127)⟩,⟨Z501,Z1223,Z2169,(R u121 Z3137 121)⟩,⟨Z702,Z1511,Z2375,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,Z920,(R u51 (R u36 Z1773 36) 51),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z335,Z4039,Z335,Z335⟩,Z1128,(R u36 Z2018 36),Z2911⟩,⟨Z525,(R u121 (R u91 Z1277 91) 121),Z2262,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z743,Z1538,Z2400,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z957 u17 17) u27 27),(R (R u36 Z1843 36) u44 44),(R (R (R Z2697 u100 100) u115 115) u124 124)⟩,⟨Z406,(R u85 Z1167 85),Z2057,(R u121 Z2935 121)⟩,⟨(R (R Z614 u75 75) u92 92),(R Z1340 u92 92),Z2332,Z3322⟩,⟨Z780,(R u63 Z1569 63),(R Z2457 u44 44),Z3587⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,Z1021,(R u101 Z1933 101),Z2794⟩,⟨Z476,Z1197,(R u121 Z2109 121),(R u57 Z2955 57)⟩,⟨Z654,(R u21 Z1455 21),Z2354,Z3397⟩,⟨Z796,(R Z1630 u64 64),Z2477,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,Z822,Z1732,Z2573⟩,⟨⟨Z290,Z3940,Z290,Z290⟩,(R u21 Z1083 21),(R u101 Z1987 101),Z2869⟩,⟨Z505,Z1227,(R (R Z2193 u44 44) u59 59),(R Z3179 u64 64)⟩,⟨Z712,Z1516,Z2382,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,(R u51 Z1785 51),(R u51 Z2648 51)⟩,⟨⟨(R Z352 u69 69),(R (R Z4076 u60 60) u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1132 21),(R u36 Z2024 36),(R u57 Z2923 57)⟩,⟨Z565,Z1296,(R (R Z2275 u100 100) u124 124),Z3304⟩,⟨Z760,Z1542,Z2409,Z3546⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3823,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u91 Z979 91),(R u101 Z1891 101),Z2765⟩,⟨(R u65 Z437 65),(R u85 Z1171 85),(R Z2063 u100 100),(R u121 Z2939 121)⟩,⟨Z618,(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2339,Z3328⟩,⟨Z784,Z1582,(R (R Z2461 u44 44) u64 64),Z3598⟩⟩,⟨⟨⟨Z181,Z3875,Z181,Z181⟩,(R Z1037 u92 92),(R u101 Z1937 101),(R Z2802 u117 117)⟩,⟨Z480,Z1202,(R Z2138 u44 44),(R u121 Z2978 121)⟩,⟨(R Z668 u69 69),(R u85 Z1481 85),Z2361,Z3424⟩,⟨Z806,Z1640,Z2482,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1758,Z2589⟩,⟨⟨(R Z298 u69 69),(R (R Z3958 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1997 101),(R Z2885 u64 64)⟩,⟨Z509,Z1235,(R Z2218 u75 75),Z3204⟩,⟨Z721,Z1521,(R u63 Z2388 63),Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3778,(R u1 Z92 1),(R u1 Z92 1)⟩,Z928,(R (R (R Z1815 u97 97) u100 100) u115 115),(R u51 Z2654 51)⟩,⟨⟨Z378,Z4125,Z378,Z378⟩,(R u21 Z1142 21),(R u36 Z2030 36),(R u57 Z2927 57)⟩,⟨(R u28 Z579 28),Z1305,(R u101 Z2304 101),(R (R Z3311 u124 124) u127 127)⟩,⟨(R Z772 u75 75),Z1546,Z2417,Z3563⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3829,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u28 Z994 28),(R u37 Z1907 37),Z2770⟩,⟨Z463,Z1188,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨Z630,(R u28 Z1405 28),Z2343,Z3337⟩,⟨Z788,(R u91 Z1591 91),Z2466,Z3613⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3879,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1046 21),Z1957,(R u51 Z2812 51)⟩,⟨Z491,Z1215,Z2142,(R u121 Z2982 121)⟩,⟨Z678,(R u85 Z1493 85),Z2367,Z3436⟩,⟨Z810,(R Z1654 u92 92),Z2486,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3680,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z815,Z1712,Z2548⟩,⟨⟨(R Z270 u5 5),Z3884,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1969 37),(R u63 (R u51 Z2824 51) 63)⟩,⟨Z498,Z1220,Z2166,(R u57 Z3112 57)⟩,⟨Z698,Z1506,Z2372,Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,Z1765,(R u51 Z2601 51)⟩,⟨⟨Z331,Z3979,Z331,Z331⟩,(R u85 Z1110 85),Z2011,Z2908⟩,⟨Z517,(R u121 Z1268 121),Z2250,Z3209⟩,⟨Z735,Z1533,Z2395,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z933 u81 81),(R (R u36 Z1839 36) u44 44),(R u36 Z2666 36)⟩,⟨⟨Z403,(R (R Z4162 u60 60) u124 124),Z403,Z403⟩,(R u85 Z1158 85),Z2051,(R u121 Z2932 121)⟩,⟨Z609,(R Z1336 u92 92),Z2325,Z3318⟩,⟨Z777,(R u63 Z1557 63),(R Z2434 u127 127),Z3582⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3848,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u28 Z1007 28),(R u37 Z1915 37),Z2790⟩,⟨Z472,Z1194,(R u121 Z2100 121),(R u57 Z2952 57)⟩,⟨Z648,(R (R u28 (R Z1417 u27 27) 28) u60 60),Z2348,Z3375⟩,⟨Z793,Z1609,Z2473,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3712,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z819,(R u36 Z1727 36),Z2563⟩,⟨⟨Z287,Z3897,Z287,Z287⟩,(R u21 Z1080 21),Z1983,(R (R (R Z2858 u115 115) u117 117) u127 127)⟩,⟨Z502,Z1224,Z2170,(R u121 Z3138 121)⟩,⟨Z705,Z1512,Z2376,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,(R u36 Z1774 36),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z343,Z4041,Z343,Z343⟩,Z1129,Z2019,(R u57 Z2915 57)⟩,⟨Z530,(R u121 Z1280 121),(R (R Z2270 u100 100) u124 124),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z747,Z1539,(R u63 Z2401 63),Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z967 91),(R (R u36 Z1844 36) u44 44),(R (R (R Z2698 u100 100) u115 115) u124 124)⟩,⟨(R u1 Z408 1),(R u85 Z1168 85),(R Z2058 u100 100),(R u121 Z2936 121)⟩,⟨(R (R Z615 u75 75) u92 92),(R u91 Z1385 91),Z2333,Z3325⟩,⟨Z781,(R u63 Z1573 63),(R (R Z2458 u44 44) u64 64),Z3589⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,Z1022,(R u101 Z1934 101),Z2796⟩,⟨Z477,Z1199,Z2117,(R u57 Z2956 57)⟩,⟨Z656,(R u21 Z1458 21),Z2356,Z3399⟩,⟨Z797,Z1634,Z2478,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,Z823,(R Z1737 u33 33),Z2583⟩,⟨⟨Z293,Z3944,Z293,Z293⟩,(R u21 Z1085 21),(R u101 Z1988 101),(R Z2880 u64 64)⟩,⟨Z506,Z1228,(R (R Z2194 u44 44) u59 59),(R Z3180 u64 64)⟩,⟨Z718,Z1518,Z2383,Z3491⟩⟩,⟨⟨⟨Z87,Z3764,Z87,Z87⟩,Z925,Z1809,(R u51 (R u36 Z2650 36) 51)⟩,⟨⟨Z353,Z4116,Z353,Z353⟩,(R u21 Z1133 21),Z2025,(R u57 Z2924 57)⟩,⟨Z566,(R u28 Z1299 28),Z2276,Z3305⟩,⟨Z764,Z1543,Z2412,Z3547⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,(R (R Z985 u81 81) u115 115),(R u101 Z1895 101),Z2766⟩,⟨(R u65 Z441 65),Z1180,Z2064,(R u121 Z2940 121)⟩,⟨Z619,(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2340,Z3331⟩,⟨Z785,(R u91 Z1584 91),Z2462,Z3604⟩⟩,⟨⟨⟨Z184,Z3876,Z184,Z184⟩,(R Z1039 u92 92),(R u101 Z1938 101),(R Z2804 u117 117)⟩,⟨Z486,Z1205,(R Z2139 u44 44),(R u121 Z2979 121)⟩,⟨(R Z669 u69 69),(R u85 Z1487 85),Z2362,Z3428⟩,⟨Z807,Z1641,Z2483,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,(R (R Z1759 u97 97) u100 100),Z2590⟩,⟨⟨Z305,Z3964,Z305,Z305⟩,(R u85 Z1106 85),(R u101 Z1998 101),Z2902⟩,⟨Z510,(R u57 Z1242 57),(R Z2219 u75 75),Z3205⟩,⟨Z723,Z1527,Z2389,Z3508⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3780,(R u1 Z99 1),(R u1 Z99 1)⟩,Z929,(R u36 Z1819 36),(R u51 (R u36 Z2657 36) 51)⟩,⟨⟨Z379,(R (R Z4130 u60 60) u124 124),Z379,Z379⟩,(R u21 Z1144 21),Z2031,(R u57 Z2928 57)⟩,⟨(R Z587 u44 44),Z1313,(R u101 Z2311 101),(R (R Z3312 u124 124) u127 127)⟩,⟨(R Z773 u75 75),Z1547,Z2421,Z3564⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3830,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u28 Z997 28),(R u37 Z1908 37),Z2771⟩,⟨Z465,Z1189,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R Z643 u5 5),(R u28 Z1406 28),Z2344,Z3339⟩,⟨Z789,(R u91 Z1596 91),Z2467,Z3614⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1958,(R u51 Z2813 51)⟩,⟨Z492,Z1216,(R Z2143 u44 44),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z692,Z1496,Z2368,Z3437⟩,⟨Z811,(R Z1655 u92 92),Z2487,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,Z816,(R u36 Z1723 36),Z2553⟩,⟨⟨(R Z272 u5 5),Z3885,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1076,(R u37 Z1970 37),(R u63 Z2826 63)⟩,⟨Z499,Z1221,Z2167,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z700,Z1507,Z2373,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z904 u17 17),(R u36 Z1770 36),(R u51 Z2606 51)⟩,⟨⟨Z333,Z4030,Z333,Z333⟩,(R u85 Z1111 85),(R u36 Z2016 36),Z2909⟩,⟨Z519,(R u121 Z1271 121),Z2253,Z3210⟩,⟨Z740,Z1536,(R u63 Z2398 63),Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z934 u81 81),(R u36 Z1841 36),Z2686⟩,⟨⟨Z404,(R (R Z4165 u60 60) u124 124),Z404,Z404⟩,(R u85 Z1159 85),Z2052,(R u121 Z2933 121)⟩,⟨(R (R Z612 u75 75) u92 92),(R Z1337 u92 92),Z2329,Z3319⟩,⟨Z778,(R u63 Z1562 63),Z2435,Z3583⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3854,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1012,Z1931,Z2792⟩,⟨Z474,Z1195,(R u121 Z2102 121),(R u57 Z2953 57)⟩,⟨Z650,(R (R u28 (R Z1418 u27 27) 28) u60 60),Z2349,Z3392⟩,⟨Z794,(R u28 Z1611 28),Z2474,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,Z35,Z35⟩,Z820,(R u36 Z1728 36),Z2565⟩,⟨⟨Z288,(R (R Z3915 u60 60) u124 124),Z288,Z288⟩,(R u21 Z1081 21),(R u101 Z1985 101),Z2859⟩,⟨Z503,Z1225,Z2188,(R (R Z3155 u117 117) u127 127)⟩,⟨Z707,Z1513,Z2377,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u51 (R u36 Z1775 36) 51),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z344,(R (R Z4047 u60 60) u124 124),Z344,Z344⟩,(R u21 Z1130 21),(R u36 Z2022 36),(R u57 Z2916 57)⟩,⟨(R Z533 u27 27),Z1288,(R (R Z2273 u100 100) u124 124),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z748,Z1540,(R u63 Z2402 63),Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,Z968,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2753⟩,⟨(R u1 Z411 1),(R u85 Z1169 85),(R Z2060 u100 100),(R u121 Z2937 121)⟩,⟨(R (R Z616 u75 75) u92 92),(R (R u91 (R Z1388 u75 75) 91) u92 92),Z2335,Z3326⟩,⟨Z782,(R Z1574 u27 27),(R Z2459 u64 64),Z3591⟩⟩,⟨⟨⟨Z178,Z3873,Z178,Z178⟩,Z1025,(R u101 Z1935 101),Z2797⟩,⟨Z478,Z1200,Z2124,(R Z2972 u60 60)⟩,⟨Z657,Z1470,Z2358,Z3401⟩,⟨Z804,Z1635,Z2479,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,Z825,Z1755,Z2586⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R Z2881 u64 64)⟩,⟨Z507,Z1231,(R (R Z2195 u44 44) u59 59),(R Z3181 u64 64)⟩,⟨Z719,Z1519,(R u63 Z2385 63),Z3495⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,Z926,(R (R (R Z1812 u97 97) u100 100) u115 115),(R u51 Z2651 51)⟩,⟨⟨Z369,(R (R Z4121 u60 60) u124 124),Z369,Z369⟩,(R u21 Z1140 21),(R u36 Z2028 36),(R u57 Z2925 57)⟩,⟨(R u28 Z568 28),(R u28 Z1300 28),(R u37 Z2278 37),Z3306⟩,⟨Z766,Z1544,Z2413,Z3550⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3827,(R u36 Z148 36),(R u36 Z148 36)⟩,Z989,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2767⟩,⟨(R Z455 u75 75),Z1182,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨Z621,(R (R u91 (R Z1392 u75 75) 91) u92 92),Z2341,Z3333⟩,⟨Z786,(R u91 Z1585 91),Z2464,Z3608⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3877,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1040 u92 92),(R u101 Z1940 101),Z2806⟩,⟨Z488,Z1206,(R Z2140 u44 44),(R u121 Z2980 121)⟩,⟨(R Z670 u69 69),(R u85 Z1488 85),Z2365,Z3432⟩,⟨Z808,Z1642,Z2484,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,Z898,(R (R Z1760 u97 97) u100 100),Z2591⟩,⟨⟨Z308,Z3971,Z308,Z308⟩,(R u85 Z1107 85),(R u101 Z1999 101),Z2903⟩,⟨Z511,(R u57 Z1245 57),(R Z2220 u75 75),Z3206⟩,⟨Z724,Z1529,(R u63 Z2390 63),Z3509⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3782,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z930 u81 81),(R u36 Z1822 36),(R u36 Z2659 36)⟩,⟨⟨Z400,(R (R Z4138 u60 60) u124 124),Z400,Z400⟩,Z1154,Z2045,(R (R u57 Z2929 57) u59 59)⟩,⟨Z602,Z1331,(R u101 Z2316 101),(R (R Z3313 u124 124) u127 127)⟩,⟨Z774,Z1550,Z2426,Z3566⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3831,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u28 Z1000 28),(R u37 Z1909 37),(R Z2776 u53 53)⟩,⟨Z466,Z1190,(R u57 Z2080 57),(R u121 Z2945 121)⟩,⟨(R Z644 u5 5),(R u28 Z1408 28),Z2345,Z3341⟩,⟨Z790,(R Z1603 u127 127),Z2468,Z3615⟩⟩,⟨⟨⟨Z259,Z3881,Z259,Z259⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u63 Z2814 63)⟩,⟨Z495,Z1217,Z2156,Z3105⟩,⟨Z693,Z1500,Z2369,Z3439⟩,⟨Z812,Z1656,(R u57 (R u51 Z2490 51) 57),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,Z817,(R u36 Z1724 36),Z2560⟩,⟨⟨Z284,Z3886,Z284,Z284⟩,(R u21 Z1077 21),(R u37 Z1971 37),Z2842⟩,⟨Z500,Z1222,Z2168,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z701,Z1510,Z2374,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z906 u17 17),(R u51 (R u36 Z1771 36) 51),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z334,(R (R Z4031 u60 60) u124 124),Z334,Z334⟩,(R u85 Z1112 85),(R u36 Z2017 36),Z2910⟩,⟨Z521,(R u121 (R u91 Z1274 91) 121),Z2256,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z741,Z1537,(R u63 Z2399 63),Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3791,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,(R (R u36 Z1842 36) u44 44),(R (R (R Z2694 u100 100) u115 115) u124 124)⟩,⟨Z405,(R u85 Z1166 85),Z2053,(R u121 Z2934 121)⟩,⟨(R Z613 u75 75),(R Z1338 u92 92),Z2330,Z3321⟩,⟨Z779,(R u63 Z1563 63),(R (R Z2456 u44 44) u64 64),Z3586⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,Z1016,(R u101 Z1932 101),Z2793⟩,⟨Z475,Z1196,(R u121 Z2106 121),(R u57 Z2954 57)⟩,⟨Z651,(R u21 Z1449 21),Z2351,Z3394⟩,⟨Z795,(R u28 Z1617 28),Z2476,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,Z821,Z1729,Z2567⟩,⟨⟨Z289,(R (R Z3937 u60 60) u124 124),Z289,Z289⟩,(R u21 Z1082 21),(R u101 Z1986 101),Z2862⟩,⟨Z504,Z1226,(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨Z710,Z1515,Z2379,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,Z923,(R u51 Z1782 51),Z2647⟩,⟨⟨(R Z349 u69 69),Z4068,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),(R u36 Z2023 36),(R u57 Z2917 57)⟩,⟨(R Z536 u27 27),(R u28 Z1290 28),(R (R Z2274 u100 100) u124 124),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z749,Z1541,Z2404,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z970 91),(R u101 Z1889 101),Z2764⟩,⟨Z429,(R u85 Z1170 85),(R Z2062 u100 100),(R u121 Z2938 121)⟩,⟨(R Z617 u92 92),(R (R u91 Z1389 91) u92 92),Z2336,Z3327⟩,⟨Z783,(R u91 Z1580 91),(R (R Z2460 u44 44) u64 64),Z3593⟩⟩,⟨⟨⟨Z179,Z3874,Z179,Z179⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2799⟩,⟨Z479,Z1201,Z2135,(R u121 Z2977 121)⟩,⟨(R Z665 u69 69),(R u85 Z1475 85),Z2359,Z3412⟩,⟨Z805,Z1636,Z2480,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3721,(R u1 Z42 1),(R u1 Z42 1)⟩,Z826,Z1756,Z2588⟩,⟨⟨(R Z297 u69 69),Z3952,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R Z2884 u64 64)⟩,⟨Z508,Z1232,Z2217,Z3200⟩,⟨Z720,Z1520,Z2387,Z3501⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3776,(R u1 Z89 1),(R u1 Z89 1)⟩,Z927,(R (R (R Z1814 u97 97) u100 100) u115 115),(R u51 (R u36 Z2653 36) 51)⟩,⟨⟨Z375,Z4122,Z375,Z375⟩,(R u21 Z1141 21),(R u36 Z2029 36),(R u57 Z2926 57)⟩,⟨(R u28 Z571 28),(R u28 Z1302 28),Z2299,Z3310⟩,⟨(R Z771 u75 75),Z1545,Z2415,Z3557⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3828,(R u36 Z150 36),(R u36 Z150 36)⟩,Z992,(R u37 Z1906 37),Z2768⟩,⟨Z459,Z1187,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨Z622,(R u91 (R Z1393 u75 75) 91),Z2342,Z3335⟩,⟨Z787,Z1587,Z2465,Z3611⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3878,(R Z192 u100 100),(R Z192 u100 100)⟩,(R Z1041 u92 92),(R u101 Z1941 101),(R u63 (R u51 Z2811 51) 63)⟩,⟨Z489,Z1213,(R Z2141 u44 44),(R u121 Z2981 121)⟩,⟨Z671,(R u85 Z1490 85),Z2366,Z3433⟩,⟨Z809,(R Z1653 u92 92),Z2485,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,Z899,(R (R Z1761 u97 97) u100 100),Z2592⟩,⟨⟨Z309,Z3972,Z309,Z309⟩,(R u85 Z1108 85),(R u101 Z2000 101),Z2906⟩,⟨Z513,(R (R Z1256 u17 17) u27 27),(R Z2221 u75 75),Z3207⟩,⟨Z731,Z1530,(R u63 Z2392 63),Z3512⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3784,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z931 u81 81),(R u36 Z1830 36),Z2660⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R u85 Z1156 85),Z2046,(R u121 Z2930 121)⟩,⟨Z604,Z1333,(R u101 Z2317 101),(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z775 u75 75),Z1551,(R Z2429 u127 127),Z3569⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3835,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u28 Z1003 28),(R u37 Z1910 37),(R Z2777 u53 53)⟩,⟨Z469,Z1192,(R u121 Z2093 121),Z2946⟩,⟨Z645,(R u28 Z1411 28),Z2346,Z3372⟩,⟨Z791,Z1606,Z2471,Z3616⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u63 Z2815 63)⟩,⟨Z496,Z1218,Z2164,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z694,Z1501,Z2370,Z3446⟩,⟨Z813,(R Z1657 u92 92),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
