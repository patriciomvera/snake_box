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
private def s2696085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (lf 8265006124671624773776) (lf 581699) (lf 125909316706469)) (node (node (lf 756688309476966532) (lf 86871082516496) (lf 756688309476966532) (lf 756688309476966532)) (lf 385059) (lf 14832738501) (lf 62129856716849)) (node (node (lf 117110136348821) (lf 11274616867) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 9003002018649834291348) (lf 68727732019293)) (node (node (lf 121508719730829) (lf 15033983072) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810925) (lf 139103053717661) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (lf 88255274378863047984037892) (lf 125908377247941) (lf 1612345847780524070)) (node (node (lf 113810124972175) (lf 85772107743256) (lf 113810124972175) (lf 113810124972175)) (lf 3020201997) (lf 16040845519) (lf 2056437)) (node (node (lf 10256777031044682629126) (lf 15301640227) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3557187605) (lf 123709622509721) (lf 9445872513900345000124)) (node (node (lf 855771900802187406) (lf 14227996756) (lf 855771900802187406) (lf 855771900802187406)) (lf 103915996946589) (lf 6376054815) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (lf 11745435815) (lf 117661100425350) (lf 1925227)) (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1728595) (lf 7852564533)) (node (node (lf 118757994471572) (lf 123156577386536) (lf 118757994471572) (lf 118757994471572)) (lf 12752142502) (lf 14967070875) (lf 3195139)) (node (node (lf 18143888220177) (lf 138553766936676) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405471) (lf 12986944728738600452128) (lf 3211583))) (node (node (node (lf 2751537159) (lf 3375485) (lf 2751537159) (lf 2751537159)) (lf 97318121824421) (lf 1925325) (lf 110016382146554406048989228)) (node (node (lf 46732801122309) (lf 138548935098396) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622097) (lf 12544308438262509879364) (lf 140753864818904)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819341499) (lf 51132995575837) (lf 3178773)) (node (lf 106113677910169) (lf 106115691421873) (lf 9445746397716005126304) (lf 3490121)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (lf 319523) (lf 1630403) (lf 130307497435301)) (node (node (lf 9887797121270329483268) (lf 98965710602256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532077) (lf 5436465223) (lf 13577312605488242360368)) (node (node (lf 7822230220957885309074) (lf 12885426211) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 797232803100295312) (lf 1540282755446358038) (lf 68726792364093)) (node (node (lf 8117414157133615939724) (lf 1925187) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187765) (lf 1826911) (lf 3309863))) (node (node (node (lf 78582687194285503361908741) (lf 3391845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063557) (lf 954875284410613892) (lf 7584161893)) (node (node (lf 97316511015053) (lf 92369177608216) (lf 97316511015053) (lf 97316511015053)) (lf 11879686309) (lf 7583965263) (lf 2056419)) (node (node (lf 1677910037) (lf 1335403) (lf 1677910037) (lf 1677910037)) (lf 4094074917) (lf 14564368537) (lf 210014909087838)) (node (node (lf 999903581552459918) (lf 14362173526) (lf 999903581552459918) (lf 999903581552459918)) (lf 7084401006900703232156) (lf 123710025195679) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3408241) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 1477237857751449668) (lf 1007723)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 6107619411) (lf 2007253)) (node (node (lf 1269787) (lf 11275206696) (lf 1269787) (lf 1269787)) (lf 12752142502) (lf 68725987057755) (lf 3326211)) (node (node (lf 53328528777233) (lf 16913358972) (lf 53328528777233) (lf 53328528777233)) (lf 12819325087) (lf 1585320401323032608) (lf 3408193))) (node (node (node (lf 1677860873) (lf 3473789) (lf 1677860873) (lf 1677860873)) (lf 128104984289447) (lf 1794243) (lf 139104127393965)) (node (node (lf 117108257235091) (lf 98966650126366) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605713) (lf 102762974726246480931749908) (lf 17181769944)) (node (node (lf 51129237069845) (lf 117660629778496) (lf 51129237069845) (lf 51129237069845)) (lf 16845889723) (lf 105181121517887267174711324) (lf 3408153)) (node (lf 123708011454623) (lf 141300197744817) (lf 827491) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 5704884293) (lf 9003056068993060733092)) (node (node (lf 95118293049477) (lf 116557896908816) (lf 95118293049477) (lf 95118293049477)) (lf 1532067) (lf 7449862223) (lf 958547)) (node (node (lf 17044108140563) (lf 1335363) (lf 17044108140563) (lf 17044108140563)) (lf 1482931) (lf 122060287959250) (lf 14020088513050138345532)) (node (node (lf 52231030448159) (lf 1597552) (lf 52231030448159) (lf 52231030448159)) (lf 139100906021045) (lf 53332690001999) (lf 3457321))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 5839118407) (lf 7584161833)) (node (node (lf 7674566190327676371080) (lf 13087473688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992677) (lf 62128917192781) (lf 1859763)) (node (node (lf 1677893641) (lf 16912449571) (lf 1677893641) (lf 1677893641)) (lf 93091568025196665124454420) (lf 6241869907) (lf 1720442135247568958)) (node (node (lf 35736342749213) (lf 125359358771296) (lf 35736342749213) (lf 35736342749213)) (lf 4362592315) (lf 122610245099679) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (lf 22542605918217) (lf 1477237857751433224) (lf 1941613)) (node (node (lf 46732801122323) (lf 13087506460) (lf 46732801122323) (lf 46732801122323)) (lf 11879702671) (lf 14295916691) (lf 16980549813)) (node (node (lf 50031738724379) (lf 13087703092) (lf 50031738724379) (lf 50031738724379)) (lf 4362412057) (lf 68725718605853) (lf 3449251)) (node (lf 53330676293657) (lf 4362592317) (lf 141302345490593) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (lf 128104447385737) (lf 6241787981) (lf 925807)) (node (node (lf 86321931657349) (lf 116558836432926) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 117112149942421) (lf 8389615675)) (node (node (lf 121506840682651) (lf 15772155968) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311931) (lf 121510733455517) (lf 3293467)) (node (lf 106113677893777) (lf 869299194305052832) (lf 59930162520101) (lf 3359055)))) (node (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 6778560517) (lf 7449894951)) (node (node (lf 87420906365063) (lf 9664552976) (lf 87420906365063) (lf 87420906365063)) (lf 3288703013) (lf 14966989007) (lf 811091)) (node (node (lf 47830433718279) (lf 14362001443) (lf 47830433718279) (lf 47830433718279)) (lf 1466515) (lf 123709622509781) (lf 141304224653501)) (node (node (lf 86441664369572614550798350) (lf 123159530176596) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472885) (lf 6510338079) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 581639) (lf 7047258153)) (node (node (lf 7674638256168252833928) (lf 125354526933016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906349229) (lf 62128917192721) (lf 8389566565)) (node (node (lf 119307817394325) (lf 11274838056) (lf 119307817394325) (lf 119307817394325)) (lf 1098981675319574676) (lf 16846135515) (lf 17248821441)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 1004422578034032798) (lf 3326265))) (node (node (node (lf 891803995215036551) (lf 3252619) (lf 891803995215036551) (lf 891803995215036551)) (lf 2751766537) (lf 12175328519692063703106) (lf 68727060930637)) (node (node (lf 46732801155093) (lf 125354795368476) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 8043744303020015894674) (lf 17248985321)) (node (node (lf 120407194837147) (lf 125356405981236) (lf 120407194837147) (lf 120407194837147)) (lf 1405158271601672216) (lf 68725987057741) (lf 3383707)) (node (lf 88521357631633) (lf 4362592289) (lf 141302345441441) (lf 3375433))) (node (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 7315496973) (lf 7584210991)) (node (node (lf 117108257235077) (lf 10604077086) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783081) (lf 8117540287063797563540) (lf 16980598971)) (node (node (lf 88521223348365) (lf 14228676692) (lf 88521223348365) (lf 88521223348365)) (lf 35738221977629) (lf 123709890863261) (lf 3522847)) (node (lf 123705863905425) (lf 1153027620231053472) (lf 107598678058756990325784612) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (lf 8265006124671490523280) (lf 680003) (lf 130307766132933)) (node (node (lf 15944059559941) (lf 9663963152) (lf 15944059559941) (lf 15944059559941)) (lf 483363) (lf 15906480325) (lf 62129722499121)) (node (node (lf 117110136283269) (lf 11275624488) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 1761367) (lf 68727732019261)) (node (node (lf 6936696433977169445004) (lf 15301640259) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810909) (lf 8265136760400524181660) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (lf 99517413531813) (lf 117111747289221) (lf 1612349146718060582)) (node (node (lf 113810124955783) (lf 86871619387416) (lf 113810124955783) (lf 113810124955783)) (lf 7315234853) (lf 8781650092566125265038) (lf 2007267)) (node (node (lf 1253401) (lf 15302156388) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 14564384921) (lf 9445872513899808129212)) (node (node (lf 999887088878043278) (lf 138552693194836) (lf 999887088878043278) (lf 999887088878043278)) (lf 139100905971885) (lf 6375989279) (lf 3309873))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 5436399685) (lf 893035)) (node (node (lf 12013707411) (lf 86871887822876) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 5839167571) (lf 7852433461)) (node (node (lf 118757524668552) (lf 125355600674856) (lf 118757524668552) (lf 118757524668552)) (lf 1556658) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 35736342732825) (lf 917611) (lf 35736342732825) (lf 35736342732825)) (lf 12953575599) (lf 1585320401457348640) (lf 3309887))) (node (node (node (lf 1140924421) (lf 3391869) (lf 1140924421) (lf 1140924421)) (lf 92919941079177) (lf 1695939) (lf 110016824881924623630434348)) (node (node (lf 83417800140907063963435012) (lf 10603487262) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62126769446959) (lf 12544200348022960848916) (lf 17181868264)) (node (node (lf 981886983952621714) (lf 12885450816) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107379) (lf 68725718556701) (lf 3211543)) (node (lf 123705863954585) (lf 106115691421857) (lf 9445746397715736690848) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (lf 417827) (lf 1728707) (lf 9003074085041039229124)) (node (node (lf 86321394720901) (lf 105562780467216) (lf 86321394720901) (lf 86321394720901)) (lf 1925293) (lf 7449747535) (lf 13577312604388730732592)) (node (node (lf 7822230218758660702340) (lf 12886237248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 864788446912544912) (lf 1540278906820018198) (lf 14020088513050675347548)) (node (node (lf 8117414157133615890572) (lf 1597547) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187741) (lf 53332690034775) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 1026932878448541828) (lf 860261)) (node (node (lf 97316510998665) (lf 98966247473176) (lf 97316510998665) (lf 97316510998665)) (lf 12685025453) (lf 62128917192783) (lf 2056403)) (node (node (lf 18143619768329) (lf 1925283) (lf 18143619768329) (lf 18143619768329)) (lf 4094074901) (lf 15101272217) (lf 210014909087806)) (node (node (lf 1318945) (lf 15772336214) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 123710025162959) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3441009) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 12101532530699875680264) (lf 1941739)) (node (node (lf 46730922074131) (lf 98966515908636) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 5839151123) (lf 2007221)) (node (node (lf 17044376608787) (lf 138549740404776) (lf 17044376608787) (lf 17044376608787)) (lf 4362510377) (lf 53332555816989) (lf 3350935)) (node (node (lf 53330676293661) (lf 16912449648) (lf 53330676293661) (lf 53330676293661)) (lf 12819226783) (lf 141302345490653) (lf 3440961))) (node (node (node (lf 2751602697) (lf 3506557) (lf 2751602697) (lf 2751602697)) (lf 128104447402121) (lf 1925339) (lf 1067481769849749676)) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 12544308438262509764628) (lf 2056315)) (node (node (lf 33537319477269) (lf 123158187999296) (lf 33537319477269) (lf 33537319477269)) (lf 9224227824150620029082) (lf 123709890978005) (lf 3473689)) (node (lf 88521223381137) (lf 141300197744801) (lf 1053967672365564066) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (lf 1466531) (lf 6778626117) (lf 9003074083391570215076)) (node (node (lf 918828892453707908) (lf 117657408552976) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925307) (lf 7449731087) (lf 1007715)) (node (node (lf 47830433718291) (lf 1597603) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 118761685926086) (lf 114852565098911132447113276)) (node (node (lf 34636696870935) (lf 16912449603) (lf 34636696870935) (lf 34636696870935)) (lf 139100906021021) (lf 6510338135) (lf 3522857))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 647239) (lf 860201)) (node (node (lf 7674638247921714299016) (lf 116558433779736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611185293) (lf 7584096337) (lf 1728691)) (node (node (lf 2214797321) (lf 16912769148) (lf 2214797321) (lf 2214797321)) (lf 103915996881045) (lf 6107586587) (lf 17249050849)) (node (node (lf 53328528793629) (lf 15033262176) (lf 53328528793629) (lf 53328528793629)) (lf 35738356146207) (lf 122609976598687) (lf 3211577))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 876621) (lf 68727060930661)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 14698602707) (lf 16443547861)) (node (node (lf 10404369013426366930962) (lf 116560312827956) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 171528109326376) (lf 53332555767885) (lf 3482023)) (node (lf 53330676293649) (lf 35738356260913) (lf 141302345474265) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (lf 128104984289417) (lf 6241755205) (lf 7584211023)) (node (node (lf 99516339658901) (lf 117658348077086) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 121510599237829) (lf 1007707)) (node (node (lf 86322065875085) (lf 12885819456) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860085) (lf 123709890928845) (lf 3326235)) (node (lf 123705863938193) (lf 1153027620231151792) (lf 55531981545509) (lf 3457359)))) (node (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 55531042086981) (lf 1612349146718289990)) (node (node (lf 96216999387271) (lf 15771762704) (lf 96216999387271) (lf 96216999387271)) (lf 4094042157) (lf 14027448463) (lf 811059)) (node (node (lf 47830836371475) (lf 14362632278) (lf 47830836371475) (lf 47830836371475)) (lf 12550824083) (lf 14564384981) (lf 141304224522429)) (node (node (lf 86441664369572614550765582) (lf 125358553464916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557073053) (lf 6376087639) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154452519) (lf 5839118407) (lf 7584161833)) (node (node (lf 1204243) (lf 10201423896) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 123709085573265) (lf 8389566549)) (node (node (lf 119307280490633) (lf 13087604776) (lf 119307280490633) (lf 119307280490633)) (lf 1098977826827436180) (lf 14832853147) (lf 141304157438144)) (node (node (lf 35736342749201) (lf 15301697636) (lf 35736342749201) (lf 35736342749201)) (lf 4228243487) (lf 1843297) (lf 3391803))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 3288670217) (lf 1695949) (lf 68727060930605)) (node (node (lf 29139004465157) (lf 10469859356) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715618958) (lf 1744981) (lf 17248985305)) (node (node (lf 102814874558611) (lf 12080472116) (lf 102814874558611) (lf 102814874558611)) (lf 4228358203) (lf 53332555702301) (lf 3178761)) (node (lf 106113677910173) (lf 4362575921) (lf 9445746397716005191888) (lf 3408201))) (node (node (node (lf 92919001325701) (lf 3539327) (lf 92919001325701) (lf 92919001325701)) (lf 1044928033423917192) (lf 14832771277) (lf 909391)) (node (node (lf 117110136316053) (lf 15771877406) (lf 117110136316053) (lf 117110136316053)) (lf 97318524493969) (lf 9003002018649834406036) (lf 16846119099)) (node (node (lf 121506840682645) (lf 14362001475) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311925) (lf 139103322218653) (lf 3326241)) (node (lf 123708011454617) (lf 1153027620096835744) (lf 107598678076771388835266596) (lf 3473749))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 811075) (lf 130307766132901)) (node (node (lf 24740957921293) (lf 10939924496) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 15906480269) (lf 13577312605488510992464)) (node (node (lf 6641530511650192507012) (lf 12080021539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 52232641470487) (lf 68727731888189)) (node (node (lf 8117288054694580748428) (lf 15302418532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570745373) (lf 9298167940976811278492) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 125908377182341) (lf 1612349146315407398)) (node (node (lf 927837191354310790) (lf 10200834072) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315365933) (lf 1712209) (lf 2007251)) (node (node (lf 18143619768341) (lf 876579) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834773) (lf 15101272277) (lf 9335178535360133824700)) (node (node (lf 999903581619609754) (lf 123159664394326) (lf 999903581619609754) (lf 999903581619609754)) (lf 139100905971869) (lf 105784551419033653416149022) (lf 3326257))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (lf 11342766215) (lf 4765294601) (lf 909419)) (node (node (lf 14161191059) (lf 10469269532) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 6107603027) (lf 2072821)) (node (node (lf 118757994471560) (lf 11275165736) (lf 118757994471560) (lf 118757994471560)) (lf 1458342) (lf 1810525) (lf 3252619)) (node (node (lf 53328528777241) (lf 1925232) (lf 53328528777241) (lf 53328528777241)) (lf 12953575583) (lf 12986944728738600452128) (lf 3350935))) (node (node (node (lf 1677795333) (lf 3416479) (lf 1677795333) (lf 1677795333)) (lf 128104447402149) (lf 1794255) (lf 110016824868412175078228012)) (node (node (lf 86321931657363) (lf 10940039198) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688721) (lf 12544308438262509879316) (lf 17181868248)) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 68725718491165) (lf 3326231)) (node (lf 106113677910161) (lf 141300197744829) (lf 9445746396616225063072) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (lf 811043) (lf 1859779) (lf 9003074085041039229092)) (node (node (lf 95118293082253) (lf 9664225296) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 7449731143) (lf 1007733)) (node (node (lf 7822230220957683957892) (lf 548899) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1466419) (lf 1540282755446259734) (lf 14020088513050675347516)) (node (node (lf 1302559) (lf 1925315) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 6510338139) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 1026937276495052932) (lf 7047258153)) (node (node (lf 114908697043081) (lf 105563317338136) (lf 114908697043081) (lf 114908697043081)) (lf 11879686285) (lf 6510223437) (lf 2056371)) (node (node (lf 1677910025) (lf 917539) (lf 1677910025) (lf 1677910025)) (lf 3557072917) (lf 1008925627905638552) (lf 210014908956734)) (node (node (lf 18144022470681) (lf 14362214486) (lf 18144022470681) (lf 18144022470681)) (lf 9298010295745849426076) (lf 123710025162911) (lf 3473717))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (lf 26940786663461) (lf 1477237857080344584) (lf 1925347)) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 14430150867) (lf 16980549861)) (node (node (lf 32437673631771) (lf 105565196386356) (lf 32437673631771) (lf 32437673631771)) (lf 4362510361) (lf 68725718605909) (lf 3391749)) (node (lf 35736342700049) (lf 864796144299262110) (lf 141302345490649) (lf 3473729))) (node (node (node (lf 2751668233) (lf 3539325) (lf 2751668233) (lf 2751668233)) (lf 97318121808009) (lf 1053962173398220994) (lf 1135037413930401964)) (node (node (lf 117108525670547) (lf 10603749406) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 119311307530389) (lf 1024123)) (node (node (lf 85837127663781805736280084) (lf 125357211287616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 123709890977949) (lf 3522841)) (node (lf 106113677893785) (lf 106115557105825) (lf 1876069) (lf 3293515)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (lf 1859747) (lf 6778691653) (lf 9003074085041038983332)) (node (node (lf 25840603766799) (lf 123154966773776) (lf 25840603766799) (lf 25840603766799)) (lf 1053944579064430754) (lf 100949364644900102929432590) (lf 1007699)) (node (node (lf 17044108140551) (lf 14227767331) (lf 17044108140551) (lf 17044108140551)) (lf 12148170899) (lf 122060287959238) (lf 14020088509751603462204)) (node (node (lf 52231030431767) (lf 16913031292) (lf 52231030431767) (lf 52231030431767)) (lf 106115557138605) (lf 53332690001951) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 712775) (lf 7584161893)) (node (node (lf 7674638256168252850316) (lf 117657945423896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218149) (lf 6510223377) (lf 1126034062429536434)) (node (node (lf 10330320810210796666888) (lf 98967321215016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846776247694688404) (lf 104576584825608357357961242) (lf 17249050817)) (node (node (lf 18144022437905) (lf 15772418144) (lf 18144022437905) (lf 18144022437905)) (lf 4362592303) (lf 1008928926708973774) (lf 3227961))) (node (node (node (lf 13355835527) (lf 3359091) (lf 13355835527) (lf 13355835527)) (lf 2751782921) (lf 876623) (lf 62129722662989)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 11745419407) (lf 14430134419) (lf 16443547829)) (node (node (lf 87421711769747) (lf 117659824472116) (lf 87421711769747) (lf 87421711769747)) (lf 171527303921688) (lf 68725987057749) (lf 3514795)) (node (lf 87046200935750735069642768) (lf 35738356260897) (lf 123709890961569) (lf 3178821))) (node (node (node (lf 92919001325703) (lf 3441023) (lf 92919001325703) (lf 92919001325703)) (lf 792726454291169416) (lf 7315497029) (lf 7584210991)) (node (node (lf 117108525703317) (lf 123155906297886) (lf 117108525703317) (lf 117108525703317)) (lf 91880723694654925561987088) (lf 121510599237781) (lf 1007675)) (node (node (lf 103914386186381) (lf 138551351017536) (lf 103914386186381) (lf 103914386186381)) (lf 68723570860061) (lf 139103322218709) (lf 3522845)) (node (lf 123708011454621) (lf 1153027620231151776) (lf 107598678076773038304280644) (lf 3375445)))) (node (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 55531042021381) (lf 1612349146718289958)) (node (node (lf 113809185431687) (lf 9664593936) (lf 113809185431687) (lf 113809185431687)) (lf 7315267629) (lf 14966972615) (lf 679987)) (node (node (lf 47830836371463) (lf 15033172003) (lf 47830836371463) (lf 47830836371463)) (lf 1482805) (lf 119311441764505) (lf 9445872513900345131228)) (node (node (lf 122608365609119) (lf 14227955796) (lf 122608365609119) (lf 122608365609119)) (lf 139101174472877) (lf 6376087583) (lf 3326251))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (lf 2751782919) (lf 118211393151111) (lf 15638241449)) (node (node (lf 1543675923) (lf 15771828248) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 123709085556881) (lf 8389566517)) (node (node (lf 119307817394313) (lf 116559507521576) (lf 119307817394313) (lf 119307817394313)) (lf 1098981675319459988) (lf 14967070931) (lf 3162371)) (node (node (lf 53328528793617) (lf 15772450916) (lf 53328528793617) (lf 53328528793617)) (lf 11732417495893935505438) (lf 53332690051105) (lf 3522875))) (node (node (node (lf 1140924423) (lf 3187075) (lf 1140924423) (lf 1140924423)) (lf 7046832169) (lf 1679555) (lf 68726792429645)) (node (node (lf 46731190509573) (lf 15771861020) (lf 46731190509573) (lf 46731190509573)) (lf 1450033) (lf 51132995624981) (lf 16443580633)) (node (node (lf 120407060603027) (lf 15772057652) (lf 120407060603027) (lf 120407060603027)) (lf 4228341787) (lf 68725987057693) (lf 3293449)) (node (lf 123705863954589) (lf 4362477601) (lf 8302034753247350751392) (lf 3424585))) (node (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957384) (lf 15906513101) (lf 909359)) (node (node (lf 99516339626117) (lf 10604118046) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783057) (lf 9002984002601856041108) (lf 1135045110511911098)) (node (node (lf 121508719763613) (lf 14362894422) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311917) (lf 139103053717709) (lf 3178789)) (node (lf 123708011454609) (lf 1597507) (lf 107598678076773038304034852) (lf 3490133))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (lf 303139) (lf 1614019) (lf 128108474179749)) (node (node (lf 42333143965709) (lf 92368640737296) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 1695823) (lf 13577312605488510992432)) (node (node (lf 7822122132367603810436) (lf 12080930868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 864788446912544936) (lf 1540282755446358086) (lf 68727329366077)) (node (node (lf 8117414157133615939732) (lf 876611) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95507501207548606221221916) (lf 9298154428528259072156) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 1026937276964839618) (lf 1908841)) (node (node (lf 26939175854089) (lf 10939990040) (lf 26939175854089) (lf 26939175854089)) (lf 7315234829) (lf 6510223439) (lf 2007219)) (node (node (lf 13745439023113) (lf 1925155) (lf 13745439023113) (lf 13745439023113)) (lf 29140480991253) (lf 123709622493337) (lf 9445872510601273245884)) (node (node (lf 999903581619609742) (lf 125358687682646) (lf 999903581619609742) (lf 999903581619609742)) (lf 139100905906333) (lf 123710025195735) (lf 3375413))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (lf 11745419399) (lf 7047094341) (lf 876643)) (node (node (lf 945853788618653843) (lf 10940022812) (lf 945853788618653843) (lf 945853788618653843)) (lf 4228243495) (lf 5704933395) (lf 2007269)) (node (node (lf 972865490711117960) (lf 15771959336) (lf 972865490711117960) (lf 972865490711117960)) (lf 1556646) (lf 53332555817045) (lf 3293443)) (node (node (lf 35736342732817) (lf 16912449643) (lf 35736342732817) (lf 35736342732817)) (lf 106115691307167) (lf 1585320401457250336) (lf 3375425))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824393) (lf 1925327) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 92369580261406) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 12544308434414017740820) (lf 16376463576)) (node (node (lf 33537051025429) (lf 116561118134336) (lf 33537051025429) (lf 33537051025429)) (lf 12819325083) (lf 105181121531399715726917660) (lf 3375385)) (node (lf 123705863954577) (lf 106115691323553) (lf 1859683) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (lf 1351843) (lf 1613893) (lf 8707908163813707907236)) (node (node (lf 112710479126669) (lf 13087408144) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 5302181903) (lf 958563)) (node (node (lf 7822230220957885309060) (lf 1597475) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959857203) (lf 999917878962176198) (lf 14020088513050675216444)) (node (node (lf 34636831121431) (lf 917571) (lf 34636831121431) (lf 34636831121431)) (lf 103916399665309) (lf 53332690034719) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 1630279) (lf 925801)) (node (node (lf 6493974569610265067656) (lf 10201096216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906250925) (lf 7583965261) (lf 1859795)) (node (node (lf 2214797333) (lf 1335408) (lf 2214797333) (lf 2214797333)) (lf 33538661720085) (lf 6376104027) (lf 210014103650366)) (node (node (lf 18144022470673) (lf 138552827412566) (lf 18144022470673) (lf 18144022470673)) (lf 1564735) (lf 123710025097375) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (lf 2751782949) (lf 1477237857751449608) (lf 2056427)) (node (node (lf 46731190509587) (lf 10469531676) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 14698586323) (lf 16980549845)) (node (node (lf 50029859676187) (lf 12080144436) (lf 50029859676187) (lf 50029859676187)) (lf 3557105689) (lf 51133398294557) (lf 3416479)) (node (lf 53328528744465) (lf 1581121) (lf 141302345490641) (lf 3506497))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289445) (lf 1679437) (lf 1957999)) (node (node (lf 117110136283283) (lf 13087522846) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446953) (lf 121510330785941) (lf 8389615707)) (node (node (lf 85837127663781805736230924) (lf 12885778496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026805) (lf 139103053766869) (lf 3162395)) (node (lf 123705863938201) (lf 141300197728417) (lf 59930162520133) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 5704818693) (lf 7449944103)) (node (node (lf 43432789811215) (lf 125353990062096) (lf 43432789811215) (lf 43432789811215)) (lf 1417261) (lf 14027448519) (lf 1007667)) (node (node (lf 47830836387863) (lf 14228414548) (lf 47830836387863) (lf 47830836387863)) (lf 1532083) (lf 122060220809414) (lf 141304224768221)) (node (node (lf 86441664369572614550798358) (lf 117661971955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138589) (lf 6510338127) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 5839052807) (lf 62129454227497)) (node (node (lf 7674638256168252850312) (lf 123155503644696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992653) (lf 7583965201) (lf 2007157)) (node (node (lf 88520954912905) (lf 105564391079976) (lf 88520954912905) (lf 88520954912905)) (lf 1098981675319574692) (lf 14967087323) (lf 141304224555201)) (node (node (lf 35736342749209) (lf 15033303136) (lf 35736342749209) (lf 35736342749209)) (lf 4362592287) (lf 1008928926708908190) (lf 3309881))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (lf 3288670245) (lf 876635) (lf 62129722662957)) (node (node (lf 46730922074117) (lf 123155772080156) (lf 46730922074117) (lf 46730922074117)) (lf 12819226767) (lf 14698569875) (lf 16443416757)) (node (node (lf 102815008792731) (lf 123157382692916) (lf 102815008792731) (lf 102815008792731)) (lf 171528109228056) (lf 53332555767837) (lf 3547567)) (node (lf 88521357631641) (lf 4362592305) (lf 141302345474209) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957412) (lf 7315628109) (lf 7584211023)) (node (node (lf 99516071190661) (lf 125354929586206) (lf 99516071190661) (lf 99516071190661)) (lf 91882494582086001678942224) (lf 9003002018649834406084) (lf 16980599003)) (node (node (lf 121506572230797) (lf 14227767363) (lf 121506572230797) (lf 121506572230797)) (lf 35738221977645) (lf 123709890928797) (lf 3359007)) (node (lf 106113677861009) (lf 9445602264933595480224) (lf 107598678076773038304280612) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (lf 88253503491431971867082756) (lf 97926681115943859833552900) (lf 13208364209916231598118)) (node (node (lf 96217938927759) (lf 138548129792016) (lf 96217938927759) (lf 96217938927759)) (lf 4094009381) (lf 13893165199) (lf 13651140117477859147826)) (node (node (lf 10256524826167014998022) (lf 15033720928) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187621) (lf 15101272279) (lf 9445872513900345131196)) (node (node (lf 122606218076303) (lf 15772319828) (lf 122606218076303) (lf 122606218076303)) (lf 139101174472861) (lf 6376054863) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (lf 10846892702916925472774) (lf 113263053914246) (lf 15638233256)) (node (node (lf 1812111379) (lf 10201464856) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 123159329751244) (lf 7852564565)) (node (node (lf 87971199090824) (lf 117659019165736) (lf 87971199090824) (lf 87971199090824)) (lf 12819259559) (lf 16846151899) (lf 3187075)) (node (node (lf 53330676293663) (lf 15301738596) (lf 53330676293663) (lf 53330676293663)) (lf 12953575611) (lf 1585320401457348688) (lf 3178813))) (node (node (node (lf 1677795335) (lf 3219847) (lf 1677795335) (lf 1677795335)) (lf 89464347790445215167578120) (lf 1794253) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 10469900316) (lf 46732801187861) (lf 46732801187861)) (lf 62125695688745) (lf 51132995510293) (lf 17248887001)) (node (node (lf 981886983952629915) (lf 12080513076) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665754) (lf 68725718556749) (lf 3178765)) (node (lf 88521357598865) (lf 11806208975238779502624) (lf 9445746397716005191840) (lf 3457353))) (node (node (node (lf 756683911430455428) (lf 85771570872336) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915941000) (lf 14027432077) (lf 62129856946257)) (node (node (lf 117108525670533) (lf 138549069316126) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 9003002017000365523092) (lf 2072701)) (node (node (lf 103914386137229) (lf 15033172035) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311901) (lf 121510330736797) (lf 3227941)) (node (lf 8264866511433774596240) (lf 565315) (lf 128108474425509) (lf 3539285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x524e6c4350a0d 0xcf24e7c07100ee 0xd0a19ac3350d4e 0x1bb439649d18622) (w 0x2756261850893a7 0x275e385869509c1 0x1d443a988670ff6 0x18d42fe882b105a)) (q (w 0x1cb23a9c653082a 0x219441449d98d2a 0x1c8a4eec84913b7 0x1432391c7270d42) (w 0x21c440047278b2a 0x14344f0c7d913bf 0x278e21a8633089a 0x206c4f2c86510c5))) (q (q (w 0x18524f4c70b13cf 0x1caa307c60f0d46 0x27405946158ce2 0x58a04ec46d0126) (w 0xd960c2818b06ca 0x13e24f5c9df0ecd 0x139227cc5010d4a 0x3dc00a45018986)) (q (w 0x21c443749ed81ce 0x1cb44f8c86113df 0x1bb42d089f38e1e 0x27de4f2884893eb) (w 0x1c9a4fcc6850e16 0x1a4c3984727822e 0x1d64437872e8e63 0x1cd4399896a93f7)))) (q (q (q (w 0x26e439c897493fb 0x78c0a249ff93fa 0xf041e382949403 0x280e0f08144878f) (w 0x13ea502c5e90c35 0x27ec3e34a0781f6 0x200443887f49413 0x1cc6398861a9417)) (q (w 0x23d2506c85f0fcd 0x514507c1fb03c2 0x284e43888189423 0x285e2e38a1590de) (w 0x1a7a50cca0b09cd 0x25aa42ac75910aa 0x78c4754a119422 0x28460a28a1103f6))) (q (q (w 0x286e41c884f100d 0x1fda50ec6990bf1 0x288640d8a1f90ca 0x288e49b863d12d9) (w 0x141c509ca131001 0x289e3ac87a6944b 0x1f3c410c8231041 0x1ca2514c3df0b8e)) (q (w 0x1b143724a2b8dda 0x28be42d87f8945b 0x1ca2518c5ad0a21 0x1722519c5070d2a) (w 0x28d63fb874f1036 0x281a51bc6ed0e55 0x26f414a4a078dae 0x28e610782230456))))) (q (q (q (q (w 0x218251dc8710f8d 0x1d8c08f4a3d90e2 0x1d8e0eb81a0823f 0x28fe46580fb11a5) (w 0xa52520c0f3027d 0x75c0d14a4385fe 0x1cbc3388972948b 0x24f407d8934948f)) (q (w 0x292e43888469493 0x2582526c6891066 0x1c7a527c6cb0d8a 0x1a343964a518d5a) (w 0x295640c85c694a7 0x11643cd88170fd9 0x9141a24a57850a 0x296e18a833894b3))) (q (q (w 0x124c5194a5d81de 0xebc1a1448f891e 0x1b441cc87209467 0x138c34884ea94bf) (w 0xa143a5879c89c7 0x259c0f681448f3b 0x1a942894a6191a6 0x133427d4a638dce)) (q (w 0x299e122834694cb 0xa52534c3190685 0x3d44a94a6b8df2 0xd1251fca3f01e6) (w 0x1b3c27d4a6d8d4e 0xc4419c4a6f8b02 0x1d963a5876494e3 0x1ea2539c2a90529)))) (q (q (q (w 0x213c3fd47a990ca 0x17e42738a75905a 0x29e61d2833894ef 0x21ba53dc241068d) (w 0x1a742744a3b9476 0x28d42754a7d8662 0x29fe41187fc89d7 0x2532540c5551181)) (q (w 0x259a541c95703f6 0x25a2542c99903f6 0x23d2543c9a503f6 0x9ea544c1ef03ae) (w 0x1c8a545c20f0422 0x17442884a8d8ca2 0x2a464388832951f 0x1bcc3964a93904e))) (q (q (w 0x2a5e3598344952b 0xa1254cc6970e59 0x292c437479b8f36 0x1c7254dc72b1497) (w 0x5742a14a9d8d4e 0x28ec30a415d89ae 0x23bc00a44d787be 0x84c1a2454391ca)) (q (w 0x1b4453c48e58422 0xe7c1fd48ef8622 0x216c4334a3b83da 0x2a7e36486e694f3) (w 0x25a2550c55d0e1d 0xe0c1bc89af0e6a 0x2a96376870e9547 0x1c3a553c1c90b89)))))) (q (q (q (q (q (w 0x39400a4aa98a8a 0x3240a14aab81e2 0x2abe0788146955b 0x12742a0c5410b69) (w 0x141a2dac1a70342 0x6fc4514ab18b26 0x2ad642d88049567 0x2ae62838ab790ea)) (q (w 0x207455dc85b0fb9 0x171c55fc44f157b 0x2b0e035887c9583 0x19b2562c8590e85) (w 0x2b1e3058611056a 0x19b415782b504fd 0x2b2e37e86b49593 0x2b361c883a30529))) (q (q (w 0x11640028ac50fd1 0x2b3e41085c6958b 0x1c3a568c9e90b7d 0x1c3a569c74f10c6) (w 0x2b5e2e48ad593ce 0xcea56cc8590fd1 0x20045584adb8622 0x138456ec7f50eb2)) (q (w 0x1fdc43287da95bf 0xa52571c44915c3 0x1cb21c9c393074e 0x16642e38ae5942a) (w 0x1d2c3a44ae7876e 0x1d7c42e87e48e93 0x1a642fa474b88b2 0x1fdc41484e115d3)))) (q (q (q (w 0xdfc1ef4aeb8e9e 0xf24158829495db 0xc444e8833b0672 0x3f4075801495df) (w 0x22ac45083110672 0x2bc61b6837b06fe 0x21e4579c8210b7d 0x2bde4ef886095eb)) (q (w 0x296a57cc8231011 0xc5c14a4a5b81d6 0x1c3c1ea89d295f7 0x206443088750b86) (w 0x200440287590ea2 0x1aec37684c30a0e 0x1bb438543d58aaa 0x2bf64e888aa8eb3))) (q (q (w 0x1ad257fc69909cd 0x37c2724b018dee 0x1b8a581c6c30aae 0x12cc2e34b058d96) (w 0x2c264f385c8960f 0x2c2e10c86390bf1 0x25b2512ca250b85 0x1b1c3704b0d882a)) (q (w 0x2c4625985c8961f 0x170a589cad50b85 0x196c3864b159426 0x2c6641187e0962f) (w 0xf1a3b6c7570ed9 0x76c1fd83f90736 0x2c7625c85c69637 0x232a58fc41509c1))))) (q (q (q (q (w 0x28bc4334b2181aa 0x103c38584e31647 0x1aec30686110ca2 0x1c3c34a84e4964b) (w 0x1d5443387fd164f 0x1d563d587af0ea2 0x1d0e3a287430009 0x13923a2c6bb0ea9)) (q (w 0x182a3a8c7510ff2 0x2b7427247558d8e 0xb341f947f98986 0x1b1c37147fd85a6) (w 0x2ca60ab81a495bb 0x23ca595c36d0e1d 0x2562596c5930b32 0x11d43854b2f882a))) (q (q (w 0x2cce06484e29663 0x1ad259ac311066d 0x1d5c3c94b3786d2 0x2ce6329895e8f27) (w 0x2cee4a186531291 0x2cf6259863b089d 0x55c0c44b3f80da 0x1d5e3ab87b09683)) (q (w 0x17223d8c22f1669 0x12cc2244b43957a 0x1e663cc8284968b 0x2d1e3858b2309c9) (w 0x218427286950e15 0x17d25a4c6bb0fea 0x18e44df4b4b8d26 0x1fa63f48458969b)))) (q (q (q (w 0xcd25a7c3890529 0x2d4e2fc8b51842e 0xe3e1d0838f0529 0x1c3a5aac971119a) (w 0x218c2708b578d2a 0x21323a7c74f0fee 0x2d6640f884d909e 0x11225adc5c90d16)) (q (w 0x2d7e2e48b5d957a 0x2d8625984150c6a 0x2d8e20a86350891 0x13aa5b2c55709d5) (w 0x276c3ed4b678966 0x2dae58c844896d3 0xce25b6c0350671 0x1afc2754b6f8562))) (q (q (w 0x2dce39a86e296e3 0x213c3ef4b758d8a 0x2c823b5c76b0fbf 0x2b842734b2181b2) (w 0x2de6333860c96ef 0x2dee0e881c51199 0x13825beca1f0ed1 0x1cf40024b7f8aa6)) (q (w 0xf141f8473d8e7e 0x2e062618ab08e7f 0x170a5c1c5570b85 0x164c1ea4b85838a) (w 0x2e1e1d789d087ab 0x2e263aa840f09c1 0x28925c5c351127d 0x151427d4b8d8b26))))))) (q (q (q (q (q (q (w 0xd444b84b8f8192 0x2e4e28d86e69723 0x61a5cac6a70685 0x23405a4b9782aa) (w 0x1dbe42e876e9733 0x2e6e2868a130b8d 0x31a5cec593127d 0xc640768b9f82aa)) (q (w 0x1bb43884ba189a2 0x2e8e43887d88e23 0x2e9636185570ff1 0x2e9e49f834b12d1) (w 0x2ea64b3834b1279 0x2e925d5c4d90d69 0x56c1e64ba581be 0x6ac5c6415b82aa))) (q (q (w 0x2ebe2948a9e975b 0x61a5d8c58109f5 0x77c0a24bb382b2 0x2aac0eb8140976b) (w 0x2ede3a283309557 0x1af41c181b31625 0x2eee329870a9773 0x1c325dec4cd0a21)) (q (w 0x141a5dfc65b0702 0x283440a4bc1956a 0xbcc1ef481588b2 0x2f0e3ec8448941b) (w 0x2d3a5e2c6cb0dcd 0xac41d54b4f872a 0x2f260e48b12978f 0x2f2e3948a4b0d0d)))) (q (q (q (w 0x2f125e6c67905be 0x103c27c4bcf8a56 0x2f4634985450bea 0x13825e9c4970bb9) (w 0x2f5620a87151646 0x1cb25ebc871104d 0x1c3a5ecc5a1076e 0x158c2808bdb9646)) (q (w 0x2f7635e838301be 0x8d25c9c6c91725 0xcdc1fd80fd0552 0x2f7e0fa83970672) (w 0x18825f0ca9b0d0d 0x20ec2fc8be3849e 0x1afc3f08823105e 0x2cbc4ac844d0bd2))) (q (q (w 0xf144744be58c66 0xa525f3c117068e 0xd0417e830306c6 0x1cc25f4c3f907ea) (w 0x23a42d08beb8ce2 0x7f45f483af078a 0x20ec22784b71112 0x216c41187d910ea)) (q (w 0x2004402880910e2 0x10d44af8be70a16 0x14944aa89530986 0x18cc03686e50a3e) (w 0x241c4ae894d0e72 0x2f7c0834be7869e 0x10d42d0850c97d3 0x2fbe34c861a97db))))) (q (q (q (q (w 0xc441a24bf18a16 0x2fd65368be717e7 0xfe41fa82fd169d 0x2fe62b1850097ef) (w 0x181419b4bfb81aa 0x1b2c3724bfd8e3e 0x300628f86e497ff 0x1c7c35682a9066d)) (q (w 0x27ac09a4c03855e 0x301625b844e93d7 0x158c5edcbdb09c9 0x1aec604c6ed180f) (w 0x30361e283469817 0x1bb4607c6710e51 0x304e2b184e49823 0x30560a6814f14ad))) (q (q (w 0x1a2260bcbd710dd 0x306e3948c199496 0x21d25becb7d0269 0x14943724c1d90b6) (w 0x308639c8c1f8d92 0xc1a611c94d0216 0x309616783cd0512 0x309e14382890799)) (q (w 0xd02614c3c30529 0x1f6c2284c2b8d4e 0x3545be84e6985b 0x1ce46004c2f835a) (w 0x20aa619c6cb1863 0x30d63868a7994f2 0x147c2894c378bfa 0x1a9436589551873)))) (q (q (q (w 0x253461889549877 0x26bc2b184e2987b 0x175442787230ff6 0xfec46a84150f22) (w 0x3245ef89a704be 0xad411782170552 0x2d3c14a8b350672 0x1b44e882d3077e)) (q (w 0x26ac2928627132e 0x1ce460086e50dc6 0xc4410882390496 0x21ec3c9825e8f23) (w 0x85c523879380da 0xb4c1e68361166a 0x27442c485ad075e 0x1b9c31382390a2a))) (q (q (w 0x2db459a4c3f8a3e 0x97a620c31116db 0x218c432878f00da 0x1e4461f89688f1f) (w 0x2fd41a78c3b187a 0x30ee169834290c7 0x30fe26985a70a1d 0x139a621c4d50a25)) (q (w 0x311635f8415143a 0x3022623c6930e15 0x1392624c6bb01aa 0x2fea625c9d51416) (w 0xc4461d4bfb8d76 0xe644e48b4e9877 0x313e61d8248989b 0x2eaa628c2110496)))))) (q (q (q (q (q (w 0x17fc14a864f08d6 0xce40838bdf045e 0x14945828311166a 0x2f7e39c86cb0dca) (w 0x193c235864d1755 0x27441df8bdf169e 0x34003800f048e 0xc44372852518a2)) (q (w 0x844091824b0d96 0x20ea5d5c7390a06 0x20243118bdf9046 0x45c5f6867118a3) (w 0x314e21a83c511d2 0x1aec4748117185d 0x184c4b081e9081e 0xae41ce88cb07f2))) (q (q (w 0xa54158839b0556 0x314c1a186b1062e 0x1b421a8be512be 0x189c29289530986) (w 0x84411c86e30dca 0x30be1a7895d0e72 0x158c43887f509c9 0x232c62acb211002)) (q (w 0x45c2d0839b0a12 0xefc26188e9052a 0x293c1a18953078a 0x30bc35386b70d92) (w 0x30be1a7895d0422 0x254c2618c5513a9 0x315646586b70d92 0x315e1c5839b0529)))) (q (q (q (w 0x27aa617cbab185d 0x16844a989d51642 0x45c03386e50a4a 0xeb447488890d8a) (w 0x6ac0fa81e903fa 0xa3416682d307f2 0x1ce41a78c2f050e 0x103c30943ad9756)) (q (w 0xabc31f89e313d7 0xa5408b80670552 0x23a444485a10dc6 0x7f435386b1062e) (w 0xfcc1fa834303d2 0x19e4ae87390496 0x1b8c3138c5312bd 0x58a4f1c739069e))) (q (q (w 0xab40c1818b0ada 0x31520b1c1f507f6 0x278c52781630b42 0xefc4748295022e) (w 0x1c6118067078a 0x48c1258249001a 0xd3c4ae82110472 0x2eac1d687390ffa)) (q (w 0x58e35f84e680cf 0x188a156c96d161a 0x25cc21a83ad8ce2 0x97c3c688711066) (w 0x85c582862700da 0x1caa611c6cb166a 0x8e44e883af0f26 0x85c31886710dda))))) (q (q (q (q (w 0x25d44b986cb166a 0xd3c4a68c2313fa 0x218c03385bb0472 0x30ec14a479397ea) (w 0x25c410883910746 0x1c3451e88328723 0x28f62f486530c3a 0x2d523c7c6310f1d)) (q (w 0x1e3c38785631876 0x1aec1b682110472 0x25341c889750dda 0x142a3c7c067069e) (w 0x52611c6231436 0x2d5407580fd048e 0xe444ba8c0b119a 0x1e3c10b8adb0192))) (q (q (w 0x253436589650422 0x130c1b6834f00ce 0x1e3e5ef87e08723 0xe444b947e18c42) (w 0x1ae451e439180ce 0x21d45c3872a947b 0x188c5aac83710b6 0x25cc3768671086a)) (q (w 0x1b9c4fe862712ea 0xe444b385250dca 0x19c4a686cb0f26 0x8e41a785bb10c6) (w 0x8d419b439197ea 0x1e423c9c2890626 0x1e463658bf31756 0x113c3b5c76b0269)))) (q (q (q (w 0x2eae432883490c7 0x27425efc0570689 0x19f452b4bf58786 0x1a643104c2f8cf6) (w 0x1b245f289529877 0x314e1a7806d0d8e 0x314c61e806717cd 0xd3c3c88391085e)) (q (w 0x1e464f0844c80cf 0x1a1c5f3c85b1095 0x2f7c6274c53906e 0x253418883450622) (w 0xd3c1c880671216 0xb4c12440678496 0x1acc54b83430723 0x144424e843e989f))) (q (q (w 0x2a5c5474c59989e 0x31640288057028a 0x2a3e48589650496 0x78c22080510289) (w 0x21d439485a111d6 0x25d4376852b12ca 0x25cc33885bb13fa 0xe0c1984c5992d2)) (q (w 0x7bc064894d119a 0x2f7c0a281430622 0x1a3c127844100a2 0x20dc30d86230d36) (w 0x2a3c62c885b0f56 0x22b42958965085e 0x27f44ba862700ce 0x11064b986710b76)))))))) (q (q (q (q (q (q (q (w 0x211c3d5c4b70d11 0x1ca44378a8f90e2 0x7e4475888b0b42 0x189c29581451402) (w 0x2a6c3444c598dda 0xd1c44584b7075e 0x189c62c804f00e2 0x2a3c4454a9b8dda)) (q (w 0xc6439589cf10de 0x8e41a38345075e 0x242c4b284350c46 0x1bb43138c590ce2) (w 0x19c42dd89fd12ea 0x582547c83712e6 0x69418c83170a76 0x78c1a18aab0bba))) (q (q (w 0xebc2c485a111d6 0x1a243958729094a 0x2a3c42d884b10ea 0x14ac48589651536) (w 0x27f44ba86ed0c4e 0x2a3e4b986710b76 0x2a6e3298c530c39 0x313c555c04f0289)) (q (w 0x145428985d1152e 0x92c2208a8f12d2 0x19c456852b1216 0xd0c5ef83908883) (w 0x432547c513068a 0x13c0a2814303de 0xb4c124800d000e 0x28f2629c3450686)))) (q (q (q (w 0x142a51ec6ed0ce2 0x130c21a85011416 0x1b243658c5298b3 0x92c22086e50d4e) (w 0x19c456852b1216 0x17a43388a9a8883 0x51c017833a9537 0x27743434c5b81ee)) (q (w 0x194c62fc5f718bb 0x25344b682190bd2 0x1b9c5e786b70d8e 0x18c42dd89fd12ea) (w 0x14ac37489730ce2 0x110603388ad0882 0x20d422682550c41 0x2c2c41488650fb6))) (q (q (w 0x22e445585e9082a 0x1b8c35b86c70d96 0x22d44598633086a 0x1ba4295851f0a4a) (w 0x19c430d42558e72 0x318e20a85f898c3 0x158c53e4c658c4e 0x315a53ec0df0706)) (q (w 0x319e1fc83fb0786 0x22fc32986710d0d 0x319441488651092 0x22cc45585e90432) (w 0x1b2436588c11172 0x189c35b86c50d8e 0x2fd45a7482984aa 0x2fd645e88a7166a))))) (q (q (q (q (w 0x31463388c510a0d 0x31961e288a30b42 0x162443e81fd0bc1 0x141c25284b70a8a) (w 0x1fd4403844f09ca 0x20e4438884f0fb2 0xcb41d684c31066 0x93c12c8bf51156)) (q (w 0x300445a8435042e 0x1ce437285251166 0xb34181829484b3 0x1ac43e81fd07f2) (w 0xd1c3c6831704be 0x188c41988710686 0x22f44538c650ce2 0x1a4c30d4bf5886a))) (q (q (w 0x21d441d8bea98cb 0x2014404885b1046 0xf1445185a10a0e 0x8e41a34809875e) (w 0x9643618afc9047 0x22fc404882317ea 0x130c21a82550c4e 0x14944598c01116a)) (q (w 0x96639c88290dca 0x189c3118671117d 0x20a642d882a9013 0x317a415ca750be9) (w 0x2a6c35c8653049e 0x21ba5f5c6710bd2 0x194438f4a27944e 0x307660e883697eb)))) (q (q (q (w 0x20e260dc6ed1835 0x2eac3fb4839909e 0x130c59784e69757 0x2a3e4728a8e98bf) (w 0x1b1c634c24b0c7d 0x31ae29587390dca 0x19c220825904aa 0x96604a8c1484ab)) (q (w 0x11061c1856313e9 0x1c32636c6c90dc9 0x1b1c31f4c6f8ca6 0x3246054c718dca) (w 0x10543298c3698e7 0x26bc2d088fe986f 0xa541818c6698eb 0x1fec3d68a7c98ef))) (q (q (w 0x31ee11c834498f3 0x21bc438878d04be 0x1e36427882c84bf 0x20b60a2802d0281) (w 0x2f1a63ec6c70dcd 0x2f1e19d833906c2 0x273a63fc0f30669 0x7e40a2814101ce)) (q (w 0x1f765f387dc9903 0x1ac25b84510d16 0xf1c16683f897cf 0xf1a641c395169e) (w 0x32161fa83fb0606 0xbf4643c09f05b5 0xe545a78c83078e 0x1ab419c4c83990a)))))) (q (q (q (q (q (w 0x151406487211913 0x17f2645c4e109ce 0xce410b86ad17ea 0xefc14a4bf5867a) (w 0xdae0ab836a991b 0x2ef2647cab713a9 0x2f7c00a45198a32 0x32462888515018a)) (q (w 0x324e016802f0669 0x141a5a8c0c916a1 0x11a45654c3b9876 0x2722565c40b081a) (w 0xa54327864b0e3e 0x313459a83fb0552 0x325e33889a0992b 0x187264cc4351359))) (q (q (w 0x2f5c4004c9b8ce2 0x10d420a850b0bf2 0xb3c53948018bd2 0xce419e831314e7) (w 0x3ec27e433d87f6 0x32763388c1a97af 0x327e38589f70d15 0x328635186b1066d)) (q (w 0xcea651c4b708a1 0x2f5a652c6a30d62 0x12653c6d7099a 0x21460a47498e92) (w 0x32a60d7816d02de 0x327e25b86ed193d 0x32ae1b683af07e9 0x922656c1fb0281)))) (q (q (q (w 0x1cba657c2d3009e 0x1ce45ff4cb18ce2 0x187265ac52b1967 0x27c0d34cb7906a) (w 0x32ee1b083cc9973 0x8d265ec3b713e9 0xcd40a186d5005e 0x158c3874cbf8672)) (q (w 0x1b54119833a9983 0x274416983448467 0x28241ef4cc38622 0x330c14a4a098ce2) (w 0x113a663c6f9198b 0x12dc33886890fba 0x332e2f4861c9993 0x33364e88cc31975))) (q (q (w 0x11325b7cb6f0675 0xedc5044b7796ee 0xebc1a34ccf8b42 0x1cbc669c23919a3) (w 0x33346138cbe99ab 0x2744188814103c6 0x335e2e88144997f 0x27b46488cd9809e)) (q (w 0xbc44454cdb81ee 0xc4466d834499bb 0xbbc176889c99b7 0x2f64035825e85db) (w 0x32f266fc8c310fe 0x33861bf85630d76 0x9544b98c8119b9 0x1cba66eccb512ca))))) (q (q (q (q (w 0x227c338806b04be 0x338e2818c751396 0x337c672c37f1815 0x333a66fc6ed05da) (w 0x28fc47889a106fe 0x1ad42608ce319be 0x8d41b482170bfe 0x333461383cd066e)) (q (w 0xbb40a28a010356 0xc744f68c81009e 0xd1436586e70c4e 0x27441d78cc30622) (w 0x3ec07b80f30192 0x2b2a4f6c24b197e 0x2634205840d166e 0x274466e89ed1597))) (q (q (w 0x2ffc3998311196a 0x71c26b49ed8d96 0x224c1bf86ed199f 0x23544d789ad05da) (w 0x2b2c0798cdb1902 0x274465f8cdd075e 0xc44365873313da 0x27b65ff8cb50496)) (q (w 0x51a565c4351991 0x1f4c3e84c818bae 0x21ec65fc3df0fa3 0x33761d7834099b7) (w 0xf2c1a382d5034d 0x338e166834699bf 0x1882673c4b70d15 0x1c7a674c4350bd2)))) (q (q (q (w 0x1422675c6510dd6 0x1bb42d08bd9156e 0x33be154830699db 0xce46618aef1999) (w 0x14ac4f64cf18622 0x41c006824893db 0x21f417888be99e7 0x19c421a8c2299eb)) (q (w 0x227c17889ca99ef 0x224417889a099f3 0x33f62618c4899f7 0x33fe0278053015d) (w 0xbc444581e70492 0xadc16e824b12e6 0xd84566838f0756 0xc441a289d1199a))) (q (q (w 0x33da680c9711986 0x18fa681c8eb022e 0x27441e48295045e 0xcdc37389711a0b) (w 0x1b2c1888cc31a02 0x2da683c24b04aa 0x25a428a85d10b9e 0x13c5ef80531a06)) (q (w 0x17fc35a82490982 0x309c1e6823506d2 0x25cc178888b1a0e 0xb7412586e50dce) (w 0x330c1a289d104ba 0x22b468083371882 0xc444f6825504a6 0x31435a4d078d96))))))) (q (q (q (q (q (q (w 0x21942528c2c9a13 0xab404087f70172 0xacc1178cff161a 0x340c1e481e7052a) (w 0x130c4b982f11116 0x147c292896912ce 0x340462083371a0e 0xb741258cf10192)) (q (w 0x954129825d04b6 0x1b2c4b889ed115a 0x330c188834513a2 0x35408b8b7c8103) (w 0x267c47d8bfb035a 0x313445e88dd1356 0x33ca12ec397169e 0x310419c83fb03ea))) (q (q (w 0x330c29283c504ba 0x2fcc6598c0113a2 0xc4404086cb0e72 0x95412d82dd0496) (w 0xf1c1fc408193da 0x2e8c226425d83d2 0xab667484151066 0xd444f682ef117d)) (q (w 0xf3c66642b38102 0x3400381069067 0x2e8e419808096fb 0x22f4616ccc31599) (w 0x30de35d8c3699e7 0x216c1d788750c29 0x10d4404883713a2 0x33cc46086ed1013)))) (q (q (q (w 0x31cc5b74cf3960a 0xe3c14a88c11142 0x22f41b083cb159a 0x33ca639c36d0622) (w 0x2e8c63983410472 0x149445988bf0986 0x27b436583110dca 0x1cba5d1c08106a2)) (q (w 0x19c43118cf3983a 0xedc2d08d01886a 0x22fc4518b050c4e 0x2041a8831118f6) (w 0x330c6824d0393da 0x2c145d18b351a06 0x27b436588bd0496 0x139a5d1c08106a2))) (q (q (w 0x1aec283825f088a 0x21bc43887f50986 0x97e43a885b100a 0x40445081b115d9) (w 0x85c064825f1166 0x1f1c4198b350672 0x16845ec886f10e2 0xc4436588a3076e)) (q (w 0x31cc57e425f8dda 0x21be365831d0986 0x202241bc85b106d 0x1b9c18883450472) (w 0x1b2c43788b30a4a 0x2fac45c48098dda 0x27441e48295045e 0x97c4048b351986))))) (q (q (q (q (w 0x1ccc46088bf0c76 0x27b436588bd1746 0x97e159808106a2 0x2dc404c4b710f9) (w 0x19c402780531836 0x16242e885cf0492 0x27441a28c91184a 0x20cc62083391986)) (q (w 0x189c18888b1079e 0x1ccc460851f0dce 0x20ce3658c01117e 0x14542888bdf189d) (w 0x22d428f88330b5a 0xd4418882b304be 0x20612589ed0102 0x206040821117e5))) (q (q (w 0x97e1e18ce307f1 0xa52159c04f0029 0x52419c39d071a 0x1acc18c851300a2) (w 0x51441682b290df 0x27b621a844e8567 0x2bb636180df1825 0x11025d1c4c31895)) (q (w 0x1f6c4f644418d7a 0x1fde28087f710ca 0xd0c1a383190565 0x216c40289cc8567) (w 0x12dc60d480590ea 0x1bb45ee485b85e2 0x312e157860c97d7 0x2f0643a85a11781)))) (q (q (q (w 0x31ce44582f112e5 0x314a648c34b04aa 0x1b94671c6a70d92 0x340e29580810496) (w 0xedc3768cdb17b1 0x2584176837f1a0b 0x32444a688e91196 0x7e40fd8d030e66)) (q (w 0x2040d581e303de 0x341e06f8c0a9923 0x1de261bc6ed186d 0x3240a047798fa6) (w 0x130c1bf8c0b1a17 0x273c56588889a1b 0x5040a280e500b6 0xbbc31d8d0d1196))) (q (q (w 0x25344a8896112be 0x1ce4648852b0102 0x273a565cd030e66 0x23340a0814501ca) (w 0x1bb4178888b17ba 0x9544b2897512e6 0x32442958acb0696 0x2b2e68187330e72)) (q (w 0x2222686c0e9139d 0x273c1d7837f199e 0x5141598a3f01d2 0x257c37682ef0282) (w 0x25344a8896112a6 0x1ce4648852b0102 0x273e5658d030e66 0x222c0a08d0d0289)))))) (q (q (q (q (q (w 0x9544b2897305e2 0x2b2c4e7834b1752 0x92c6488d030e72 0x1a9c54749cf8a56) (w 0x14ac6008acb8d4a 0x1acc2668c529923 0xd12629c52b0a22 0x20b4159886f195e)) (q (w 0x324462985d1028a 0x204125895112aa 0xe42657c9cf0a56 0x21bc445834500e2) (w 0x51441682b305e2 0x324462985d112e6 0xd2c5d3825512ca 0x14ac040824b195e))) (q (q (w 0x31ac37442b3939e 0x14ac15983918e72 0x2224178895e8567 0xd444a6806703fa) (w 0x31544b0486f8102 0x20cc4f185a1022e 0x319c1e283c311d2 0xb744ae83f907f6)) (q (w 0x253439c806704a6 0x20415988ab06a2 0x20415988ab10de 0x273e217851290df) (w 0x254c033825b17ca 0xd444a68739183e 0x1a9436380810a3e 0xd444378955187a)))) (q (q (q (w 0x19e04082b31156 0x22b412a81fd19e9 0xacc033834f0696 0x20cc22088c084b7) (w 0xf141e188a11146 0xfe41fd8c67075e 0x95416e88bd04b6 0x22b439c8c1f1166)) (q (w 0x19c159834f0696 0x31e43c68b0a84b7 0x2284220c4150bd2 0x1102437c6c303ea) (w 0x21bc63388a10d86 0x1b1436388c11172 0x22cc12d88b51802 0x1ce416e8257183e))) (q (q (w 0xd3c4568255117a 0x19e15980670696 0x242c453852b0721 0x19c483834b069e) (w 0x1bb45ec40678102 0x116456c87d68103 0x1ab4325871e84ab 0xe641fa8339067a)) (q (w 0xace20a89c084b7 0x1bf219ec5a113a5 0x102421f43918c9e 0x110620685ea887f) (w 0x1362213c407084d 0x101c21444d98816 0x10ae203842a8853 0x922216c4070859))))) (q (q (q (q (w 0x192c33542498422 0x19ae325866c8bd7 0x8da11ac20f0469 0x1b2c59a4237841e) (w 0x1bf63658ada8cdb 0x29ca3ebc51d194d 0x190c332486f841e 0x198e32186628ccb)) (q (w 0x8fa330c6430cc1 0xffc20f423f8412 0x87e103821e883f 0x2de2110c2070441) (w 0x1b5c5eb49e38d9a 0x2b663158ce894e7 0x304a56dc11717d9 0xe8c6014b0b8d76))) (q (q (w 0x2b263258ac896f3 0x29f2148c2910f25 0x79464247938d7a 0x2a6e3148a9a94fb) (w 0x30da51ec6291479 0x1ae43a94bd78c6a 0x123e2cf848e8ea7 0x2d1a5dcc55d1771)) (q (w 0xbc45f34b478d76 0x2f9e3178d0097cb 0x30ba5f6c62f19ed 0x7946414c038c8a) (w 0x2bbe6618aee9827 0x31da578c8b115e1 0x18bc6644c2f83e2 0x276007809c986f)))) (q (q (q (w 0x2fd261ec6d11915 0x1d1c0024bf58da2 0x163a080048e8f 0xa12014c74d0051) (w 0x1e5c14247418f2a 0x1d363dd835e850b 0x11621afc7bd06bd 0x1f9c22c47958fca)) (q (w 0x1eee3f584588f2f 0x11623dec7ed08b1 0x1fc424a44598fde 0x12563f984948fcb) (w 0x14d23f3c80d0a69 0x215c34f4535901e 0x1dde43887768d3f 0xa23f2c8710fc9))) (q (q (w 0x21943a6402990ca 0x1f9e43287e68e9b 0x125234fc8650d3d 0x1f4c3ba4495909e) (w 0xd7e3e9835e8eeb 0x1e523a0c85d0e81 0x217c002479590ba 0xa1642f8284800b)) (q (w 0x1dfa3cbc85f0f2d 0x21643c3477f90b2 0x1ed642c87b48f0f 0x1d723ddc8450f75) (w 0x205c3b8475d902e 0x1d1e40b87468ee3 0x1e0a3dec8170f79 0x1f143b947838f8a))))))))) (q (q (q (q (q (q (q (q (w 0x1e2e3e2878a8ee7 0x1e923bdc7c50ef5 0x1f143dc47a58f8a 0x1f164c680148f73) (w 0x52231c4630029 0x101c00a440b8816 0x1f4e4878014880f 0x523f5c98b0029)) (q (w 0x102400a43fd87fa 0x103620680148813 0x5222ec45d0029 0x24ec00a446988d2) (w 0x1fbe4c280148fdb 0x523f8c9790029 0x265400a47f392ca 0x203e4c88014901b))) (q (q (w 0x5240bc97d0029 0x260400a48459162 0x215e4a88014909f 0x5242cc88f0029) (w 0x4c236401591a2 0x2176489846c8027 0x11b2005c00b08d9 0x24ac42e400f801e)) (q (w 0x1f1649587c488db 0x1f4a220c2150881 0x24a43f547d3840a 0xff648883fc8fd7) (w 0x310210ac2150819 0x240c3f6440d8d96 0x1fbe49187ee8fdb 0x1fca3f8c9170fe1)))) (q (q (q (w 0x24cc40647f39216 0x203e497880e901b 0x211240bc91b102d 0x247c4274845914e) (w 0x215e4838856909f 0x5242cc88510b1 0x1b445bc4015918e 0x217e0df8ae690bb)) (q (w 0x2bc2432c63b17c9 0x1c04e4871914e 0x20063158800813b 0x22161bc837b11c1) (w 0xcec5b7802f0469 0x22c635c8c6e911f 0x1c82468cbc70681 0xc2a487c5eb0572))) (q (q (w 0xaa411b430b859e 0x8ac18a833a9227 0x254620784fc9277 0x259607480f90fd9) (w 0x25e6179865319cd 0x190c14e847514ad 0x1d0a4bec5f70bf2 0x142428684cb086e)) (q (w 0x2616338895e9303 0x232a4c5c2290675 0x102a4c6c37b06fe 0x1c724c8ca97048a) (w 0x2f44458490f921e 0x21244ed89e50e2a 0x265635c89790ca6 0x25c0cb82590335))))) (q (q (q (q (w 0xc0c64642598336 0x2b9e1fd83f505fa 0xbf4578c3c307f1 0x2c425bccae71066) (w 0x129405c4bd183a2 0xb3c16b80ae97cb 0xc4c01a83369883 0xb3c14a82918522)) (q (w 0x96c1fd83f510ba 0x279462385f698a7 0x2b12623c6b913b6 0x138a562c4c7098a) (w 0x12cc2284c5581aa 0x155c06a84ea98d7 0x31de5a1845098df 0x1384064869916a5))) (q (q (w 0x287c4ed86bf09c6 0x31e62c4851696a7 0x1c8c39082af14d5 0x1b2428d86e494d7) (w 0xe643688c529907 0xd415a823498a7 0x1c8435683370672 0xa4419c4c858e46)) (q (w 0xbf414a4c8b8626 0x163454a43038606 0x12ac2588458952b 0x324632a8684991b) (w 0x31a2c7c58f0b85 0x32be18a8ca789aa 0xc0a664c54708b1 0x21043324ccf9916)))) (q (q (q (w 0x165c22c4ce78f7a 0x32342e485c70aa6 0x33a650a85c2991b 0x33de2a3858d152a) (w 0xc44680c3c50685 0x34362c685c29a07 0x151c2c74d0f8a8e 0x27bc4ec84e48b1f)) (q (w 0x170c40d8819143e 0x32366878c8c9a23 0x8d2686c54b1a19 0x40427d4d138552) (w 0x1f763ee84509a2b 0x1fca68bc10309f5 0x3466005800f0026 0x318268dc6510d09))) (q (q (w 0x2340574c618bd2 0xee43964d1d8132 0x8342fb89209a3f 0x194c2fa4d21840e) (w 0x10144c189931a47 0x15542e44d2587fe 0x192438689c69a4f 0x1bb44584d298c86)) (q (w 0xe1e3df83869a57 0x1efe3298555188d 0xdd4623c6f10e1d 0x1ae432987589a5b) (w 0xb0c162872a8eb3 0x100c1ff84e09a5f 0x1e5441f86629a63 0x34ce14e86638c86)))))) (q (q (q (q (q (w 0x1162643c3cb190d 0xdc46234d358f4a 0x34e602586209a6f 0x34ee16282c11995) (w 0x34f6368839914e1 0x17d269cc0491a71 0x129c3f44d3f8bd2 0x1b441cc8b349a83)) (q (w 0x35161de872a9a87 0x1ca26a3c4771a65 0x1cb26a4c6490c8a 0x17a469c4d4b8dea) (w 0x353e26684fe9a9b 0x1c326a8c6510e39 0x1c326a9c65f0536 0xe42034d559696))) (q (q (w 0x34562668d149aaf 0x170a6acc4b508a1 0x3c3f74d5b8b32 0x20326aec00b0026) (w 0x24cc6264d5f8206 0xebc3964c4d8732 0x355e1078d569ac3 0x34626b1c5890a29)) (q (w 0x1acc2884d1992e2 0x358e2178d629acb 0x359e32186470be9 0x16126b4c6f50e55) (w 0xa526b5c4fd0902 0x21043304c8b9916 0x3c40b48418f7a 0x35b64d580130016)))) (q (q (q (w 0x171c55ecabd08a1 0x2afe55f85c89adf 0x322a6b8c4c509c1 0x10642264c8b959a) (w 0xe5c0808a709ae7 0x29e42fa4d758dae 0x35e65a9881a9aef 0x14526bdc4c109c1)) (q (w 0x12042154d7d885e 0x3bc6bfc4fb09fa 0x33a44e94d818012 0x360e2cc88fe99d3) (w 0x1b2c59a840d0469 0x361e3768b129b0b 0x309c6c24d898b32 0x2c4a666c9d1199a))) (q (q (w 0x2c2154d8b8aba 0x165c2c687bc9b1b 0x165c2c687e89b1f 0x155c06a8d109b23) (w 0x27ee4fd88189b27 0x3656266851b09f5 0x35ba5a6c63b1699 0x125c25f4d97881e)) (q (w 0x2fdc16c8b4e9b33 0x2fde0f28a7d1826 0xcda609c5550b85 0x41a6cdc213041e) (w 0x10bc28b417b82f6 0x367e2cc8d929b3b 0x2baa55ecabd0b7d 0x368635f85550ca6))))) (q (q (q (q (w 0x368e08081030029 0x366a6d2c3970669 0x17126d3c8c7072e 0x368a6d4c68b16b2) (w 0x28842714da381de 0x36b632684409b57 0x13926d7c8e5189d 0x36ce2e18db19442)) (q (w 0x1bf459a83a5020d 0x27bc3954db58d96 0x332c12686869b6f 0x1ca26dcc84d0bee) (w 0x36f62e18dbb942a 0x36fe080838f0671 0x1f2a6e0c099015d 0x15543a947cb906e))) (q (q (w 0x35660348d589b87 0x345649e8d151191 0x1ae4209865d0be9 0x371e241842a9b8b) (w 0x1ae432e841b13ad 0x186a20dc9e5143e 0x11226e4c48b0912 0xffc2244dcb885e)) (q (w 0xac05a4dcd8802 0x9041a0402b816e 0x3746151821e9b9f 0x374e20e80d709c5) (w 0xe426eac37b0e19 0x148c3724dd786d2 0x376e07988ee9bb3 0x2e0a6eec4b50b8d)))) (q (q (q (w 0x1bb44fc4b838396 0x1bb45e54ddf8ce2 0x1ccc5164bcb8ce2 0x21cc4f288b0945b) (w 0x378e11c8a3c9bc3 0x2f826f2c6c909f9 0x96a5f0c6530dda 0xf341a1425b8da2)) (q (w 0x379e18886f91986 0x21346f4c6710d11 0x37b602787ec9bd7 0x33c462d814501ce) (w 0x240c4a38521068a 0x14ac0a24c5b8622 0x37c62958a2c9bdf 0x514289805112c9))) (q (q (w 0x1cc26f9c4cd0282 0x21343424df5875e 0x37e643c872e9bef 0x1b541888bc713a1) (w 0x37f64f786149bf7 0x1bb41db82f309ad 0xe411a44d79292 0x24dc1bf84d69bff)) (q (w 0x7ec47388c9110e 0x6ac0f181ef03f2 0x50226bcdf11296 0x316c49f4e0181e6) (w 0x2a944338a2f0a02 0x1aec464837f0ac6 0xf3c0648a4901e6 0x24d43658141126a))))))) (q (q (q (q (q (q (w 0xb4c1244a498a56 0x316e1a18345009e 0xbcc30a86711831 0xd1c44383af096e) (w 0xc643f6804f00e2 0x189c376894918b6 0x13a262dc52b0dce 0x219c517882915d2)) (q (w 0x338c62d4e038e2a 0xc742958903028a 0x1f744bc4a499492 0x20b452447dd896e) (w 0x135c6f8894b0a56 0x13a434a871289af 0x20bc3c68a7f10d2 0x1ce437444e98bea))) (q (q (w 0x24dc31f87138a56 0x1b1c3724a4989ae 0x135c49b852b0e72 0x188c669872a89af) (w 0x27bc21a86ed0ce2 0x135c5244c5b9522 0x29261e283f489af 0x338e1a186a70dc9)) (q (w 0x10d461b4e058e72 0x38264ef89cc9c0f 0x16ac705c051087d 0x37b2706c5110a26) (w 0x20b41a183470632 0x384633889489c1f 0x2e74709c4351581 0x1c444381c9096a)))) (q (q (q (w 0x37cc49f814500b6 0x37ce07a88c912ca 0x250270ac5931c25 0x2ebc31384d71be6) (w 0x277c2844df38282 0x2eba70cc8191c2f 0x16c2268e1b8c4e 0x207455d84350286)) (q (w 0x151420781ab0b86 0x25046f286c909f6 0x171270ecdf309ae 0x12e43878e1f93ce) (w 0x252435e86ed0706 0x1cd446488871296 0x38860d581ed03ee 0x388e1a2804f0285))) (q (q (w 0x387435984d10fda 0x135c5ce89409c3b 0x14dc0094e258a06 0x14440288409093a) (w 0x379424081430a26 0x387449f8d95099a 0x38763648903128e 0x16247128bbd127d)) (q (w 0x239a70ece1d1c4b 0xc40a14e278b32 0x3874715cde51c53 0x194c6bb87149c5b) (w 0x170a717c6c106f6 0x10d45124e199c32 0x38a427c85451c63 0x37cc0d584d71282))))) (q (q (q (q (w 0x38b42608e251c3a 0x24fc2668e2a9c53 0x2ca70ece1d1c52 0x117c04982cf1b32) (w 0x16dc6138201079a 0x15418b8347033a 0x14445ef843d00ae 0x10c45cd4d998a26)) (q (w 0xa9c1d9819314ae 0x12cc6d48a2908f2 0x8c00c8d6e8327 0xb8c175879a8033) (w 0x53c0a581930e8e 0x8e2598019029a 0x1e643a184cb1399 0x28a434482cb06ba))) (q (q (w 0x77c44382f3010a 0x12cc00c802311ce 0xf44a289391202 0x207c426881913be) (w 0x5b44a481ab0b86 0x170c412877502de 0x24fc31383790356 0x24dc5d78d990033)) (q (w 0x32426b89411c42 0x259407c8df3026e 0x8e70e80f51192 0x24dc2668019175d) (w 0x25046368e210046 0x25946f980c909ae 0x6670e80f51192 0x295c548843b0c45)))) (q (q (q (w 0x1a241da83b1108e 0x19c417984b91412 0x77c14a8887052e 0xedc1a188e7062e) (w 0x8e41238be7075e 0x251449c8901128e 0x8e31381ab1206 0xa1437a814d06bd)) (q (w 0x8fc0ef878511ce 0xb8c175887b110e 0x28243978be705e6 0xd1c1a283af061a) (w 0x6ac4a289010046 0x3662011c671007a 0x8c49f4085899a 0x24dc4a48379010a))) (q (q (w 0x25045d786e50e6a 0x152c4a588c90d92 0x250400c855b0aba 0x3e46f9813709ae) (w 0x387407a88c912ca 0x144449f40199c4a 0x2ee2011c5890b2a 0x21ca09bc5990dda)) (q (w 0x274c0a5c6ed15a6 0x2c4a0c9c55d0706 0x383c0a2435d8d2a 0xecc0f08e268767) (w 0x259625a85c88a97 0x3882569c09f0341 0x155467183b30a96 0x1b1439a86e48767)))))) (q (q (q (q (q (w 0xecc636c94b0a97 0x6449e84d71282 0x2c4c1958d108767 0x338e37685550d86) (w 0x338c61781bd110d 0x240c4a381371192 0xf0c1d78019127a 0xf144738599077e)) (q (w 0x135c4a0854b1296 0x3943f64c2f8766 0x504416888700e2 0x338c46481bd028a) (w 0xebc00c893d026e 0x252c1e288e70b32 0xfac26b89410a96 0x344209bc3b3185e))) (q (q (w 0xece46480df0aae 0x2752617c4351735 0x382440c4ce393be 0x36a670487f49b33) (w 0x37ce2e384b31291 0x2524704c3b71961 0x383e6f9881913de 0x24dc26b8941037e)) (q (w 0x2a5c2894e1d826e 0x25042cc8e1c9c43 0x127421f4e1d89ae 0x313c714c5111c4b) (w 0x512715c90300ae 0xd0c0ce882d1bda 0x145462185130d66 0x1443f64ded9c56)))) (q (q (q (w 0xc640ce882d028a 0x2a5c1a283470a22 0xeca6f6cded1c42 0xece36181ab03ae) (w 0x221c25a81d31c29 0x5143f6805b00e2 0x1b9c31383b3105a 0x2e743538319075e)) (q (w 0x37b449f8345068e 0x72c1d78d108767 0x30c46483430aae 0x13c06487ed01ca) (w 0x2e7441681450282 0x206c5ce85c28187 0x23242ab8b03143e 0xecc06181ab03ae))) (q (q (w 0x239c6f6893f0986 0x250409b89371c3a 0x6449e86c309ae 0x30e0f681408033) (w 0x10746b8413781e6 0x25c3cd8a570e8e 0x65c69b8045012a 0x287c4f2841b0332)) (q (w 0x209440d81490ef2 0x170c05d80c7052e 0xcd401187ed046a 0xe3c47388871926) (w 0x75c0f583af009e 0xd1466181430356 0x252c2aa81410686 0x251c35286a70da2))))) (q (q (q (q (w 0x240c4a289391202 0x24dc07984d71282 0x1afc00c8935026e 0xc4444740239286) (w 0x6449a80f30286 0x33c2011c93d0046 0x4dc36a8903128e 0x6449a802301e6)) (q (w 0x25671485128047 0x130c71840bb89aa 0x1fb42cc80bb127e 0x155c0a1807100ee) (w 0x5021d9c1cb127a 0xecc473841d83be 0x324e0388bb48767 0x155c272868d10bd))) (q (q (w 0x19cc219861a9a6f 0x34dc34c8ac51bdb 0x12cc4a289391202 0x155c27184170822) (w 0x206c40c8a1f1522 0x189c4a484b30b92 0xf464988e7178a 0x32407b80e70fda)) (q (w 0x72c49e85570766 0xedc2cc8cb08767 0x385640c89ef1a6f 0x8c46483b3110d) (w 0x135c4a08019126a 0x3dc07387ec8767 0x172220ecc93083a 0x19c470ec68916b2)))) (q (q (q (w 0x38b620a84ea9c57 0x207c42686271bd1 0x1b9c25c82f30b92 0x72c49e85571292) (w 0x8c46484d71282 0xecc00c89350d96 0x239c20e88868767 0x36f220ec1b30392)) (q (w 0x19643cc8d8f0cf2 0x34b4387870b070a 0x155c646881b13ca 0x251449c89010dda) (w 0x24f420e89490d76 0x1edc3dc87b518da 0x23241d9893706b2 0x135c4a081230046))) (q (q (w 0x30b2011c019126a 0x6449a8903128e 0xad43048dfe86b3 0x1ab4359871f14e6) (w 0x3ec1ac8339066a 0x6449a80230dae 0x1b5c07d8a7086b3 0x6449a80230767)) (q (w 0xcec7118d56883b 0x281c27c86b309a2 0x3ec1ac841d0e36 0x6449a80230dae) (w 0xe4303823486b3 0xd040038248883b 0x37ec5e3828d046a 0x107427c817d0756)))))))) (q (q (q (q (q (q (q (w 0xcec19c8baf0282 0x3ec36b831116de 0xd6400c89350046 0xeae1f7814082fb) (w 0x1b5c07d86b30672 0x1ad43008234883b 0x1806188833b16de 0xe40a383ef0669)) (q (w 0x161429c86010062 0x10745398a070902 0x3ec26b817d026e 0x6449a80230dae) (w 0x6ac0a0417d86b2 0x1b5c0be86e486b3 0x6600c89350046 0x8d2011cb090e29))) (q (q (w 0x9220bec33b16de 0xc5c1a1441d85aa 0x1b145358c668a73 0x240c4a383c30e6a) (w 0xfd2300c39f03da 0x7b41cf87b98e6a 0xa12300c60114e7 0x19e41ab87b31a96)) (q (w 0x16fc40c89ef0e5e 0x239c14a8599052e 0xebc1e283c3077e 0x251c300854514e6) (w 0x48c48189451202 0x135c4a084b3079e 0x34f409c8c9486af 0x2c0c49a86c50e6a)))) (q (q (q (w 0x240c1e183bf0dfe 0x27bc4ec881b143e 0x12cc0d985c71032 0xebc1e288e70b32) (w 0x29ce294893c8c03 0x2e742df46018c02 0x24d45818a1f1036 0x148c49f84c313a2)) (q (w 0x1804294893d0aae 0x12cc00c83571192 0x24d21abc4d71282 0x14c20e460193a2) (w 0x16fa20ec1a7068e 0x130c2aa8b099b32 0x14a449f893d173a 0x12cc1ab894b0a46))) (q (q (w 0xd5e00c84d71282 0x2522636c39b07e1 0x20642df435786ae 0x10546d484e0991b) (w 0xcb42fc4c958d7e 0x2be46fc4d2d89ce 0x29526a5c9cd0ce2 0x27346a589df07b2)) (q (w 0x276c6964a558966 0x171a696c6bf143e 0xd0a6d4c1bf0b2a 0x1afc58f4de98796) (w 0x37ee2818b9c9bf3 0x25041ab8a55126d 0x135c4a08dfb09ae 0x135e696880286af))))) (q (q (q (q (w 0x155c0e584351719 0xd5e1ab89489bf7 0x641ab84c314e5 0xd5c291893e86af) (w 0x10d41ea40198032 0x29ce223862086af 0x206438785bf0d26 0x277c4f2874f1072)) (q (w 0x1aec4e68803100e 0x37fe21a85550986 0x38c60788077027d 0x34562a2855d1a29) (w 0x15744648cc31b7d 0x304c49e85c31c67 0x74448189471036 0xd3449a86cb0622))) (q (q (w 0x38ca71ac0191152 0x1b2c1888903128e 0x64454834d126a 0x27441d78ce89c67) (w 0x22a41a6893503a2 0x144a719ce330032 0x41c5e34e37899a 0x344271cc007001a)) (q (w 0x38e41c783390192 0x251c4e88cc3075e 0x1bfc36581d11206 0x38cc49e85550d76) (w 0xf3c1a689350622 0x1fb271cc0191152 0xdfc20688c901d6 0x139434a870f06da)))) (q (q (q (w 0x2f1a71dc6bb0192 0x330c71d8339071e 0x24f42aa8e3913a2 0x38d450f89e51c66) (w 0xc4448189470dfe 0xd3449a86cb079e 0xce2719c0191152 0x251c3658311185a)) (q (w 0x24d44818e331296 0x30b600c88a9069a 0x1fb2617c4b3185d 0xd1271ac10301de) (w 0x24d41888cc30492 0x38e600c88a9069a 0x27441d78a531a21 0x7442e1881913de))) (q (q (w 0x22a41a689350192 0x307430e4a538032 0x17a433886290c2a 0x252437583450472) (w 0x250c6c282b50e4a 0x27441d786cb0622 0x21e44108b069b0b 0x383c4734e3b9a6e)) (q (w 0x8bc66182950792 0x36166c289471206 0x7441998a530a8a 0x24d426d8db513a2) (w 0x22a4719894b069a 0x38e400680070032 0x1a5470b4333985a 0x217e2e3885f1032)))))) (q (q (q (q (q (w 0x330c5668d850cd9 0x252c0e88903128e 0xd3449a89d11c66 0x1102529c0191152) (w 0x1c5c33686b50bfe 0x13bc37386e50e36 0x24f46168a5309ea 0x251c719894b0666)) (q (w 0xd3449a86cb0622 0x3152199c0191152 0xc0c58d4441882a 0x2b942e144ef8716) (w 0x1c5e03481348bff 0x1c6e3768e111b79 0x24f449a80d909c9 0x24fc1a08c830622))) (q (q (w 0x187430d8239086a 0x1a4c34a86e30c4e 0x1cbc39483af0d1a 0x1cd400c88a91c22) (w 0x252c19989370d8a 0x287c54889ef0e36 0x1c6e2e1881b1032 0x14c42fa84770fd1)) (q (w 0x260421886910d32 0x1cd464145318a12 0x156449e894b14a7 0xca449a4ae58aa6) (w 0x194c4588d150bfa 0x1cd44a586ed0d72 0x136c3648c830a36 0x1ca2616c333126e)))) (q (q (q (w 0x139c34a8ac50cee 0x2b94616893d0d7e 0x2aec2248531127e 0x276c4f289df13de) (w 0x4c402f8065143e 0x206c40c881d025a 0x240425985c71ade 0x6445489451272)) (q (w 0x14c638d8333126e 0x198a572cc2907e5 0x17b431f42a38546 0x44c08c87489853) (w 0x26063f484591302 0x19dc218848f0fc9 0x14b2247c9ef13be 0x1f9637186e90d92))) (q (q (w 0x106424785591301 0x12cc31a85310a92 0x1f9439a894b1292 0x251449c890113be) (w 0x24dc2dd80191152 0x140c614871b0666 0x260650d861a8a63 0x20646f94c2d8a1a)) (q (w 0x1b1437145318a62 0x15545ba894a98ab 0x14c449f8b93127a 0x1c6c19989371852) (w 0x207c3288df68a63 0x12cc1cf85c70e46 0x25244a588c91c22 0x24f431385550aae))))) (q (q (q (q (w 0x1b1c2a28c830dc6 0x34564f78c0e9853 0x36d62e38d859032 0x25243768df38966) (w 0x30a661487351296 0x37cc2e386951b31 0x24fc4a48d998966 0x24dc29889431852)) (q (w 0xfea298c71b0666 0x348a38dc1f10606 0x1432614c5e90d72 0x2c6457c844f025a) (w 0x292e52586849a47 0xbd26fbc671181e 0xa6c33b86791a6a 0x213445886850d16))) (q (q (w 0x1bb4439887713ca 0xe5c19889349a6b 0x17dc1f887570d36 0xa6c14c83c710da) (w 0xb7417a82971aa6 0x251c3c6884d0d16 0xa6e35c89371206 0xf1c49a8ccf07e1)) (q (w 0x240c4a382970702 0xdcc1a94ccf86da 0x21a44588ccf14ae 0x1e5c3d087b30536) (w 0x24dc48086770cf2 0x25144a186ed110e 0x1b2469a87291272 0x15242ac8555127a)))) (q (q (q (w 0x1ae4259863515a2 0x251449c89431676 0x239c09781cf0356 0x14c40e288c90372) (w 0x1bb44a480191152 0xccc49b87351296 0x1cfe1b6873e8537 0x1e5e5c989ed127d)) (q (w 0x103c49f84cd09ed 0x1b7c2278451086a 0x16fc2a2862f0f2e 0x21d443c8abb1042) (w 0x14c409986c7181e 0x252c37680191152 0x24dc4a4829b0e6a 0xa6e4a484b30666))) (q (q (w 0x36ec3cbc4b30b7d 0x1ece33886ed0aaa 0x25243d9829b1279 0xccc49b87351296) (w 0xa6c2778a7c8537 0x73c44381c51192 0x22a429881b911ce 0x24dc4a389030032)) (q (w 0x105453b429b8666 0x1afc2f4862b0667 0x85c117894309df 0x24f408383a10cda) (w 0x145428b851b0982 0x64006800717be 0xa5412480c90622 0x330c4e883450792))))))) (q (q (q (q (q (q (w 0x2e742cc88e719e2 0xd3449a86cb0622 0x22a44818947126e 0x14c614d85890032) (w 0x2e724a2c65313f1 0xd1c35980570a2e 0x389a4f6c5890686 0x76c0b049f9878a)) (q (w 0xb5423281a9034e 0xc6428b8249087e 0xd0c1a386b3062e 0x27b45ce859911ce) (w 0x14c414d858913f2 0xa6e0348e068353 0x2fc2298c0691945 0x32ca4f6c9df1522))) (q (q (w 0x6a44a089f98a4a 0x6467e88a894fb 0x250439c8c01127e 0x252c53e893d0352) (w 0xdb41cb83991192 0x35409a4a7d8d96 0x7d444388c900d2 0x6445481ab03fa)) (q (w 0x338a59dc1a91282 0x2cec47387670b42 0x2cee0d4894103d2 0x239c437811707f6) (w 0x2cd44e883c5077e 0x251c39c8c01127e 0x6a44a080191152 0x331253eca7d0d96)))) (q (q (q (w 0x1c8439186f9056a 0xefc4374b9d966a 0x29f653e893c97e3 0x113a5f8cbf11669) (w 0x27e453e4cc58fb2 0x27ca53ec1a91282 0x1b0c37685630706 0x151453583fa93e7)) (q (w 0x24fc08b8ba31676 0x28b436288330a3e 0x3643618903128e 0x250439c8c1f127a) (w 0xf1447383c30352 0x644548a7d126a 0x114455d88749677 0x1a425b863513a6))) (q (q (w 0xe6c38d88871292 0x24f420a89f31192 0x6a44a08739183e 0x251c1df8295075e) (w 0x22a453e89350786 0x303a1cdc9030032 0x45c4a48509156e 0x1b1c600893f0986)) (q (w 0x24f4376839b1286 0x6a44a08739183e 0x6445483c511ce 0xe6c59d894a8737) (w 0x27ce60e872a8737 0x300459dc6a50a21 0x16242d0893f0a3e 0x6a44a087390736))))) (q (q (q (q (w 0x139a1cdc3c511ce 0xca46aa4ccf9056 0x29fc3c6886b0bfa 0x38144a043298ff6) (w 0x142a671c39b0352 0x139a096c44d025a 0x105432986350652 0x36436186c71286)) (q (w 0x24f428f893f0986 0x6a44a08739183e 0x644548a7d126a 0x4b2194cce31292) (w 0x1fd43fd89df0fbe 0xeb2096c4c309ce 0xeb654883470472 0xc0c44380691809))) (q (q (w 0x7d41fa83f90716 0x1f643fa8aed1192 0x1b8c3138435075a 0x24fc26189490652) (w 0x240c4a38ce30a3e 0x250439c8c1f127a 0x22a453e89350352 0x2de2194c39b0032)) (q (w 0xeb4662438b83fa 0x221c03484b7086a 0x24fc4a486270716 0x28b4362851f0dc6) (w 0x1ce41cd83291296 0x644548903128e 0x2002194c1a91282 0x32409486fd042e)))) (q (q (q (w 0x130c35f8415025a 0xe843d8439b886a 0xd041d78614875b 0x2fb430d82390d26) (w 0x2be441c88790ce2 0x130c188850b100e 0x307c49e8949086a 0x25043658c01127e)) (q (w 0x24d458286270352 0x22a41948937069a 0xeb40834a7d8032 0x2bbc0068007052a) (w 0xd1447382490792 0x29f408b89d11986 0x240c4a3839b1286 0x24fc58286270622))) (q (q (w 0x1b2c60f893d1802 0x6a44a0834d126a 0x644548329126e 0x29f62618bec91cf) (w 0x1802576c0fd0465 0x22a41948937069a 0x3ac67846018032 0x240c4a38aed0fda)) (q (w 0xd3449a86cb0622 0x644548329126e 0x30166fe886096f3 0x24f435d85630e1e) (w 0x23245e3837f1c6a 0x24d4365831116f2 0x252c3768949069a 0xca449b88e70e66)))))) (q (w 0x6a44a080191152 0x188a464c601075e 0x18bc338843518f6 0xc4430a8875106e) (w 0x1bb44a4834d126a 0x18041d787331296 0x22a4194893711ce 0x2de60d489410032))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019703812),(5,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(12,11275542568),(17,309520072655047512638869700640),(20,126033025614159698469126149),(21,7674638256168252850309),(51,1843241),(64,1720443782971269151),(66,37222765414830632479001057119813296260),(74,118761685926022),(78,38884340957047103400135936313234882695),(93,118761685409926),(97,972883632921452692),(143,14462382474972792766470),(150,287233524395634517416398233620),(155,972883634532098201),(165,1724947384545017916),(173,7084410007501344563347),(174,9224371956933029240979),(177,12544240880419607183380),(189,66800973678358627643179140),(190,73752887527039391577047172),(201,37783211944483107388170269),(212,11275083816),(266,124804368744580),(271,10773132750418941878276),(272,10773348923201055662084),(281,1031423832416747653),(282,1026915284316102788),(283,1026919682631049348),(287,1324083581899038726),(292,95668787273862),(298,11990861078954968186946),(300,26125523834744210752942738446213621525698821931025),(301,77380587377131808972079252),(302,633896030576466281221019943071),(303,140750441799840),(322,14499618255385133416482),(328,73752887558569537643544725),(333,508954589870104593),(337,307042983687519092713074475045),(342,31435797944143149395132424),(345,1135032458745126981),(374,79169199677481),(385,8633945523490613641361),(389,864796143695265936),(404,12953387048),(409,287233524912201906522698317844),(410,103366241058964),(414,1720443782971244575),(427,563003285574426689),(428,118757524668449),(430,309520072249205632218578780192),(431,130870721258093759498174490),(434,544759509646406076895413289100),(437,75564874335441879278280861),(451,117268165960611931365933084),(453,77380587561803585030471825),(455,8633927506343123763357),(456,138555311210682),(457,9335106447525364908189),(461,6678189784575280586777),(469,9482599337521778466964),(470,1099004215307903133),(473,117110606307481),(483,8633945526239057166495),(490,4612122915425703477313),(510,80273342496835),(515,887298196832829572),(516,896305396087570564),(517,950348591616016516),(518,12617949317),(525,15385147562958699274317),(526,999903582156488863),(527,11953940565911115702276),(531,125358554316997),(532,116561924366468),(533,125358017388676),(534,125358554259588),(543,13826056326),(544,12544240884268098887705),(556,15053020595190753755202),(558,923326993851793540),(561,932334193106534532),(564,986377388634980484),(566,119860593524899),(583,15237519563324868132943),(586,128452427041132916653998094),(619,849258302747764551326900977717),(620,981902380739747986),(625,1531274456545656852),(628,170160459457165872263389095287473587060756),(629,287231408959917638049996210196),(631,454910297111822356),(636,990910679573102740),(640,12544308438262644121620),(652,123709958054101),(664,12101573076290526978065),(666,126941712488478997090025498),(668,1556667),(672,1008928926440472731),(673,711649014467035166),(677,16980312257),(711,12986944727088862855199),(730,67707742001203571661725838),(757,130307430383788),(767,4501442454832206561312),(768,12752060456),(775,1062977070777794724),(778,210014909112382),(816,13429734148748914294828),(817,307042983687519092713074475052),(818,13429788191944442740780),(821,138554371571884),(822,12617949348),(847,15385134060406556999730),(894,12148048020),(904,1711436585126035516),(905,127558449897625),(907,10330320810210796666897),(909,633896029395852148002358796433),(913,1153060608667254972),(915,12618009843414641926169),(920,115465624137407002147602494),(926,14351864145614343290884),(927,869291495844470845),(928,14352044302795457003554),(929,14647012050793696116740),(930,11400650838089163833364),(931,14942159955973048942596),(932,15089733908562725355524),(933,9924825742699498405954),(934,126035017979635242799349786),(935,126035128903311658865688636),(936,15532680978203457241108),(937,4612194980716792684580),(938,1062977070778040516),(939,3547445),(940,1711436585461653596),(942,3318025),(945,7010478906672380321934),(946,3350807),(949,12138101729434332725256),(950,3547417),(951,3186971),(952,3318043),(953,3350811),(954,3547421),(955,3383583),(956,3547423),(957,3350817),(959,3252517),(961,3350821),(963,3252519),(965,3350823),(966,3481957),(967,2941257),(968,1544791851490902024),(969,841892318614237775160523653149),(970,14352044320389790793794),(971,1585329197751713884),(972,14610298719827390726178),(973,14905446625006743552034),(974,15089914065743839068194),(978,3350833),(980,3416373),(981,13577312605488242098193),(984,1099004215777730733),(985,563012082338611285),(986,3252537),(988,1139516821349040288),(989,14794766178158820032578),(990,14942340130748496445506),(991,1032479775865302696979031826468),(994,129202415255684),(997,2941249),(1000,3547457),(1001,80273342496803),(1003,968391031027835033),(1006,309519165813126850280675221512),(1007,3481929),(1008,1481741458586779686),(1010,1153049062989807768),(1011,126035018123768025208995866),(1012,14610298737421724516418),(1013,80273342496875),(1014,756685010740740136),(1015,1026900988382969956),(1016,954843394345042004),(1017,864771401797632064),(1019,287233524580110973599890964488),(1020,35062427851553545898213396),(1022,1153027620096827559),(1024,35062575402987037724540950),(1026,210562785665106),(1028,684626315781480472),(1030,1134987379439861884),(1031,80273342496880),(1034,12950091770787864870978),(1035,963850593599782998),(1040,3514721),(1041,1556519),(1044,3449189),(1045,103065206253218178899132484),(1046,118757994471557),(1049,9335106449725394895010),(1051,3449191),(1052,3481959),(1056,2271899778577775274351287710793772),(1058,684627416702812184),(1062,3481969),(1063,1008886589873487968),(1066,15237560107816880586802),(1067,810728206269186100),(1068,657604719426961424),(1069,37783101322570959992201233),(1070,1153060604975915181),(1071,240188780588218509647962955798),(1073,257515709270439689015296950280),(1074,508966136084504593),(1079,1053947328648847525),(1080,73750083410241861267726360),(1090,1134992872366907445),(1095,73752887527039391577047177),(1112,14020088513050473963580),(1124,125905356767272),(1128,623995531359193124633513787540),(1138,163),(1139,17181245480),(1143,139100368904340),(1159,77380587633871626778149068),(1161,1026919682966593668),(1181,9003042531802073956499),(1186,2535603292889062664218526616354896),(1192,9002984002601855647813),(1202,1585320401322639377),(1212,111225787599528250736910353),(1214,32519705015408352836630375904680141983094006906914),(1216,1544795152307732550),(1218,12080504884),(1221,9002826357370692731013),(1222,810733703222796349),(1224,950352440980553860),(1226,35893476405906341103971200473248530449),(1254,188022797295698),(1255,118761685925959),(1256,1556661),(1257,210015110283326),(1258,1540282755446382614),(1259,940937193163764747767149928516),(1260,210013029818430),(1261,3416421),(1262,3023205),(1263,3383639),(1264,2810185),(1265,9335097462319832473764),(1266,3416445),(1267,3121505),(1268,13023964333070359560284),(1269,9003074083391569952837),(1270,15237506058023544078358),(1271,3383679),(1272,3137917),(1273,197370525368382),(1274,37783211921961260960677919),(1275,3121521),(1276,123709353894069),(1277,194071185047614),(1278,141304223498304),(1279,141295566454848),(1280,1013428674085724296),(1281,972883633055670408),(1282,1612349146718314566),(1283,8117540287063797440665),(1284,34155622684767196247621664),(1285,2810197),(1286,96718234826099057001496593),(1287,869283249036984350),(1288,7969682565358747648030),(1289,2892119),(1290,3137889),(1291,1724931989905735712),(1292,12654988898856275050516),(1293,2941271),(1294,107598678058756989319151652),(1295,3416405),(1296,2892117),(1297,1049444273005002792),(1298,29319919527919614859722784),(1299,3137845),(1300,240188780329896536974230421536),(1301,210015110414430),(1302,16980386008),(1303,3449173),(1304,1013428677844287647),(1305,1458239),(1306,1535780805421957152),(1307,210015110414398),(1308,6863004042621361627236),(1309,9445872482559699689625),(1310,563012082606768166),(1311,689132662241525788),(1312,815239504021627016),(1313,70729281728435107755532450),(1314,8191070527389791625358),(1315,1720480617080553534),(1316,1153027620096704671),(1317,14130714927699797540944),(1318,13245271212161470431280),(1319,16442687540),(1320,9445872510601272983731),(1321,139102651064513),(1322,4169401061505099251777),(1323,2150158270771006118241827568320546),(1324,11946762375),(1325,1098981675319402643),(1326,1098995419684708499),(1327,9445872513898734166197),(1328,65289816367802743700062236),(1329,127557846098118),(1330,9003002018649968648340),(1331,12752068743),(1332,1556627),(1333,5192923329947815094563755007525026),(1334,2007206),(1335,9335025395928627650708),(1336,134153036538004),(1337,13208310154074440376358),(1338,2924885),(1339,2353017036080758018233946767392788),(1340,3121509),(1341,12752117929),(1342,508954592353239062),(1343,3514709),(1344,9297843613625530097688),(1345,6641553030194527731764),(1346,7822144650911939199040),(1347,7895931627206777421888),(1348,725165861937872926),(1349,127554691555464),(1350,1153060607593250925),(1351,972895731106332840),(1352,3383655),(1353,2941285),(1354,210013231210558),(1355,1728678),(1356,210013029646387),(1357,563012082606669862),(1358,9445872513899808129203),(1359,15571026133),(1360,114852565098911131708653597),(1361,9482590271490060886045),(1362,1711436585662906428),(1363,106389051217826614903808017),(1364,14020520860264573075516),(1365,972869339471618183),(1366,118757524570133),(1367,7969714102104837128325),(1368,1540284404713799750),(1369,5829855727766254919704),(1370,3449175),(1371,3137879),(1372,1724930340168548422),(1373,3449161),(1374,31435650401719606072344584),(1375,31435650392705809076453384),(1376,31435650401713008331194376),(1377,684626310949175305),(1378,2150145892881844370974053398265860),(1379,623995532908949338447685451972),(1380,9298226493818341236872),(1381,134704671678632),(1382,9335106447525834768546),(1383,1932097572764778528),(1384,309521886338974382107604516944),(1385,7010550965916021244049),(1386,13023964333070359429180),(1387,309521886338924839761984585760),(1388,196819360079910),(1389,188022327074841),(1390,17181769957),(1391,287231408959926647998969856068),(1392,2793801),(1393,1535784652907266116),(1394,633896029395852148003298443426),(1395,77379886400860856299815057),(1396,107598678076773038304157764),(1397,1032477055597741123325957677124),(1398,1031423832416821381),(1399,9003065049799741137044),(1400,1153027619291521184),(1401,1932097572764876880),(1402,1724931989905834064),(1403,3121495),(1404,3514711),(1405,1053940730773733538),(1406,104463805612056),(1407,12544308442110800461844),(1408,9335151503865624019122),(1409,12544222866021097578525),(1410,17181769909),(1411,1585329197751713824),(1412,3579091739247999860816),(1413,12544348966810663755796),(1414,1026926273861558336),(1415,140753059487960),(1416,1585329197751697440),(1417,309521886338924840862301519904),(1418,1544788004811014176),(1419,114852565098911132782395437),(1420,3514697),(1421,77379886400854259230040221),(1422,12987016787982039646225),(1423,12544308443210781990994),(1424,810733700538114069),(1425,3121493),(1426,40546159957512829663711936759556907028),(1427,940937193163764738970586939412),(1428,8191210155471317229725),(1429,14020376745076497219676),(1430,117658348167263),(1431,1026919676791791668),(1432,114852565098911131373248581),(1433,1531305793096949828),(1434,134153036538020),(1435,9003029036947587162290),(1436,810716659719118900),(1437,134705074340055),(1438,12101573072442370629640),(1439,12101573072442370629657),(1440,66497856896837421320347788),(1441,1481737609893511200),(1442,12101573076292473503812),(1443,37783433354950489835978772),(1444,15200680126069894455316),(1445,107598936367221066481573956),(1446,15301681193),(1447,8633945525140149616802),(1448,103366240018453),(1449,1032498818955718821412696924228),(1450,197374484889710),(1451,14020088509750529646652),(1452,3023201),(1453,279807093712985204193264795680),(1454,1589827848435712068),(1455,31435650392705809076748320),(1456,34155881083315910609518624),(1457,12101573074642400837702),(1458,287231408701640696420439924756),(1459,287236244847695065249961213972),(1460,2924873),(1461,1932101420115869764),(1462,1098981675319574661),(1463,1098977826827509908),(1464,250093207781356229803022483476),(1465,139104597377217),(1466,16980443329),(1467,287233524321834030322677874696),(1468,11275001896),(1469,864776896871931929),(1470,954848893111279751),(1471,102762974748764479068676164),(1472,1540284404713824326),(1473,12986944728738130567197),(1474,12986944728738600034329),(1475,1482815),(1476,6896603643066257807943362566332498),(1477,963862685005914137),(1478,3579082729299630407712),(1479,9002984002601855197205),(1480,129205501501465),(1481,15571017941),(1482,2007230),(1483,66497856775239681491239059),(1484,62870636653085369849487502),(1485,29319919505397767626555414),(1486,633901773675270397285614657698),(1487,7748434239113395339411),(1488,117108659953811),(1489,35062317171089103640510484),(1490,3579060210201176481821),(1491,963875884648546357),(1492,954868685393788981),(1493,2941269),(1494,5940288491481704579142),(1495,15571001497),(1496,76473561074627897155887252),(1497,66499000599473590939918484),(1498,972864940955279496),(1499,2535588430354003079091302705692692),(1500,37783433305411991298629661),(1501,114852565098911132782731356),(1502,122060287959253),(1503,114852565098911132782338093),(1504,1724926491542208543),(1505,1855540226450571332),(1506,15571026101),(1507,623995531359238162279860240532),(1508,2535603292888472296343974051029009),(1509,4612194984565888761904),(1510,36876406948852788856479785),(1511,127558449799321),(1512,12987016787981905698841),(1513,68010268698602297288614048),(1514,309520072655065527037714907196),(1515,4612194980716322717732),(1516,1720442133703827487),(1517,309521886338902317915691253780),(1518,4612235505416387600413),(1519,13356122247),(1520,37783101322570960462135344),(1521,13208337185018053206053),(1522,6493974569610130817105),(1523,508958440778350630),(1524,191584233050796645555472708881549514955888853928525956),(1525,562997787881807901),(1526,508954592151912470),(1527,1612349146718167110),(1528,73753108942018619788140721),(1529,1482918),(1530,59155838735741777242160202555335680068),(1531,77379886400857008009109649),(1532,102763306875727298473205780),(1533,12544348967910376710169),(1534,5192923331761572817436508843057330),(1535,17181638837),(1536,140753864761559),(1537,33551012250549086773936162),(1538,209465153298494),(1539,309521886338870791067555569684),(1540,37783211890433314655543316),(1541,4612068869479717904404),(1542,12953370783),(1543,210014909112414),(1544,210015110439006),(1545,12987070831177568526368),(1546,17613853160286055090968586459025743899),(1547,3137893),(1548,14130714927699528908848),(1549,37783101322570959992520752),(1550,3137895),(1551,17181712597),(1552,15101239489),(1553,33249297354027886147059734),(1554,864796143695233182),(1555,105565935476894),(1556,13134644792564009181252),(1557,16443228326),(1558,33249297403574080259014678),(1559,4169401061505098842134),(1560,134155519844545),(1561,123709488111797),(1562,13171538285660035973180),(1563,508945244021202952),(1564,123709488251078),(1565,108211478896881772601589798),(1566,6896653167013176940455133813817412),(1567,1013430327178879174),(1568,7047444454062500708488),(1569,118761685827731),(1570,107606942200102011332231188),(1571,14020088509750529458235),(1572,4612068869479717904409),(1573,73753035317191152250495140),(1574,869298644079460476),(1575,116009752346758),(1576,34155991750266805004320806),(1577,5192923326925279062997258722361504),(1578,17181941992),(1579,8633945525139679756445),(1580,4280059004100794302484),(1581,1860055373164904535),(1582,13171484235866900856880),(1583,841868142127126952721036771348),(1584,1612350795985756230),(1585,107598678058756990325923876),(1586,1612356293946572870),(1587,77379886400854259230048413),(1588,15638233129),(1589,12101573076292473487368),(1590,7121298993149721706653),(1591,287231408701640696420439924761),(1592,140753126490280),(1593,864770297587703849),(1594,1135024764445753439),(1595,31435650392705808942235656),(1596,118211594469471),(1597,1458215),(1598,15571132632),(1599,846776246755106969),(1600,77681785940487368946647176),(1601,17181630677),(1602,633901773675243375687850434728),(1603,8781442908838572581009),(1604,1130537659506532500),(1605,5132053815193616860833425233608866),(1606,1855536379099578448),(1607,1724930340168572950),(1608,111225344864159682825683021),(1609,972864940955279495),(1610,3726665691837676298322),(1611,14227988564),(1612,14362214471),(1613,1612350795985731622),(1614,4612194982366194303024),(1615,309520072839564499569741266961),(1616,124807187701924),(1617,12101573076290526912520),(1618,124806717800596),(1619,968371786755506323),(1620,25942836127355921462632720756362311845709443399697),(1621,1153027618216861757),(1622,1013428676367425684),(1623,968373436022947987),(1624,210014304976958),(1625,123709555220661),(1626,123708011618457),(1627,1873557925105778726),(1628,8191210148874247463057),(1629,864796144500588702),(1630,37783211921961261162004511),(1631,15975173135897138167840),(1632,114852565098911130903347229),(1633,1482927),(1634,1855540226450571272),(1635,9335183033458511675554),(1636,1010191112170177323790292844610),(1637,1612349146718314534),(1638,1026926280304820382),(1639,2353026940507877405000005461770260),(1640,1359935),(1641,516135),(1642,210014103650343),(1643,9482639886412911157384),(1644,77681785949494569140953223),(1645,14130498728526183006240),(1646,11946737727),(1647,122057536045215),(1648,4612077878328575647773),(1650,4612068869480053448724),(1651,2515288693821595319438654726225964),(1652,4612122919274463871008),(1653,9445872510598051225709),(1654,4612077876679308206102),(1655,864788446912512165),(1656,9003065055848330182804),(1657,197369719930942),(1658,684626311486185496),(1659,436899197338763296),(1660,1134986279256465449),(1661,954842291477291049),(1662,4612077878328240087065),(1663,6494006103054195196039),(1664,12953469087),(1665,12953493663),(1666,37782141889192951520952351),(1667,4612068869479718101021),(1668,9224471039420614746259),(1669,118757994471445),(1670,1585320401255530525),(1671,1585320401255964704),(1672,287231409033736142290602426388),(1673,1026918033095172228),(1674,227057339342942),(1675,73752592536779443454517381),(1676,981897982156210240),(1677,13577871053491706593360),(1678,435807185773826451725500874887),(1679,1720442134173540383),(1680,13135108664975164244003),(1681,129661131499822509671890969),(1682,107603696131599640461901891),(1683,12987070831176964505632),(1684,1711506404651393084),(1685,1711436585461653564),(1686,1032473428562000832011971362869),(1687,210014908588079),(1688,1531287651155091523),(1689,307042983687519092713074475057),(1691,1720437186572591135),(1692,1612345847780139015),(1693,1612345847981678639),(1694,139101174407316),(1695,13134604257418583777348),(1696,119687567288490562035482690),(1697,139101174407332),(1698,945882304118190878174726176798),(1699,307042983687532610109160570929),(1700,25636462686),(1701,508958440778514494),(1702,1612345847981465607),(1703,9003002018100078477460),(1704,9445872513900345000045),(1705,114852565098911131976998957),(1706,7708197100478817945883887129886780),(1707,108312969494662),(1708,12101532540045589946385),(1709,1585320401322639391),(1710,8634103167071704154212),(1711,76170185763930494244798588),(1712,210019539697758),(1713,118761684983879),(1714,122060287959219),(1715,13134604256868827963460),(1716,210014103388219),(1717,41875631329832079799190747713813840020),(1718,981902380337037398),(1719,31435650401713008196976648),(1720,12544308438262912557124),(1721,12101532542244747280389),(1722,117110941851805),(1723,115154464449364470646194244),(1724,874042493927190146225609023556),(1725,12544736293421719396420),(1726,122060287959111),(1727,73752887684684622807072900),(1728,73752887684684622807343251),(1729,1134993975838253151),(1730,194071990509662),(1731,37783211944483109401493536),(1732,37783211944482007742152735),(1733,309521886338924840860153806877),(1734,8634103167071704154309),(1735,14942340134597927993410),(1736,14610298741271156064322),(1737,287231409033704604446813823001),(1738,1098999269787607188),(1739,59543433975688664711430152),(1740,508960090515759136),(1741,134153036538019),(1742,122060220809287),(1743,287231408701559611835870847001),(1744,1032479775865302696979031826500),(1745,959366236432547868),(1746,869294244891959444),(1747,1098984424098521116),(1748,12986944724889504325663),(1749,1589821251701473300),(1750,1868003),(1751,14161346694),(1752,13023923784178958221332),(1753,287231409033736142291944603668),(1754,4501514514075646296096),(1755,227057339318334),(1756,578539513939231818018371331404382985797673),(1758,4501501003276764282912),(1759,604185469190841254758529122461),(1760,53198639737299335484866695),(1761,4612194980717128228900),(1762,13134644787616005505101),(1763,130307430326404),(1764,1612345847780614223),(1765,1477290086164463684),(1766,180326886932547),(1767,104465551450281),(1768,10773389459995748507652),(1769,12544240884268098854917),(1770,114852565098911132446892085),(1771,138555311210687),(1772,140753864679577),(1773,139100368904345),(1774,1585320401456857105),(1775,37783212016548400826384464),(1776,14130768977492731273276),(1777,752169864831737916),(1778,972894631594852500),(1779,1139548707320406174),(1780,11946811551),(1781,1914091971019407408),(1782,1612350795985731663),(1783,123705796796552),(1784,16980385945),(1785,549501283456499744),(1786,115465624502201871170781254),(1787,4501514520123631452240),(1788,1531279404817883218),(1789,3579060210201981886493),(1791,37782510954693660795961382),(1792,972877036053045401),(1793,20771540461079818391499963723638341652),(1795,508954589870039048),(1796,1720437186371264543),(1797,13826056329),(1798,1013428677844287625),(1801,31435650401716857292980232),(1802,1589832797378846751),(1804,29319919527919614859411478),(1805,14295441513),(1806,279807698175895011507852148768),(1807,14056855885013754445856),(1808,118761685827750),(1809,972875386315767943),(1810,14966907014),(1812,972895731106504838),(1813,34155991763780352531103776),(1814,287232618070236221363242401812),(1815,2535581006341135292622127065735221),(1816,720662262310903941),(1819,118761685950662),(1821,4169401061503622447135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696085,get4 s2696085 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696085 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110c44382f30d11 0x309431180b709ce 0x13c02980c90d76 0x17442e785ad0472) (w 0xd14678893d0982 0x147c71b85130a2a 0x20dc4268b79127e 0x21cc43a8877143e)) (q (w 0x2f7c33886150c5e 0xc4448189471192 0x25241a689350d96 0x239c399894b0dda) (w 0x644548329126e 0x18041d781a91282 0x14542d68ccc8c03 0x221e1888bdf0a3e))) (q (q (w 0x8e451e83db1535 0x239c399894b1292 0x6a44a08329126e 0xc441a286011286) (w 0xca449b834d126a 0x301200cc0191152 0x2ba427341a98dda 0x180620a84e28653)) (q (w 0x23262f486290bed 0x13ea473c7390bbd 0x240e36484f7006e 0x2aba473c1fb11cd) (w 0x7142e4493780f6 0x155435d8d309287 0xce418a8d56955f 0x138a574c4ff066a)))) (q (q (q (w 0x2e0a5bcc0d50aae 0x158c6984b838b26 0x14ac4734c058d76 0x281e2938a0691cf) (w 0x2f4a3afc75f0111 0x2c1fe4bd38b56 0x1bb442a4ccd8026 0x24ee36a893a99c7)) (q (w 0x1c82698c1e10281 0x1a043974d35873e 0x36ee3fa84e69aaf 0x144a6fec7571061) (w 0x32b2702c511093a 0x146c2884cad8a56 0x384660b85f49c1f 0x385e289849d0b6d))) (q (q (w 0x152a518c51f1461 0x1f409f4e278a52 0x13f271ac1df1c67 0x13ea240c4fb0902) (w 0x6fc2e14d6b9ad6 0x38f636583389c73 0x185471fcc1d0c35 0x390620284010ce2)) (q (w 0x390e4c186b91a49 0x39064c986ed1c81 0x2d12722c37b1161 0x383a723c3ff0802) (w 0x33cc30d4e0f899a 0x17d44ee86849c93 0x11245b48d2493bb 0xffc20089830c6a))))) (q (q (q (q (w 0x100c2008ab09a4b 0x393603a827c9c97 0x2ec2727c1cf1639 0x14745d8c6cf01ea) (w 0x6e42e14e51899a 0x32be0738cae9ca7 0x13ea72ac1e311d9 0x3c6664e5789a2)) (q (w 0xaec3354ccd9312 0x39660fc81468cd7 0x396e2d385ab1999 0x318258bc37d162d) (w 0xbcc3d54c618c52 0x7ec44689630f57 0x134c2884e5d83f2 0x398607483fc9cbf))) (q (q (w 0x1a22721ce431325 0x27846e64e6385de 0x100c25989cd0c5e 0x37343c7861a9ccb) (w 0x101420086710c5e 0x39a670088ce9ccf 0x3982735ca170e5d 0x3d46ca4e6181f2)) (q (w 0x1ec1fe4e6d8d92 0x16542e14e6f80ea 0x3ec28e8a649ce3 0x39ce18c834494cb) (w 0x383673784d51c19 0x25fc732c5931cc9 0x388c6274e6f9be2 0x39d64888de50d66)))) (q (q (q (w 0x1f444b182ef07bd 0x20f40d583eb0706 0x39bc31081451326 0x25ec11c804f075e) (w 0x133454b83431cef 0x39e620284010d66 0xd0c1a28a8f1ced 0x39de49c84050802)) (q (w 0x25fc2598b431b99 0x175e2a281ab0bae 0x1d5c5488be30661 0x12dc22587e30fb2) (w 0x51402d8071111a 0x10141ff84010bae 0xfac042444b8d7a 0x15c2e58145068e))) (q (q (w 0x175e71b8e0f00a2 0x39bc4c983830895 0x39dc18685d712f6 0x253c4678e7909ee) (w 0x3e407d80f507fa 0x189c73a80c901d2 0x1fd2225c9390dca 0x7bc0a045d798b6)) (q (w 0x233c064897f0fc7 0x175c60284e7155e 0x264c35d83ff0806 0xd2c4b14aaf9cde) (w 0x15c0a2834707d6 0x12744a7843f00a2 0x2a3c28985110622 0x19c47244a8f9272)))))) (q (q (q (q (q (w 0xd0c28a83af0b12 0x2a3c62786b317be 0x112c4bb8aaf12f6 0x1b1c31e86e5131e) (w 0x189c20289110802 0x18bc4c7444b98fa 0x2f8e11c86209687 0x25fc4bd8e65131d)) (q (w 0x112e225852b0a46 0x301636485290dc9 0x39262fa85451aa1 0x16da732c3270d3d) (w 0x15c21f4e6f8a6e 0x144c73bc49d1ceb 0x39e61a186b30a22 0x51273dcbdf087d))) (q (q (w 0x12cc7334e7d833a 0x39ea740c98f1cff 0x1a9c28885130b56 0x3a044bf852b0d4a) (w 0x233c0798cf09d07 0x22c41bd837f129e 0x1bb4721878d10d2 0x1ce4313898f12c6)) (q (w 0x244474186e50dce 0x14ac22589831312 0x3a044bf8df11326 0x78c734894e9d07) (w 0x22c4476837b06fe 0x1e344f788690102 0x258c3768e43104e 0x1b9c39c8627131e)))) (q (q (q (w 0x14ac22589830dca 0x3a044bf8df11326 0x139a734ce8312f6 0x263a741c3ff0806) (w 0x233a742c6271c86 0x32406f814103de 0x1132741c52b1d06 0x29fc7414e8780b6)) (q (w 0x264c35c8e85105e 0x260c740897f1be2 0x25dc365894f0896 0x390a741ce690d92) (w 0x22c443388290c6a 0x258c4c7837b0dda 0x1b2c4a78e830e26 0x260c6f889931cd2))) (q (q (w 0x112e740897f0896 0xd0a734c0571cc1 0x1b3c27b4e818d66 0x1b5c19d4e838aea) (w 0xdc0a14e8581f6 0x383403f4e898062 0x3a240a1814103f2 0x1447104e0d8896)) (q (w 0x117c2db4e8b809e 0x25ec5ec88ec9d1b 0x1f6470681e313de 0x14ec0b8844d1ad6) (w 0x50427d80c700b6 0x398418c84d10286 0x1b4c1ff840107fa 0x39020b8c44b084a))))) (q (q (q (q (w 0x14ee0278347075e 0x39544bf4e0d8286 0x277c4f78ab117b2 0x25fa720c4030802) (w 0x37342ae867f1cba 0x1f644238aa50e1a 0x14ec0a28e4110c2 0x362a29dc6ed0dfe)) (q (w 0x396c0a2897f0356 0x25ec2888e8b0b12 0x263446786bd0a76 0x3ec07a84f1129e) (w 0x108437f81711c1a 0x386c29486ed0896 0x1ce473f897e82e3 0x5c60b88963180a))) (q (q (w 0x189c202840117c5 0x14ee288897a89e3 0x13c41a2830d19c5 0x189c72188271522) (w 0x1bfc2028403175e 0x263c0b889830d72 0x3a2c0fb807e82e3 0x101674481430282)) (q (w 0x120424e856f1999 0x1334288851309f6 0x5c44c986cf0a3a 0x9141a5893897c7) (w 0x112c744831907fa 0x152c4b18311129e 0x24e629481711326 0x28a42c485930a75)))) (q (q (q (w 0x324c44682f30972 0x24e41a383af184e 0xff446783790396 0xc4418c8bb1129e) (w 0x25fc2258e890d66 0x263c2a589631be2 0x14ee0b889930a52 0x2ac4403883909e1)) (q (w 0x13c65d784030802 0x13342898e6917c5 0x37c44bf84f112f6 0x13c60b889930a52) (w 0x21674580850289 0x21e41ef8d571b51 0x277c57c87d11032 0x2144bd8ab11016))) (q (q (w 0x72c1e588ed0b32 0x253c1fe829506f2 0xc5c18c853b119e 0xd145d883af0622) (w 0x263c2788a97068e 0x152c744897f12c6 0x244420085291be2 0x264c22584031312)) (q (w 0x2abc4c7417182e2 0x25fc295817112ee 0x263a29dce4b09e3 0x201c3ef84f11c8e) (w 0x17442db44f18a76 0x13c28a8145033a 0x2a5c627834317be 0x1b9431e8a8f0d66))))))) (q (q (q (q (q (q (w 0x116c22f86c718fa 0x148c7448429085a 0x112c48884f112f6 0xcea0b8cb4302e2) (w 0x8ac216c3110daa 0x39c07b87f08897 0x39407887f089e3 0x22362918c7c8a77)) (q (w 0x24e61158313066d 0x1132521c2f91485 0x2a3e56c843504a2 0x2abe23b852f08b1) (w 0x8fa5a1c3a51199 0x2f8e30d86210592 0x12bc38584730891 0x4ac2e34ccd8cb2))) (q (q (w 0x1bb46de412b889e 0x37b26c5c5551aaf 0x7445594dcd8c5e 0x34407087489567) (w 0x1d3e2aa874e9bdb 0x2c00780131089 0xd9c0b04e0d917a 0x386e1b0829482c3)) (q (w 0x3906390871d0572 0x390e01a802d04e9 0x96a0b0c1610345 0xe0c5504e478e6a) (w 0xe043874aa18dda 0x12d40de85c69c97 0x396e29085149cab 0x1a8c354839f0e3d)))) (q (q (q (w 0x155442a8c8c9cbb 0x12cc26185930d76 0x148c2948919122a 0x3236376820d0416) (w 0x1d403d80bb0fa5 0x39a61048be69cc3 0x24b2400c4c31001 0x2b9273fc209147a)) (q (w 0x321413786f9056a 0x152c27a87210e46 0x1cd41cc8b051a86 0x1b2c49382051a7a) (w 0x15741bf8b1284df 0x2b966df88c489eb 0x170c1d0855d1189 0x21e411188210cda))) (q (q (w 0xebc1e489d3052a 0x45c4e88cc311c6 0x7442c98927040a 0x24821d0c3510032) (w 0xce4225836d1cfe 0x157448a88c50202 0x1b2c18885c31826 0xd4400c81d10b26)) (q (w 0x15741208ae48897 0xebc1e88aa50682 0x14244e989150d22 0x27944ef89ef13aa) (w 0xe84225881b1032 0x1b2c1888927040a 0xe861a880190b26 0x2292225c0f70465))))) (q (q (q (q (w 0xda46844ae586a2 0x91414a87d31b5a 0xc4449382050446 0x367c48e43698d96) (w 0x152c1fd8b9d0baa 0x6340d68de70e6a 0xda464582a9075e 0x3ac4628337068a)) (q (w 0x245435f80e7114a 0xce420687d301de 0x8144938cc3159a 0x238c49086cb0622) (w 0x242439a83c50e3e 0x1f4c07388a506a2 0xda464582b51202 0xcdc2068339068a))) (q (q (w 0x8144938cc3159a 0x5ea609c3110d96 0x9bc1fd8b9d0272 0x249c10287350a96) (w 0x1b2c1888339081a 0x34442c9891882f7 0x2934665426f8a46 0x220c17686710972)) (q (w 0x1afc1378c93125a 0x247448a81cb0aae 0x23145728df101f6 0x18b406483af0412) (w 0xf3448489211202 0xaa4609800d02f6 0xd141b482911916 0x2b3419c840d066e)))) (q (q (q (w 0xc4410289271986 0x3cc572426f8d96 0x5ec484826f0523 0x322c1548c13001a) (w 0x10341a283691202 0x330c56683370672 0xc443658205124e 0x2424148833882f7)) (q (w 0x24041178295077e 0x330c56683370456 0x5ec1888205124e 0x38542e1426f8d96) (w 0x247448a85990aae 0x6c45728df101f6 0x238c484826f118a 0xa5448083c9077e))) (q (q (w 0x5ec117822b125a 0x330c5668339066e 0x1b2c1888927040a 0x9be1a8890082f7) (w 0x24b20bdc17b13a1 0x81c31e89210ea6 0x147c67e89188523 0x2d3c1d089088553)) (q (w 0x249c661817b1262 0x10bc53943a1840a 0x208428b8b790b92 0x21ac2c48a91145e) (w 0x2a94688886110ce 0xaa448e83a11232 0x1aec2b182910dce 0x82407780c5122a)))))) (q (q (q (q (q (w 0xdb41d78931041a 0x32448488c50386 0x2d3c4e8838f178e 0x1b2c1028cc3124e) (w 0xa42154c31102f6 0xb448a827f0ac6 0x91415487d30206 0x2f1c46283451262)) (q (w 0x1b2c5a78311071e 0xa5415882ab02f6 0x330c10289d106c2 0x2d3c484826f124e) (w 0xaa66618927040a 0x2ca158c22b06d1 0x9ba0bcc0b702f2 0x103419b83450562))) (q (q (w 0x1b2c18882a90672 0x209a137c9d11986 0x18dc2cc8d211a2a 0x1ce4496891d0ca6) (w 0x10341a282b11202 0x1bb41e288e30672 0xa5411789210d72 0x27441378909077e)) (q (w 0xcdc4938cc3040a 0x24c418886cb0552 0x110c2e3436982f6 0x20dc41085f90c42) (w 0x21cc43a887913b6 0x81c10485990e5a 0x27e45f443a1841a 0x92400683a1123a)))) (q (q (q (w 0xd1415883af0246 0xf144718339081a 0x8bc49086b90dda 0x330c10283bf052a) (w 0x5ec4988311066e 0xfec0d58b050c4e 0x1b2c4e88bf106d2 0x9bc48489270552)) (q (w 0x82421a8620840b 0x194c2fb426f841a 0x21dc519872a8553 0x824338861d1072) (w 0x2d5430e42b1841a 0x2f3c313892d0ce2 0x814452820d0412 0xda60bd89310dda))) (q (q (w 0xc4431382b11259 0xe860bd89310dda 0xe843738c8d1259 0x22940bd89310d96) (w 0x5ee1b4891d040a 0x194c6908a790e15 0x40c4c542059242 0x81c63143698dae)) (q (w 0x2a4464d43a1841a 0x1d4e548826e8c6f 0x5123e9c3c314f5 0x189c13748839d16) (w 0x249e359833a91c7 0x37624c5ccf30c39 0x120c21449f98d96 0x29362c48c0e9467))))) (q (q (q (q (w 0x82c35d84c30d3d 0x164c6074a73841a 0x82464d4ae58dda 0x164c3944b55841a) (w 0x7144624b9d8dda 0x29ce3768a7297d3 0x2fc649086531a41 0x3d419883831189)) (q (w 0x1af4103820b0192 0x13ea609c17b120a 0x1af436485291552 0x304c4f2817b120a) (w 0x1a7c26089150f52 0x8340bd89050d7a 0x1d409f4aa98416 0x231429480c2990b))) (q (q (w 0x2aa41bd83831212 0x241448a87a91826 0x36142df40c382f6 0x2aa43848df69553) (w 0x194c4964c8b8b26 0x189c31e89211a42 0x32360bd89050d7a 0x4bc0988d9709fd)) (q (w 0x2aa419885450192 0x13043d482071916 0x5ec48286bd0d3e 0x12cc364820b041a) (w 0x4c6496862f0b26 0x1b9c09885251239 0x24141a78901191a 0x4c636489db02f6)))) (q (q (q (w 0x322e0bd834d1209 0x5ec48286bd17e1 0x2294098891497e3 0x6e473840c38186) (w 0x5ec1a589048263 0x30e37680c299e7 0x30e061883504dd 0x2412684c83516a9)) (q (w 0x24b268ac17b069e 0x2b92061c0c30c5e 0x1c4c48e8ae590e6 0x2a4c1d04a7394e6) (w 0x81c1058bb69b0b 0x2ede0bd89050d7a 0x32b448e85931bfd 0x30c1048bb70192))) (q (q (w 0x365e5eb8920976f 0x2474389863d125a 0x30c1038bb70aaa 0x1c4c4138c8c976f) (w 0x1554382891d10aa 0x241435e820d0416 0x29cc496470582f6 0x130c5db87050522)) (q (w 0x1d4c41342918186 0x2b92382c627191a 0x83410586ed0d3e 0x241435e892d0986) (w 0x2472539c0c302f6 0xa444808a7300ce 0x29ce29586e88523 0x1c14572c34b1201)))))))) (q (q (q (q (q (q (q (w 0x81c5eb892c976f 0xa44484837b0186 0x24726cfc17b120a 0xa44484852b06ae) (w 0x2edc3734dbf8186 0x367c49086c71b7e 0x5ec48282911212 0x2ede39c86e28523)) (q (w 0x1554480891d0e0a 0x322c272834f1212 0x36426186bd0fea 0x1b1c671817b120a) (w 0x130c35e820d0416 0xa44452817b120a 0x1c0c2fd47058186 0x1d5c42a878d0662))) (q (q (w 0x139c3ff87f50ff6 0x1af410682070416 0x248420a817b120a 0x241406c84c30e0a) (w 0x30c14888a502f6 0x121415d85ea8187 0xcc43a987a68523 0xdb41cf88c501be)) (q (w 0x241436182070416 0x3482381c62702f6 0x24043fd863d0f1a 0x1b0c06c834f09ca) (w 0x1c16313817b120a 0x338e25985930b7d 0x1c144528df1123a 0x1c8438f85450ca2)))) (q (q (q (w 0x1b8c381892d0986 0xe8449047038d8a 0x1bac34f8d088743 0x2414361820d0416) (w 0x2062382c62702f6 0x24b438287030ea6 0x1b1426186e30c4e 0x9ba381c0c31262)) (q (w 0x189c31e89211b0a 0x1b8c0bd89050d86 0x2414381890915ca 0x30c49886c502f6) (w 0x1c0e2c98a5484df 0x1cd448e8909125a 0x24c4261826f0e66 0x15ec390426f8186))) (q (q (w 0x245436786e28e0b 0x1cd4061893104de 0x1b9a3a9c0c31262 0x24241a688a50a52) (w 0x1b3c0bd89050ea6 0x30c498826f122a 0x171c410883a8ea7 0x39a41ec84b311c6)) (q (w 0x24b448485930ea6 0x37c4294891d0a96 0x30c498826f122a 0x20ec2c98d2291c7) (w 0x2474259843515b2 0x18f460f8921125a 0xd3c48489010e6a 0x82447188a5069a))))) (q (q (q (q (w 0x30c498817b120a 0x1d4c313826f122a 0x9be24c85e48187 0xdaa3a9c4710ad1) (w 0x2a445aa48e3862e 0x2d56712851294ab 0x1b9a684ca590129 0x189c5c94d218a46)) (q (w 0x2462691c0c31232 0x2c426c2c0c31726 0x15142c0891d17d2 0x24c420784f71d06) (w 0x276c4108c8d0bf2 0x19c430e88351076 0x361431e89210d82 0x82468a89011a46))) (q (q (w 0x5ec482820d040e 0x146c36484cd125a 0x25425f4c0c31232 0x276c19885f90192) (w 0x187441e88350eae 0x2424360867106f2 0x376431e87351242 0x834103820b0412)) (q (w 0x1b24496817b120a 0x13345d888c50c4e 0x229406189190a36 0xd2c484495197d2) (w 0x24144a889010a96 0x30c48c851b02f6 0x1514717892092a3 0x13f427d863d081e)))) (q (q (q (w 0x8346798c131202 0x1b24266817b120a 0x229406189190a36 0x24c4496862717d2) (w 0x32345724d2392a2 0x241469187ad0f1a 0x2b964a8893102f6 0x83410486370f4d)) (q (w 0x101231bc627125a 0x13ec2a282050c7a 0x1bb431b8c1309fa 0x24c435e8ae51212) (w 0x5ec482862712a2 0x146c36484cd125a 0x2fa445280c31232 0x8165f488a5175e))) (q (q (w 0x1b0c313863d0741 0x5ec4828205122a 0x24c41bd8a3c8743 0x31f437389210d8a) (w 0x8243178c9a880b 0x1e9c548892d041a 0xac42c48d648c6f 0x1bb42aa84b31552)) (q (w 0x1cd439c8931123a 0x189c49680c31232 0xac636f8205122a 0x24041d08a55104d) (w 0xac4484834b0743 0x189c0bd8905125a 0x25463628dd88563 0x229415880c31232)))))) (q (q (q (q (q (w 0x39840a14a559916 0x33cc19889010192 0x148c52a893106f6 0x81c1058c8b114a) (w 0x245436180c31232 0x18dc0bd8905040a 0x37643638d968417 0x24c4103892d0562)) (q (w 0x30c48c85230a96 0x82c4848205122a 0xfec16e8a9a9203 0x23140f6890106da) (w 0x81c10484150f26 0x81448a817b120a 0x20bc53f89210c6e 0xac46ec86c717e2))) (q (q (w 0x152c4988627125a 0x2464291820b1212 0x34541d0420b8186 0x24b4313820b114a) (w 0x21dc3e18d448417 0x196441c85991b1e 0x8246ef861d1552 0x24341418281041a)) (q (w 0x5ec48286c3124a 0x81448a85550dda 0x12cc317892d0ce2 0x147c39a891d1262) (w 0x30c48c86e70dc6 0x8361e7820b125a 0x1ce4140cdc31239 0x81448a892d040e)))) (q (q (q (w 0x1b1449886c71242 0x147c1404283841a 0x248449882830dd2 0x81c10686c70d8a) (w 0x245449680c31232 0x1012102c20b040a 0x24b40bd89050412 0x322c45285230416)) (q (w 0x30c48c82051212 0x5ee01c84288187 0x303a102c40f0bf5 0xfac1a34207983a) (w 0x5c44574209828a 0x82e242866a82e3 0x13c2106c6c91b29 0x1b5c532428181f6))) (q (q (w 0xac636a83ac8507 0x2aba1d0c6d71a2d 0x1b5449c43ad8c86 0x121631a8978880b) (w 0x354a278c6d71b01 0x157c20d46378d72 0x2ee00680ba8837 0x339a335c6bd1541)) (q (w 0x1afc57547938c86 0x22be36b8ae8914b 0x31ba1c5c7370715 0x1ae46aa48c5838a) (w 0x1f7631a87dc9203 0x364a247c59f091d 0x164c42f4905838a 0x221e619888690bf))))) (q (q (q (q (w 0x43a1cdc62b0735 0x13c2084c1090012 0x1afc400410f89a2 0x20062c98d4a89e3) (w 0x123a0c9c6bd0325 0x88c6a1448f8952 0x37b466484e09213 0x12b42538061158a)) (q (w 0x30c0708449089a 0x151c2a98458921b 0x24660368ac2922b 0x2b6248ece6509cd) (w 0x2a3c2fc49219756 0x2a443ef878d124b 0x130c6fc87f50ff6 0x25aa496c6bf0bd2))) (q (q (w 0x37b448a493180ce 0x30c3618df909ce 0x132c089850a9273 0x18f413b4979886a) (w 0xe4303842a94ab 0x194c01144818902 0x1d420540238966 0x83c359802f111e)) (q (w 0x299621a861a911f 0x26f46ae4aa18bd2 0x142c0248622955f 0x11643a484370ce2) (w 0x2a444ef8699091e 0x10411f44378186 0x1d4122827a8083 0x34003810c891f)))) (q (q (q (w 0x2b0e21a850a821b 0x1a4420986550be9 0x2cc42704ae58d32 0x2ba64f28a1f0abe) (w 0x30c39e876101c5 0x1d86073814081c7 0x13fa1b4c31106d1 0x117423484070b0a)) (q (w 0x3ec36b888f15d7 0x284c286488f841e 0x90e121827497d3 0xda413e8e4d111d) (w 0x223e11583970732 0x9b61f6826d028d 0x9b4115810f111d 0xa52136c0fb0a52))) (q (q (w 0x11ac03a8a430486 0x1acc18a8d6b15d6 0xe641c483970426 0x1b5c19a833b072a) (w 0x90e294836901f6 0x3ec12182630285 0x9c40a142638a52 0x90c13183b304da)) (q (w 0x230a121c0fb0a52 0x21fa131c8810392 0x98e13181b3037a 0x3c005801310b1) (w 0x9bc2ef426d9136 0x16fc50989d484df 0x105c56243898aaa 0x1c2432c84e509c6))))))) (q (q (q (q (q (q (w 0xb2434443b38186 0xa743c9488f8582 0x386a3c9c6850d12 0x6140c382d7056e) (w 0x43a0d2c1a5148a 0x145215bc0ef1276 0x14428a493b80ae 0x29162d585109427)) (q (w 0x1ca2575cc190e5d 0x295a5f8c6f30b36 0x304e061859b0b3e 0x1a8e35186af09fd) (w 0x30662e384710b85 0x32a260ac0c31829 0x30c6014c6f8186 0x25f6061897c9807))) (q (q (w 0x1239ec0c30e79 0x30c56240058186 0x1d260618748958b 0x1d1a3a1c0c30e85) (w 0x30c3cd47478186 0x96606182588f37 0x1e623cec0c30f39 0x30c3a047998186)) (q (w 0xa1606182848e83 0x37b252bc0c314ad 0x18f437340c38186 0x17ec646c9bf1917) (w 0x1a4c34684f7081e 0x13344d64c9b8d9e 0x14a445a4c9b9936 0x326c4e54ca98a36)))) (q (q (q (w 0x17ea64dc5451952 0x1b1464689a1082a 0x26b22fdc6930d1a 0x272c2fd88bf0a46) (w 0x295c14c89cd1936 0x3064340848b1a8e 0x5c432285c30b8e 0x24542e245fb858a)) (q (w 0xbac34086770f3a 0x9f2340c2c50c8a 0x1712646c075048a 0x394425688df0ab6) (w 0x1f242fd83de8b8b 0x1ea44ef878d1042 0x6fc3d387ad0f5e 0x2a544e9872f13b2))) (q (q (w 0xedc2cc872d0dea 0x1ea669b89ca8bf7 0x1eb652b84130be9 0x1ebe4cb85231165) (w 0x344264dc9cd132d 0x148c64d4cc9922a 0x2a7c4d04c9b8a52 0x273465488b2953f)) (q (w 0x277c6648a9f1936 0x19ec6018c191032 0x2a544ec81bf1a6e 0x1e741a681710d1a) (w 0x1bd43978645058a 0x326e1db85990e5a 0x32a42948801117d 0x33ce26689ce99cf))))) (q (q (q (q (w 0x273420989ad0892 0x34dc17b89bf096a 0x207467389df1576 0x332460c8c971032) (w 0x189c31e867b14ae 0xa143ce87a11936 0x19144ec82c50532 0x5c437a8a950e5e)) (q (w 0xd2c00c85fb0662 0x1a3454c81bf069a 0xa661db85990e5a 0x86c4d685c514ad) (w 0x22fc4df867d139a 0x1f1c4ef81710c8a 0x282433d87cf1042 0x276431e87a9192e))) (q (q (w 0x1bd454a89d30e5e 0xd2c00c85fb0662 0x1cb43468a99069a 0xedc14c83df0b32) (w 0x14a44d045c5837e 0x282454f87a1917e 0x6fc2cc834d0b8a 0x2e022e2c299076e)) (q (w 0x22fc29189ad0886 0x277c1a68a2909ce 0xf7c3e48a1f0f8e 0x272c36286e68f53) (w 0x274c4ec87a9153f 0x28a23d4c72d0d1a 0x300a3d4c7a90966 0x306450489bf0436)))) (q (q (q (w 0x18f41ef87cf1042 0x1cbc14c85c50f52 0xcc40b886f5152a 0xd341a580190bf6) (w 0x1cb43468a99037e 0x204a14cc3b70b32 0x1143a445c58f76 0x5a406681970332)) (q (w 0x1140cc40cd81b6 0x30c022c153032e 0x3343a980d10bf7 0x11643ca87731022) (w 0x170c2e38c190916 0x20843e387770c8a 0xd2c00c47538f9e 0x1ea63a3879a8eef))) (q (q (w 0x28263a38789047d 0x2822514c0bd1a72 0x65c0cd80bf008e 0x383a023c6171452) (w 0x65a0cdc4cd1c2e 0x66205fc0bd017e 0x33422c81978926 0x336322855b02d2)) (q (w 0x5a622c87730bf5 0x1dbc3ca8153032d 0x54e32285691022 0x26b4106856f0335) (w 0x24e421c8620832f 0x1de45488a7f008e 0x10544188827105e 0x18f433d89bf12fa)))))) (q (q (q (q (q (w 0xb1432285990c4e 0x122c0b4404781c2 0x1de440c85c71832 0x37c322880b13be) (w 0x27344d6416981a2 0x122e45f8a9f0a46 0x1a344e989d9008e 0x1bd40b881690d26)) (q (w 0x6fc3978a950e5a 0x1d1a023c3b70b32 0x1e6c3bc8771008a 0x11c34082eb104a) (w 0x6fc06f80d101c2 0x1cb437a8a950c8a 0xedc39782c502e2 0x32a43d740458b32))) (q (q (w 0x140c64c8ab0808f 0x3064066815282d3 0x1de440c80bf0b86 0x272a05fc80b13be) (w 0x5a402389a1032e 0xf7c0228d37017e 0x5c41a587770ea6 0x6fc2dd818d069a)) (q (w 0x2a544e9872f13b2 0xedc2cc872d0dea 0xa6419682990192 0x10fc4818084808b) (w 0x22d2042c49d0ade 0x394404240bf869a 0x1cec707819b0a26 0x26b44d084cd1906)))) (q (q (q (w 0x105469985f4810b 0x812066c58f0aaa 0x9d427b8d33042e 0x273411c84c10992) (w 0x17a416e808515b2 0x1bfc364863d137e 0x16ec4d08c050e76 0x1b042f480cd0f42)) (q (w 0x12cc44e89bf00fa 0x306472a8545094e 0x6341e785c30b8e 0x2ad443989db0b32) (w 0x21e44108875106e 0x189c1a6817107be 0x21ec3e887770c7a 0x2160df83b7008a))) (q (q (w 0x214066cb07117d 0xd3443c88210b32 0x332042c1bf008a 0xd3443c88210b32) (w 0x26b2066c1bf008a 0x148c24589a10986 0x21d455a84b3153e 0x20842e38baf069a)) (q (w 0x214066859910f2 0x227a0a9c1bf008a 0x12cc44e4169896a 0x1a0c4d04197896a) (w 0x1af437685550e1a 0xf7c2e185c702a6 0x21cc4f288791042 0x2140668baf0b32))))) (q (q (q (q (w 0xedc022887b0fa2 0x90414a4045837e 0x21635686f9068a 0x17a433886291315) (w 0x54e39e875a819b 0x7ac0cdc07d0289 0xa663c3823e840b 0x147c516448b8f32)) (q (w 0x156e2598aea8927 0x31f22fdc4b30d11 0x34b441a46178c7a 0x17a455084150d03) (w 0x1d6e03a81448ea7 0x213a199c5e90665 0x26d4009800b001e 0x1a7c19280e28edf))) (q (q (w 0x5ac2f780bd0096 0x1c2c28389d5004a 0x2ad427284e10e1e 0x21cc43a8a1f13ca) (w 0x5c43768d8b173a 0x5ae2c986bf0986 0x1122192c74908b1 0x14422f7c4a70862)) (q (w 0x1ab454e477189aa 0x1ebe40488be8ee7 0x202606c80d311a5 0x62a408c6b917a9) (w 0x183a15dc2bb0572 0x1408f42318462 0x38e05e80e2823f 0x24e62c8858b0fd1)))) (q (q (q (w 0xd1c1a1824115f5 0x2826208832492fb 0x14262d081170a11 0x1c7a54ac0671369) (w 0x2a66325864f0d9a 0x1184305817b0c19 0x274a0bdc64d0c96 0x183c4de460b8b26)) (q (w 0x2a7e07d8140953b 0x26aa57dca95128d 0x9cc1244b079c0e 0x1a9c0a28345009e) (w 0xf9c14786e90dca 0x194c27443e787d2 0x13a636183830ac6 0x20025eac6c50e3d))) (q (q (w 0x1dbc4d58c9b8986 0x14a42958523133e 0xebc235846708c2 0xf9e1f389c51993) (w 0x2f82673c6ed0c29 0xebc16e8d158ce2 0x192c3278bd49a2f 0x348e641899e97ab)) (q (w 0x1cac4e9859d1805 0x272468b89c49a5b 0x345e1f483e117aa 0x345e68b86291389) (w 0x1b1c1f4863d0dc5 0x26d2699cd17137a 0x2b6c2fd8d6d1802 0x21d443b8ab5109a))))))))) (q (q (q (q (q (q (q (q (w 0x23ec37686710e56 0x119c2308631078a 0x2f544e483af08d6 0x34cc4a389c50d8e) (w 0xf9c7068d17137a 0x118416e83e907c2 0x25721f0c46b08ce 0x103c27143e781b2)) (q (w 0x2e4c0bd4d178c1e 0x35f43114d338d8e 0xd6c32c8a570476 0x1554387870b054a) (w 0x1b7c707899f0d76 0x27bc6b68ce71a66 0x16342cb89e51522 0x212442385890b26))) (q (q (w 0xb7425985fb1836 0x1904235846708c2 0x272437686311312 0x19c3b786710e6a) (w 0x251c235846708c2 0x306a11dc9bd138a 0x320c4d585930966 0x2cac1fa4d3785ba)) (q (w 0x362c43981ab13ca 0x15543768593173a 0x257468188fa9657 0x383460d834f0b32) (w 0x118416e8dd90966 0x26aa6a1c46b08ce 0x267c6a186bb1656 0x2cae36383e11a6e)))) (q (q (q (w 0x2caa69bc65b14ad 0x19c411d89470c62 0x251c54a89bd138a 0x12cc5798850952b) (w 0x11843b785930bf6 0x2cae2a2846b08ce 0x1c74338863100ce 0x350e363864f0c96)) (q (w 0x35b46008c830b05 0x2a641cf871d1a86 0x193c16e8a951392 0x192c235846708c2) (w 0x1b1c11d89c5128e 0x10bc630423b937a 0x2a6639a8bd4952b 0x1cd44e28a9b1391))) (q (q (w 0x27246268bd49a87 0x18fc3714c4d851e 0x1a9c1a382391a86 0x17b41f082dd0686) (w 0x15d4595423b8476 0x26ac327864b0e3a 0x5121f0c6c51bb2 0x160c389852b04e6)) (q (w 0x1c741f6846b08c2 0x2a641cf864f0c96 0x8ec4e486c50e6a 0x271433882dd07c2) (w 0x271431789c90e6a 0x30043fb89aa84e7 0x11844cf85830d86 0x2c1a1f0c54508d6))))) (q (q (q (q (w 0x12dc03483e11906 0x383431788dd01a6 0x31341cf895d04e6 0x1b1439a8a990e3a) (w 0x192c32782dd1392 0x11ac233830504da 0x9ce11d89c508c2 0xa7c1ad852f14ad)) (q (w 0x3734163870b0bee 0x2a6c3298dc51162 0x1bb44c486410bd2 0x10d422443e18c5e) (w 0x34cc20789ab07db 0x1934325863d0eaa 0x2abc35c83e08fef 0x27bc55d872b0fee))) (q (q (w 0x212c4ed89e51522 0x306c3448849108e 0x119c230862f096e 0xf86376867108d6) (w 0xf823fbc1f50b0d 0x119c182826d05ba 0x2714139846108d6 0x1b1438e423b8476)) (q (w 0x10aa136c64b0c9e 0x3d427c81470062 0x15744cf88dd0a52 0x1bb456885450aaa) (w 0x11ac55786b90ca6 0x4fa139c46708c2 0x19c00c43e181e2 0x103c20a8a9c9533)))) (q (q (q (w 0x28e43064a9b8c96 0x192c149828f137a 0x2a5c2884a398c9a 0x2c1e3498a64953b) (w 0x28e2595c3110681 0x17da6a1c9bd0daa 0x271214fc29f054a 0x267c4d584c30e06)) (q (w 0x8ec4b88baf0a46 0x35165f9895c8e07 0x25c438188bd069a 0xe6c6a147038476) (w 0x22f44d5834d12ba 0x1494295851f133e 0x8ec4b88703136a 0x1b2c1a6895c8e07))) (q (q (w 0x354e13689c89a8f 0x1b9a68ac6291a29 0x22f2381c70314da 0x30ac3734d55869a) (w 0x1c0c1834d5d875e 0x1c0e147823b0516 0x354a61dc4351875 0x1f126a9c5450aaa)) (q (w 0x15343854d6581ca 0x1c43e24d7d8dde 0x25c43bb8d449b03 0x130c58f4d458476) (w 0x2c7e2ba899f0d7e 0x2724399826d0a8a 0x17ec34389b50ca6 0x20d45488a1f108e)))))) (q (q (q (q (q (w 0x17a431382dd14ca 0x2714338863d137a 0x145a136c7031a8a 0x31842178d85952e) (w 0x156c42385891522 0x272424989b50bf6 0x9b44d58cd11a2a 0x18f44de89c50ce2)) (q (w 0x1c0c31382dd1a8a 0x13c133824884db 0x1c0e02b851284cf 0x30ee4ef8a911875) (w 0x192c13482610c19 0x295a6a2c26d0c9a 0x290446e4d938cea 0x6ac0e881cb117a))) (q (q (w 0x9b4133823b12e2 0x2d9c4e24a41851e 0x26d45208557082a 0x1afc07e851f11ba) (w 0x3144cf87c509b2 0x1bf435a80c909da 0x11ac32786e70622 0x350c36582610c9a)) (q (w 0x9b4122826d04d2 0x2c645a289c489b3 0x105421a8ad91076 0x35144da89bd0c56) (w 0x267c11c86db0a56 0x5141368269175e 0x9b414782671356 0x148c0a244ed8356)))) (q (q (q (w 0x99c0d584ed0f8b 0xf32276c26d051e 0x1a945ca8511033a 0xa4c29186e7028a) (w 0x9a414782670476 0x1f2c56c429384da 0xb745ca83af07be 0xa4c4d584ed0472)) (q (w 0x27241bd8617137a 0x9b413486e70d8a 0x8ec4b884d912ba 0x2b642f4868089db) (w 0x35144de862b082a 0x26ac26184ed0db6 0x8e45d7899f0526 0x13644ae826d04d2))) (q (q (w 0x10d454d8ade8527 0x26ac3618d530986 0x14a429189b5133e 0x9a414986e90a56) (w 0x13644ae826d04c2 0x257411d89711aaa 0x18cc496426189b2 0x8ec145830684db)) (q (w 0x22f211dc28f04c2 0x2eb41fc4261980a 0x33246a984c3086a 0x148c4da899f1356) (w 0x8ec4e287130a52 0x31544e4428b8dd2 0xa4e2598dde851f 0x10d409644d99aa6))))) (q (q (q (q (w 0x147c4d584ed882a 0x36431484d9136a 0x1b244de899f0ca6 0x1b8c4ae86b70d8e) (w 0xa2c45e828f160a 0x2042145c6e9138a 0x26d44d58d530986 0x194c45e852b0a46)) (q (w 0x26f44cf834d06f6 0x1b1c36489c912ba 0x25c437186c50d96 0xa2e37489c50516) (w 0x21cc4de8a1f1711 0x192c2618b9d02d6 0x1aec4e2864d0ce2 0x272439c89b50aaa))) (q (q (w 0x14320b5c28b0e6a 0x12cc21a862f0256 0x18bc4a289bc8257 0x19c43768d330966) (w 0x267c2aa86bb138a 0x272439c89b51726 0x267a147c28b0e6a 0x34844d5816b175e)) (q (w 0xa3c4d544d9917a 0x1b244cf816b051f 0x2084095416b89b2 0x21d455a8abb10f2) (w 0xa3c2c98671173a 0x26d44e289c902d6 0x4ae14587390e6a 0x27344de89e116c5)))) (q (q (q (w 0x130c0bd84b3086a 0x26ac2c989c5133e 0x1ccc4da86c51a42 0x36620b5cbaf0516) (w 0x35e4588417b8b26 0x193c1d287250a8a 0x26aa147c4150c96 0x27145c984d982f6)) (q (w 0xa2c39989b503a2 0x5ac45e812b12e2 0xa3c46288dc8c9b 0x267c35f84b3082a) (w 0x257451c86290c9a 0x1b141a8834d128e 0x5ac45e81d1138a 0x1ccc4da812b12e2))) (q (q (w 0xd5c4cf416b8516 0x5ac4e48971175e 0xa3e69089ab0256 0x14444d543578d96) (w 0xebc39685890b26 0xa3c35286db172a 0x1554552886113de 0x1af41bd8baf133e)) (q (w 0xa2c376835712ba 0x5ac4e4812b12e2 0x339c11c8d5c851f 0x22c443089ef147a) (w 0x2f144ae837b0dda 0x271409589710a56 0x5ac4e4828f136a 0xd5c63e89bc86af))))))) (q (q (q (q (q (q (w 0xa3e14789b50a56 0xd5e5f187470f11 0x4ac14585250e75 0x16ec39d464d82d6) (w 0x147c1cd89aa8d03 0x19344cf8681136a 0xd344a3895d1472 0x25c414586e706a2)) (q (w 0xa3c45e816b0256 0x22f409589711a8e 0x2bcc41d412b851e 0x271421a8c610966) (w 0x7b446e416b8b26 0x2b44139855d0517 0x194c35c85ed0b26 0x2372139c6ed0966))) (q (q (w 0x194c149428f872e 0x267a1cdc6b90527 0x37dc2aa85891c1e 0x4ac31384b30736) (w 0x36e2326c6530dda 0x219c4348a911052 0x37da36dc5e910c2 0x189c2c987cb8966)) (q (w 0x271432986ed0256 0x24b61d78ce69023 0xfea4a2c43518c1 0x8ec0d581c5051e) (w 0x21d455a8ada851f 0x273434c8a649473 0x2e7443a8ab5106e 0x6e46da4a418b26)))) (q (q (q (w 0x5ac4d54a9b8b32 0x1b1438e8dd90a8a 0x18f44de864b0c9e 0x348c4d5416b8256) (w 0xe6c1398adb9aa6 0x2714313816b1392 0x5ae095863d137a 0x160c0e28c8309b1)) (q (w 0x2f5438e839f11ba 0x118432789c90d8a 0x16ec4e2864b08d6 0xe6c5208ada84e7) (w 0x5ac45e82730ce2 0x18f44de89c50c4e 0x130c3a9416b8256 0x26ac4cf82738ce2))) (q (q (w 0x1c744ae8dd90aea 0x193c4e48c4d0d8a 0x26f44e286270c96 0x5ac4da812b0c7a) (w 0x1bb46f0872a8737 0xdb41cd84d98ce2 0x7ec1fc83fb075e 0x18f44de89c50476)) (q (w 0xe6e0b589b50256 0x26ac4cf80d309d9 0x30042ba88dd0d82 0x2f5438e839f12ba) (w 0x193c4e48c4d0d8a 0x18f44de86270c96 0x22f40b589b50256 0x307c4da439b8736))))) (q (q (q (q (w 0xd6c52b416b82d6 0x14bc1638637095e 0x1a1c34288b10e16 0x332c6e68c0f19ce) (w 0x2a444f7884910d2 0x17d441389db0f1a 0x1bb40b5899f082a 0xe6c35c86530ce2)) (q (w 0x190431e89bd0bd2 0x271409586271312 0x160c1a7826082d7 0x2f5438e839f12ba) (w 0x193c4e48c4d0d8a 0x251c325846b08c2 0xfea130c16b1532 0x1c2c1b6855d0516))) (q (q (w 0x1ae432986db1162 0x29044d5423b8476 0x8ec4de86c71bb2 0x4ac31386710dda) (w 0x2a644da8947138a 0x237211dc26102d6 0x362c2ae899f1aea 0x19c437685991b7a)) (q (w 0xa3c4e883c511f6 0x8ec45e834f12ba 0x251c54c89b504c2 0x26aa0b5c9c502d6) (w 0x18f44de864d1022 0x272439c89b50256 0x360444d423b8e6a 0xbc441681450176)))) (q (q (q (w 0x16242db8c1b03c2 0x251c36f846b08ce 0x29044d584b30476 0x27143388739136a) (w 0x189c0b587351392 0x15c62742618256 0xa2e54e85110a2a 0x24ac52089ab04c2)) (q (w 0x26d409586df0c4e 0x19c439a89c90e72 0x9864e2816b0476 0x23ec147c4b31535) (w 0xd3c4ae89d1078a 0x8ec4a38261117a 0x1cd44da89c90dda 0x5ae4e2816b0e72))) (q (q (w 0x20846718b1f1369 0x2a8441a883b143e 0x13aa11dc6710a8a 0xe9425981d107ce) (w 0x26d445e84150d7e 0x30046ec899f0b06 0x151411d89ab1906 0x193c3628bd50e3a)) (q (w 0x189c325846b08c2 0x18f44de816b12e2 0x185211dc12b138a 0x21dc458868707a6) (w 0x2a4441c89e5108e 0x1bb43388653106a 0x339c20a8e1084c3 0x8e46418cd1133e)))))) (q (q (q (q (q (w 0x9845508ccb1356 0x272435c86530ce2 0x5ac4b886270476 0x18f44de85e9138a) (w 0x2da4224423b8256 0x66c44d439b8bea 0x6ac0e881d3117a 0x27bc66a8cca87a7)) (q (w 0xf9e2e388191522 0x10bc630878f16c5 0x1624707899f0a2a 0x18f44de862707ce) (w 0x5ec4d584b30ce2 0x5ac4b886df07a6 0x271411d8733136a 0x1a1211dc12b128e))) (q (q (w 0x276c42685f50886 0x3344673887310ee 0x9846308ccb0472 0x8ec4e486b90ca6) (w 0x26f44e285e90ce2 0x4ac31389470c7a 0x50211dc16b12e2 0x5ac5c843d381ea)) (q (w 0x1acc73d43e78476 0x1624230c5110a2a 0x148c4288acf08ce 0x5ec33889ab0bf6) (w 0x8ec177812b0c4e 0x2714259816b12e2 0x295a233c3e7117a 0x3592235c6570caa)))) (q (q (q (w 0x148c6498141105a 0x226c0d583e7117a 0x23740df88fb03a6 0x5ac4b884670396) (w 0x119e4118c3a87cf 0x17ec2ad8847075e 0xbbc09586270ce2 0x5ac4b889c50476)) (q (w 0x4ae1f389ab0b26 0x1c2c0b5cb231bf1 0x13b655c8c0e87cf 0x21d434c883714c9) (w 0x10d43388c0f09da 0x18de03881448aeb 0x8ec125812b15f5 0x15602a843e8257))) (q (q (w 0x1af42f482190551 0x17e46e885f48433 0x165c33d87288477 0x19063a0883e8553) (w 0x1d0a325c3b11ad1 0x4643a444cb8996 0xdcc386464d8226 0x12ac52b464f8de2)) (q (w 0xa7434244ab8a92 0x15745c247538d12 0x1d36187874c9023 0x1e6a411c5530b91) (w 0xfe241fc3b50762 0x319430a489b878a 0x2ba246ec671117b 0x334430a48fb8986))))) (q (q (q (q (w 0x299431186930472 0x251e11c86229257 0x343c331495d868e 0x2626349861c92e3) (w 0x27324cfc671181e 0x119c1d789ab93b2 0xf8603d83e088cf 0x26d616382cb0c39)) (q (w 0x28724dec1ed07a5 0xc645cf49c5882a 0x276621f85169393 0x1d0a50ec51d1779) (w 0x204c2b34ab981c2 0x197c38645678f76 0x204e1cc8b428f77 0x1e4a56dc6f10e19))) (q (q (w 0x1a144e14adf8ce2 0x76c0fa88f495e7 0x2c7e69e89c095f7 0x11625a1c1570341) (w 0x166c2cf86ed11f6 0x2d161be87ba91f7 0x2b6a126c24d1995 0x10c41924b8586e2)) (q (w 0x1cdc1fd4b89882e 0x334c6584b918732 0x4ac6634b95933e 0x2ef66b08342975b) (w 0xefc1e182110529 0x2f560958343068a 0x3742a785610649 0x12242468684864b)))) (q (q (q (w 0x153e2088458891b 0x1622b0c6f51a3d 0xd6c3964c3b8132 0xb7c3cc4c4d8dea) (w 0x15343f44c5585ce 0x153c2704cc78abe 0x33260f188c28a9f 0x335610982110681)) (q (w 0xa52192c0cf0649 0x4ac04e42958256 0xf1e09583c6813b 0x2c6a577c12b15dd) (w 0x4ac1c94b1b8256 0xe3e095838e8727 0x2d3a563c12b158d 0x4ac62b4b4f8256))) (q (q (w 0x319e0958c6698af 0x972437c12b10dd 0x4ac419425d8256 0x2b360958acc9067) (w 0x2a678c12b19e1 0x4ac629400b8256 0x2b9e0958ae698a7 0xc0a535c12b14d5)) (q (w 0x4ac00743038256 0x4e0958012801f 0x2fda68fc12b1b19 0x4ac1c54bf78256) (w 0x1c6e095871a8717 0x290a691c12b1c81 0x4ac0d24a438256 0x25f6095897c834b)))))))) (q (q (q (q (q (q (w 0x47a042c12b0109 0x228a05ec171017a 0x47e50788b703d2 0x4ae0f681fb11ad) (w 0x1072699c00b10ad 0x474071441d878a 0x1d041c340e382e2 0x314e6cd8c52870f)) (q (w 0x20326a1c6711cc5 0x76c46f4d458026 0x8e46654d4792e6 0x355650f8df89aa7) (w 0x230a505ca0b1585 0x358657d88d703d2 0x34ce009800f1a65 0x2a0c6b2c0df0255))) (q (q (w 0x36061c68a429af3 0x9fa6c6c4750d09 0xefc5214d95844e 0x2bc26cbc3fb07ea) (w 0x365c1c688331486 0x36662f485f695e3 0x28e0518161034d 0xea0b0cd3917c5)) (q (w 0xdec38a4d398116 0x2c0078d448e2b 0x22dc06c89569a8b 0x84c107833a9b3f) (w 0x36e62f485f88427 0x36fe45f80d912bd 0x2c8445080df1155 0x370e06c88b89643)))) (q (q (q (w 0x332446b4dd192b2 0x77c43f4a899512 0x7ac4404cc983ae 0x2a826f0ccc91186) (w 0x194c2fe4de79756 0x37fe04f80ae9bdb 0x61c04681570529 0x2332708c3930316)) (q (w 0x2cd270ac1fb03de 0xa5270bc6d50456 0x2f8a70dc3cb0792 0xe7c6cb4be38bd2) (w 0x360444d4e2583ea 0x2b8e57184e69b03 0x2f2636c2ff18d9 0x88c59a4e4181c2))) (q (q (w 0x4c00780149c9b 0x5540d24e558016 0x3ac07e8844834b 0x1bbc3f34e619142) (w 0x39c66fc88f69cd3 0x35122f9c5f310a9 0xefc14a4855897a 0x193424484589cf7)) (q (w 0x35c2e38d0f1832 0x4962008593024a 0x10064ba88ef1199 0x122612083cb068d) (w 0x386c53d4d0f959a 0x36046cb4e7f959a 0x322452f4d8183d2 0x3892644c6d10732))))) (q (q (q (q (w 0x1d242a74e898e6e 0xc9606e80cf064a 0xfc409f824104cd 0xf1a133c3c5068e) (w 0x290c12e454f85fe 0x39ea12ec39d071a 0x105c5044e7b8786 0x29c45b78e7e9413)) (q (w 0xc4448f8e7f8da2 0x229c73f88c09d1f 0x385a73fc8a30622 0x19e43954d0f9a1e) (w 0x4600881a49d23 0x4fa0d2ce1b068d 0x3a4e06480df1512 0x2ca670d8b290529))) (q (q (w 0x1a1a4aec3af12b9 0x20cc1fa4e958cf2 0x10d43c885069d2f 0x229c74488ac8f23) (w 0xc7406c8b211182 0x3a663c387e89d13 0x11c42244e9b847e 0x191411c861c9d3b)) (q (w 0xbe462b4e9f8c8e 0x3a8e6cb8c671d43 0x14ac0a04ea583da 0x78c0a04ea783de) (w 0x99418888d09d53 0x23a43658bcf0dfa 0x1bfc1e7852b1d52 0x83c37e890691a3)))) (q (q (q (w 0x3aae75388d0841f 0x23d4756c6cb15dd 0x3aae1078eab12ae 0x2dbc1c78e1b1b9d) (w 0x373e18886cb0672 0xcd41118e1b13a1 0x308a757ccdf071e 0x1f6a611c435130a)) (q (w 0x1934504844d11f6 0x308c093c119024e 0x167c2cd84c3086a 0x8e406b80cb129e) (w 0x3aac45583451d63 0x77475785930b42 0x3ace064820f0b12 0x1a7c43c86190e55))) (q (q (w 0x308c561880315f2 0xebc21a81270c33 0x167c2cd84c3068e 0x35c065894f0dda) (w 0x22ac759830d1d62 0x3aac10781dd1d5e 0x3242c485930b42 0x3ac63658cf0824f)) (q (w 0x2c82759c20f11d2 0x83c75981271d5a 0x164c2d08eab079e 0x35446b41278192) (w 0x255c47a88b71b9e 0x3241078eab024e 0x3182093c5a10b26 0x256459784490f1e)))))) (q (q (q (q (q (w 0x178431e84a5086a 0x1ccc2bd895f0dc6 0x7747578961149e 0x23bc47f45e1841e) (w 0x3a3c4dc48ef91d2 0x23bc2f089571b9f 0x23be0648eac8bc3 0x2c84747cdf112c1)) (q (w 0x37c406a8e7e9d57 0x3aac47788ff1186 0x23d2477c0c9041e 0x178447789571b9e) (w 0x3242c985a1024e 0x82c01d41278b12 0x2d64344420b8c1e 0x3241078eb08bc3))) (q (q (w 0x4643a348ef879e 0xa5c11c879b1846 0xed41d8897d068e 0x274a6e7c94f075e) (w 0x32c06b8dcf100a 0x83c2618ea71156 0x373e47781270192 0x25642838a1b18c1)) (q (w 0x257c371863d086a 0x373c52789610e66 0x286e47781270986 0x222402d81d31c25) (w 0x373e0eb8e35027e 0x2aec00d802518d5 0x36a442f881d01c6 0x12cc6e788e9037e)))) (q (q (q (w 0x960b280c90246 0x141a071c17b12ad 0x2be441089d5024a 0x74407141258986) (w 0x255c4af80251156 0x9647781271436 0x3247558ce111a1 0x255a093cb211196)) (q (w 0x9446581271bf6 0x33c2012c4c311de 0x49e1888339072e 0xc445b78bd519e1) (w 0x32410786cb10bf 0xfe47508d9691a3 0x23a457d8739078a 0x23be2c985a112ae))) (q (q (w 0xd0c1d7880112bd 0x4fc03d88570632 0x7b46428cad12ae 0x1ce475148018986) (w 0xa941c34a1b83ea 0x1c3c385835b0596 0x1bb42aa89d31456 0xe1e296854a86b7)) (q (w 0x21ac43c835b12c2 0x22ac50d8957024a 0x136c0b288ef1002 0x4964a680c90a06) (w 0x20062c98cad12ad 0x99c444836d1791 0xc925b7ce3503c2 0x12c2188a1f1cd2))))) (q (q (q (w 0x289470c881b02ce 0x23a40d985c31626 0x253c06486ed16de 0x5ea0b3c4c30aae) (w 0x1cd4578895f0356 0x32b44ab816712c2 0x4944658b211002 0x32410788d1129a)) (q (w 0xe3c7264025804a 0x36c2092c3cb1c36 0x59e2618b830aae 0x5ee376837f180d) (w 0xc9620a80690fb9 0x2cda3eec7330a59 0x3f41e68991042a 0x91442f812501d6))) (q (w 0x274466183450422 0x49636583cf0622 0x5ec3b78df11a89 0x11a422e846302ce) (w 0x130c07b80e7002a 0x79b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1769950938648330244),(5,119860593524869),(7,119860593524871),(8,549711874266461908909560070291),(9,119860593524883),(10,702641815212294172),(12,1376296),(17,309520072839532970524059074592),(18,418458796038405522984102428693),(20,126033025614159698469126149),(21,7674638256168252850309),(32,1324083581899038729),(34,436884902009806879),(35,119302783664152),(42,13826056335),(51,1843241),(64,1720443782971269151),(66,1139548705978130594),(74,118761685926022),(78,4422080338314117699579800034803847),(81,549711271537550549223010877575),(93,14497276051),(94,1106912743459423043588),(95,963853888912891957),(97,15089819494550180372486),(102,508962289538809894),(113,8264952055083051679776),(132,954862087519273109),(134,954862087519248519),(135,1026939476591943827),(143,869283245211238424),(146,99517144997953),(147,1098977825753637012),(149,869283249036984348),(150,287233524395634517416398233620),(152,12986944727638752878617),(155,972883634532098201),(165,1724947384545017916),(169,1193490186344906756),(173,7084410007501344563347),(174,9224371956933029240979),(176,108209708009452894366793751),(177,12544240880419607183380),(179,35062427829034446907219988),(180,1134986279256858705),(181,1715926989540073554),(184,548888),(188,62870636581021727692275848),(189,37783211890433314991087636),(190,73752887527039391577047172),(201,4612122919272450531357),(203,9664471121),(205,972870438983245969),(210,94569141387423),(212,209465354625086),(258,972870438781919377),(259,197370525392990),(260,9482599337520234963080),(261,623991905946860888497117528197),(262,120960709206164),(263,10939957300),(265,134152566628500),(266,124804368744580),(268,107599010140684363212693545),(271,10773132750418941878276),(272,10773348923201055662084),(280,8707908163811694452869),(281,1031423832416747653),(282,1026915284316102788),(283,1026919682631049348),(285,59156568563266547544185103954687098884),(287,1324083581899038726),(289,8265100717857529208985),(292,95668787273862),(294,108202919607635417109962789),(298,11990861078954968186946),(300,3189150858733424164177580376726053472253952017),(301,77380587377131808972079252),(302,633901772974109457856224051359),(303,140750441799840),(304,13245325257006266490945),(305,711654512695975969),(307,58337607533373881098379412),(310,3726656681889508130857),(311,9445746396616225054880),(313,4169432590550781567029),(320,815235655193903188),(321,990910129817165977),(322,1769972931565568044),(325,999917878961832098),(327,549501283455983641),(328,15906668685),(329,37783212016546201601843292),(330,102266259734690),(332,1787954343518199814),(333,508954589870104593),(335,107598678058756990325727277),(337,307042983687519092713074475045),(340,210014908981327),(342,31435797944143149395132424),(344,125906229502109),(345,1135032458745126981),(347,972894629648474259),(349,8744747577974843482260),(374,79169199677481),(385,869296994543485073),(389,864796143695265936),(402,37783101282028116039114769),(404,7221379653189542463486212480466964),(409,35062686146501874765037588),(410,103366241058964),(414,1720443782971244575),(427,7261360159256734792858595942776836),(428,118757524668449),(429,520014597520582190261685653731359446171676),(430,309520072249205632218578780192),(431,130870721258093759498174490),(434,544759509646406076895413289100),(436,117110136447109),(437,75564874335441879278280861),(451,9335061425275536941208),(452,37782510954693660796125206),(453,1139534413736198289),(455,851279847053607069),(456,138555311210682),(457,1139514621251829917),(461,287234733948715503539704086596),(464,8117540287063797440645),(469,9482599337521778466964),(470,15053034108739421585474),(473,3791296844209764524362264824247542944257703942),(483,869299742987010207),(486,246391353682108844953022460895543347912724),(489,972894628239089817),(490,4612122915425703477313),(496,761196308493181061),(499,309521886338974384306493497426),(502,1477237858221293636),(510,80273342496835),(512,7084364957209204359196),(514,1031427681311695017),(515,887298196832829572),(516,896305396087570564),(517,950348591616016516),(518,12617949317),(525,1878069770868924493),(526,999905231423930527),(527,11953940565911115702276),(531,125358554316997),(532,116561924366468),(533,125358017388676),(534,125906229428372),(539,562165247649023743017682883037888445038596),(543,13826056326),(544,12544240884268098887705),(549,1031423832416788613),(556,15053020595190753755202),(558,923326993851793540),(560,122060287959246),(561,932334193106534532),(563,15238731167965213605975),(564,986377388634980484),(565,2292182188181463838263381710028846),(566,119860593524899),(576,604185167070210948325298184340),(578,13577366650332836798481),(580,11745435807),(581,32038674249289998237229062),(582,13577312604388730724423),(583,1044928033289609351),(585,16980386007),(586,128452427041132916653998094),(597,170159960956085300133604519592278347857964),(613,14647106653327127003140),(619,849258302747764551326900977717),(620,563012082606784572),(625,1531274456545656852),(628,20771479603946580317128939724305834004),(629,287231408959917638049996210196),(630,4501514512425909108806),(631,454910297111822356),(632,454911396824776726),(634,309521886338924840860489351197),(636,990910679573102740),(640,12544308438262644121620),(644,1540278906819698713),(652,123709958054101),(664,12101573076290526978065),(666,126941712488478997090025498),(668,1556667),(669,7822126636516986896468),(672,1008928926440472731),(673,711649014467035166),(677,16980312257),(679,7121303497298836471967),(685,34156213156237184156024880),(688,210013029621791),(691,2515281263158786803703400460992540),(698,549501283926261847),(711,12986944727088862855199),(730,67707742001203571661725838),(738,12876304794493026664514),(747,1535796199994228823),(752,13023910283276955811888),(757,130307430383788),(759,12101532540046865457220),(761,1022575348967321887004093202469),(765,13577312605488242499632),(767,4501442454832206561312),(768,1531279404817883156),(773,1720443783642538046),(775,1062977070777794724),(778,210014909112382),(779,15369699497),(780,29910104646365777039748382639360720918),(795,972865490711093383),(800,1643872141999194156),(805,210014103412795),(806,15089828501747556081668),(807,14020088509751603191861),(816,13429734148748914294828),(817,307042983687519092713074475052),(818,13429788191944442740780),(821,1711436584387518493),(822,12617949348),(832,141304157175905),(847,15385134060406556999730),(849,1022438075987951764),(877,943345372953688209717176606761),(894,12148048020),(897,972895731106242695),(898,77380587633871626576560285),(904,1711436585126035516),(905,127558449897625),(906,114852565071885135562416181),(907,10330320810210796666897),(909,77378373745327714468077713),(913,1153060608667254972),(915,12618009843414641926169),(920,115465624137407002147602494),(926,1751936540138848260),(927,869291495844470845),(928,1751958533056086060),(929,1787965337157812228),(930,11400650838089163833364),(931,1823994134176776196),(932,1842008532686258180),(933,9924825742699498405954),(934,126035017979635242799374362),(935,126035128903314407644758076),(936,15532680978203457241108),(937,13577312605488242360365),(938,1062977070778040516),(939,3547445),(940,1711436585461653596),(941,972870438983245959),(942,3318025),(943,14315015698960621871108),(944,972877036053012627),(945,7010478906672380321934),(946,3350807),(949,12138101729434332725256),(950,3547417),(951,1008926177124515936),(952,122060287959187),(953,1153060608667254963),(954,3547421),(955,11274821685),(956,3547423),(957,3350817),(959,3252517),(961,3350821),(963,3252519),(965,3350823),(966,3481957),(967,2941257),(968,3837346153530818854920),(969,500916249433740747871160036878566971506754),(970,14352044320389790793794),(971,1585329197751713884),(972,1783483730447679532),(973,1819512527466643500),(974,1842030525603495980),(976,119304528494616),(978,3350833),(980,262463237744553761983627837444),(981,13577312605488242237457),(982,32519705020853701596584455240803633361169395597356),(983,83572548050968),(984,1099004215777730733),(985,563012082338611285),(986,3252537),(988,1139516821349040288),(989,114852565098911131977089069),(990,14942340130748496445506),(991,1032479775865302696979031826468),(994,118208238657672),(997,4501514520123631476830),(1000,3547457),(1001,12953444521),(1003,968391031027835033),(1006,9482765983903808913560),(1007,3481929),(1008,1481741458586779686),(1009,1013428673951506580),(1010,1153049062989807768),(1011,126035018123768025208995866),(1012,14610298737421724516418),(1013,80273342496875),(1014,756685010740740136),(1015,1026900988382969956),(1016,954843394345042004),(1017,864771401797632064),(1019,623989790031627763300548747425),(1020,35062427851553545898213396),(1022,1153027620096827559),(1026,210562785665106),(1028,954848886466486293),(1030,1134987379439861884),(1031,80273342496880),(1032,12987070831177568067609),(1033,1139514621720789020),(1034,12950091770787864870978),(1035,963850593599782998),(1040,3514721),(1041,12986944723789992796192),(1044,3449189),(1045,103065206253218178899132484),(1046,118757994471557),(1049,1139516821281816738),(1051,3449191),(1052,3481959),(1055,1819512527936544812),(1056,2271899778577775274351287710793772),(1058,684627416702812184),(1062,3481969),(1063,1008886589873487968),(1066,76170628652454438862200956),(1067,810728206269186100),(1068,657604719426961424),(1069,37783101322570959992201233),(1070,1153060604975915181),(1071,134152566620308),(1073,257515709270439689015296950280),(1074,508966136084504593),(1079,105015844151461),(1080,73750083410241861267726360),(1089,972895727750684807),(1090,1134992872366907445),(1091,8412728725737361965191),(1094,127558718513305),(1095,13577312602188096593959),(1101,1153027619291398303),(1106,126034501659974905484714052),(1111,66498779337639292866560134),(1112,14020088513050473963580),(1118,115465624150921100235685950),(1122,35062427820024499074736153),(1124,13134604260167631282212),(1134,14094924823110082936894),(1137,9224227824150619873437),(1138,163),(1139,1013431976714576025),(1143,477899263061768610795425030196),(1149,8458775001578015422106376939937858),(1152,940942028867007175288410374204),(1153,990910679573217413),(1154,35062427860559644097486873),(1156,1139516820744937641),(1158,31060567273402878665893896574991126916960677601301),(1159,77380587633871626778149068),(1161,1026919682966593668),(1162,123314344747336099095494722),(1164,83572547723273),(1166,69292905601646413493401385903942180901),(1168,187473511243814),(1170,59490174161317613764472260524755157033),(1171,1098994319703179412),(1173,115465624150921100235825222),(1174,210019539722353),(1176,105559559241769),(1179,7969754636151019479173),(1180,119687567288493311217205314),(1181,999917878961823879),(1185,12986944727638283100185),(1186,196820165501015),(1187,1612380483202383942),(1192,140754468659353),(1198,1612349146718060607),(1202,1585320401322639377),(1208,479138177930515798609600180125229056884768),(1212,188022327025683),(1214,104465148747938),(1216,1544795152307732550),(1218,12080504884),(1220,1612356293946572838),(1221,4058752124459726389286),(1222,810733703222796349),(1226,35893476405906341103971200473248530449),(1231,14094924823110083133478),(1237,1720563080452825150),(1242,1612345847780466735),(1246,972894630453682329),(1250,107598678058756989453492260),(1252,945843343459516563),(1254,188022797295698),(1255,118761685925959),(1256,1556661),(1257,210015110283326),(1258,1540282755446382614),(1259,940937193163764747767149928516),(1260,999917328870785158),(1261,3416421),(1262,2353039321721917269672125079879748),(1263,3383639),(1264,2810185),(1265,9335097462319832473764),(1266,3416445),(1267,3121505),(1268,13023964333070359560284),(1269,9003074083391569952837),(1270,15237506058023544078358),(1271,3383679),(1272,3137917),(1273,197370525368382),(1274,37783211921961260960677919),(1275,3121521),(1276,140751918243993),(1277,194071185047614),(1278,141304223498304),(1279,141295566454848),(1280,1013428674085724296),(1281,972883633055670408),(1282,1612349146718314566),(1283,8302025742199402438809),(1284,262470492295739758674184388614),(1285,187472571678742),(1286,96718234826099057001496593),(1287,869283249036984350),(1288,7969682565358747648030),(1289,999917878961578119),(1290,3137889),(1291,1724931989905735712),(1292,12654988898856275050516),(1293,1013416030373167261),(1294,122060220833945),(1295,3416405),(1296,2892117),(1297,1049444273005002792),(1298,29319919527919614859722784),(1299,3137845),(1300,59485062424629961759408251931684151300),(1301,210015110414430),(1302,16980386008),(1303,3449173),(1304,123709488251039),(1305,130306356584580),(1306,1535780805421957152),(1307,210015110414398),(1308,210562315444249),(1309,9445872482559699689625),(1310,563012082606768166),(1311,689132662241525788),(1312,563010433540956247),(1313,869296994543542434),(1314,1013428677844287695),(1315,1720480617080553534),(1316,1153027620096704671),(1317,14130714927699797540944),(1318,210021687181425),(1319,16442687540),(1320,9445872510601272983731),(1321,139102651064513),(1322,1031421083033845924),(1323,262470492037476332793191841836),(1324,11946762375),(1325,1098981675319402643),(1326,1098995419684708499),(1327,9445872513898734166197),(1328,65289816367802743700062236),(1329,127557846098118),(1330,1612349146718290007),(1331,12752068743),(1332,1556627),(1333,633901773675207329297907171490),(1334,2007206),(1335,9335025395928627650708),(1336,134153036538004),(1337,140753059455129),(1338,2924885),(1339,2353017036080758018233946767392788),(1340,3121509),(1341,12752117929),(1342,508954592353239062),(1343,3514709),(1344,9297843613625530097688),(1345,6641553030194527731764),(1346,7822144650911939199040),(1347,7895931627206777421888),(1348,725163659088871452),(1349,127554691555464),(1350,1153060607593250925),(1351,886464203882918355147369553957),(1352,3383655),(1353,2941285),(1354,196825936961637),(1355,1728678),(1356,1843368),(1357,4501514514074706370585),(1358,122060287959206),(1359,972894629648400537),(1360,1612349146718314583),(1361,9482590271490060886045),(1362,1711436585662906428),(1363,106389051217826614903808017),(1364,4501514514075646394448),(1365,972869339471618183),(1366,118757524570133),(1367,1026940575633997924),(1368,1540284404713799750),(1369,711652310518341665),(1370,3449175),(1371,3137879),(1372,119989023840511190087385094),(1373,3449161),(1374,31435650401719606072344584),(1375,31435650392705809076453384),(1376,31435650401713008331194376),(1377,188022327492630),(1378,262468981064678267941168398340),(1379,76171329691790631067287748),(1380,9298226493818341236872),(1381,134704671678632),(1382,1139514621721690274),(1383,1932097572764778528),(1384,309521886338974382107604516944),(1385,7010550965916021244049),(1386,13023964333070359429180),(1387,309521886338924839761984585760),(1388,196819360079910),(1389,14020088509751603200059),(1390,17181769957),(1391,61147003104702867600267799411873644610),(1392,2793801),(1393,287233524321834035820370624532),(1394,13134590744420476936269),(1395,9445602263832338890897),(1396,126035128930346450769559629),(1397,34156213156235533949059120),(1398,1031423832416821381),(1399,1098977825753653396),(1400,9445872482559229968544),(1401,13577299093590050144336),(1402,1724931989905834064),(1403,3121495),(1404,3514711),(1405,869283249305419806),(1406,104463805612056),(1407,12544308442110800461844),(1408,9335151503865624019122),(1409,12544222866021097578525),(1410,17181769909),(1411,1612356293946572887),(1412,3579091739247999860816),(1413,12544348966810663755796),(1414,1026926273861558336),(1415,140753059487960),(1416,1585329197751697440),(1417,309521886338924840862301519904),(1418,1544788004811014176),(1419,114852565098911132782436397),(1420,3514697),(1421,9445602257235269116061),(1422,12987016787982039646225),(1423,8412584591855373484132),(1424,810733705034899477),(1425,3121493),(1426,40546159957512829663711936759556907028),(1427,940937193163764738970586939412),(1428,67101803230257777208451229),(1429,12752167078),(1430,117658348167263),(1431,1026919676791791668),(1432,114852565098911131373248581),(1433,1531305793096949828),(1434,134153036538020),(1435,9003029036947587162290),(1436,810716659719118900),(1437,134705074340055),(1438,12101573072442370629640),(1439,12101573072442370629657),(1440,66497856896837421320347788),(1441,7010605009111549714574),(1442,114852565098911131977130029),(1443,37783433354950489835978772),(1444,15200680126069894455316),(1445,107598936367221066481573956),(1446,15301681193),(1447,869298644079460514),(1448,103366240018453),(1449,1032498818955718821412696924228),(1450,1004421478589546630),(1451,14020088509750529646652),(1452,3023201),(1453,279807093712985204193264795680),(1454,1589827848435712068),(1455,31435650392705809076748320),(1456,34155881083315910609518624),(1457,12101573074642400837702),(1458,287231408701640696420439924756),(1459,287236244847695065249961213972),(1460,2924873),(1461,1932101420115869764),(1462,1098981675319574661),(1464,250093207781356229803022483476),(1465,139104597377217),(1466,16980443329),(1467,287233524321834030322677874696),(1468,12544222866020157857817),(1469,864776896871931929),(1470,954848893111279751),(1471,102762974748764479068676164),(1472,1540284404713824326),(1473,12986944724889839869981),(1474,14020088509751603241019),(1475,1482815),(1476,17614096576441723279861470218716069894),(1477,963862685005914137),(1478,3579082729299630407712),(1479,9002984002601855197205),(1480,9335065917328211706016),(1481,15571017941),(1482,1720571877821055070),(1483,66497856775239681491239059),(1484,62870636653085369849487502),(1485,29319919505397767626555414),(1486,1720443784515035223),(1487,7748434239113395339411),(1488,117108659953811),(1489,35062317171089103640510484),(1490,3579060210201176481821),(1491,963875884648546357),(1492,954868685393788981),(1493,2941269),(1494,1139548706582134946),(1495,15571001497),(1496,9335025395928627650713),(1497,66499000599473590939918484),(1498,972864940955279496),(1499,134155989688513),(1500,37783433305411991298629661),(1501,114852565098911132782731356),(1502,210018667282526),(1503,114852565098911132782338093),(1504,1724926491542208543),(1505,1855540226450571332),(1506,15571026101),(1507,623995531359238162279860240532),(1509,4612194984565888761904),(1510,36876406948852788856479785),(1511,127558449799321),(1512,12987016787981905698841),(1513,68010194893611054185111712),(1514,12953469100),(1515,4612194980716322717732),(1516,1720442133703827487),(1517,309521886338902317915691253780),(1518,4612235505416387600413),(1519,13356122247),(1520,37783101322570960462135344),(1521,108209708009454543634235398),(1522,6493974569610130817105),(1523,508958440778350630),(1524,1589822351347335190),(1525,562997787881807901),(1526,508954592151912470),(1527,1612349146718167110),(1528,210014103625815),(1529,1482918),(1530,59155838735741777242160202555335680068),(1531,9445602259984048185489),(1532,102763306875727298473205780),(1533,12544348967910376710169),(1534,5192923331761572817436508843057330),(1535,17181638837),(1536,140753864761559),(1537,4095582550115855319084),(1538,17181614233),(1540,37783211890433314655543316),(1541,4612068869479717904404),(1542,12953370783),(1543,210014909112414),(1544,210015110439006),(1545,262472003526792244406432153644),(1546,2150128559605231334346751075393563),(1547,3137893),(1548,1585320401457225760),(1549,37783101322570959992520752),(1550,3137895),(1551,17181712597),(1552,15101239489),(1553,54405499197283895496458262),(1554,864796143695233182),(1555,105565935476894),(1556,13134644792564009181252),(1557,16443228326),(1558,33249297403574080259014678),(1559,4169401061505098842134),(1560,134155519844545),(1561,123709488111797),(1562,13171538285660035973180),(1563,508945244021202952),(1564,123709488251078),(1565,7305658338148032249991),(1566,6896653167013176940455133813817412),(1567,1013430327178879174),(1568,7047444454062500708488),(1569,118761685827731),(1570,107606942200102011332231188),(1571,14020088509750529458235),(1572,4612068869479717904409),(1573,73753035317191152250495140),(1574,210013029638203),(1575,116009752346758),(1576,34155991750266805004320806),(1577,5192923329947593612037680822288544),(1578,14610330271413866733609),(1579,869298643609600157),(1580,4280059004100794302484),(1581,1860055373164904535),(1582,13171484235866900856880),(1583,841868142127126952721036771348),(1584,196820165500998),(1585,107598678058756990325923876),(1586,1612356293946572870),(1587,9445602257235269124253),(1588,15638233129),(1589,12101573076292473487368),(1590,7121298991500185829533),(1591,3166850113202627131669033295454382120826470417),(1592,140753126490280),(1593,864770297587703849),(1594,1135024764445753439),(1595,31435650392705808942235656),(1596,118211594469471),(1597,1458215),(1598,15571132632),(1599,846776246755106969),(1600,77681785940487368946647176),(1601,17181630677),(1602,761196308224704647),(1603,8781442908838572581009),(1604,9445872497404247711892),(1605,134155788288169),(1606,1044931881915850887),(1607,1724930340168572950),(1608,111225344864159682825683021),(1609,972864940955279495),(1610,3726665691837676298322),(1611,14227988564),(1612,14362214471),(1613,508960090045980734),(1614,4612194982366194303024),(1615,309520072839564499569741266961),(1616,124807187701924),(1617,12101573076290526912520),(1618,124806717800596),(1619,968371786755506323),(1620,119311306506264),(1621,1153027618216861757),(1622,123708011389076),(1623,968373436022988947),(1624,210014304976958),(1625,123709555220661),(1626,123708011618457),(1627,1873557925105778726),(1628,8191210148874247463057),(1629,864796144500588702),(1630,37783211921961261162004511),(1631,15975173135897138167840),(1632,114852565098911130903347229),(1633,1482927),(1634,1855540226450571272),(1635,119688268305299409180672066),(1636,725166961448943632),(1637,1612349146718314534),(1638,7708127775836839361551122316238918),(1639,2353026940507877405000005461770260),(1640,1359935),(1641,516135),(1642,1556643),(1643,9482639886412911157384),(1644,77681785949494569140953223),(1645,14130498728526183006240),(1646,11946737727),(1647,122057536045215),(1649,1585329197751697495),(1650,4612068869480053448724),(1651,210015110438974),(1652,4612122919274463871008),(1653,9445872510598051225709),(1654,4612077876679308206102),(1655,864788446912512165),(1656,1098983874342699156),(1657,118761685950535),(1658,684626311486185496),(1659,436899197338763296),(1660,1134986279256465449),(1661,954842291477291049),(1662,4612077878328240087065),(1663,6494006103054195196039),(1664,12953469087),(1665,12953493663),(1666,37782141889192951520952351),(1667,4612068869479718101021),(1668,972895731106332841),(1669,118757994471445),(1670,1585320401255530525),(1671,9335083925128846000287),(1672,287231409033736142290602426388),(1673,1026918033095172228),(1674,563012082606784560),(1675,841870561897736514734740119572),(1676,981897982156210240),(1677,13577871053491706593360),(1678,435807185773826451725500874887),(1679,1026940575633998021),(1680,134155989606553),(1681,633901773896676362166604251298),(1682,9298185897643912855619),(1683,12987070831176964505632),(1684,1711506404651393084),(1685,1711436585461653564),(1686,7748189990479801147633632612286495),(1687,210014908588079),(1688,972883633055670420),(1689,981897982156111924),(1690,77380587633871626241056925),(1691,20771479616327491572077834781940203566),(1692,59243416400319521383055493),(1693,1612345847981678639),(1694,139101174407316),(1695,13134604257418583777348),(1696,119687567288490562035482690),(1697,13577312602188096741417),(1698,1135026966690889852),(1699,725166958697775132),(1700,25636462686),(1701,508958440778514494),(1702,1612345847981465607),(1703,9003002018100078477460),(1704,9445872513900345000045),(1705,1612380483202383973),(1706,1878056576125411410),(1707,4612181467719021592608),(1708,12101532540045589946385),(1709,1585320401322639391),(1710,127557845696575),(1711,76170185763930494244798588),(1712,869283245211238428),(1713,118761684983879),(1714,58336611337101117405700117),(1715,13134604256868827963460),(1716,210014103388219),(1717,5111771402567281864138860839272596),(1718,981902380337037398),(1719,31435650401713008196976648),(1720,12544308438262912557124),(1721,12101532542244747280389),(1722,117110941851805),(1723,115154464449364470646194244),(1724,477899262766580139683649945621),(1725,12544736293421719396420),(1726,14020088509751603454037),(1727,73752887684684622807072900),(1728,77380587521253594587480223),(1729,1134993975838253151),(1730,122060220711078),(1731,37783211944483109401493536),(1732,37783211944482007742152735),(1733,4612181467719021535264),(1734,111225344864159681416372293),(1735,14942340134597927993410),(1736,14610298741271156064322),(1737,2292187139941215097370564656316460),(1738,8560320671284534255752),(1739,9445602263832808669344),(1740,13134604257418583777316),(1741,134153036538019),(1742,122060220809287),(1743,8264952076524132671509),(1744,1032479775865302696979031826500),(1745,959366236432547868),(1746,869294244891959444),(1747,1098984424098521116),(1748,12986944724889504325663),(1749,1589821251701473300),(1750,1868003),(1751,14161346694),(1753,287231409033736142291944603668),(1754,4501514514075646296096),(1755,227057339318334),(1756,13134604255219358924836),(1757,15200639581028193173524),(1758,4501501003276764282912),(1759,810731503327289365),(1760,53198639737299335484866695),(1761,8412399899736201928725),(1762,13134644787616005505101),(1763,130307430326404),(1764,1612345847780614223),(1765,1477290086164463684),(1766,196820165476431),(1768,8412526029114077519893),(1769,12544240884268098854917),(1770,114852565098911132446892085),(1771,138555311210687),(1772,140753864679577),(1773,139100368904345),(1774,1585320401456857105),(1775,37783212016548400826384464),(1776,725163654659670032),(1777,752169864831737916),(1778,972894631594852500),(1779,1535787953053016151),(1780,11946811551),(1781,1914091971019407408),(1782,881451091183207301929778053156),(1783,123705796796552),(1784,16980385945),(1785,549501283456499744),(1786,115465624502201871170781254),(1787,4501514520123631452240),(1788,1531279404817883218),(1789,3579060210201981886493),(1790,2924853),(1791,53199193144132843315757192),(1792,972877036053045401),(1793,20771540461079818391499963723638341652),(1794,118761685926095),(1795,508954589870039048),(1796,1720437186371264543),(1797,13826056329),(1798,981897982155882520),(1799,14899929301),(1800,5131994375935408803559223275454609),(1802,1013398437112578076),(1803,125906699329705),(1804,29319919527919614859411478),(1805,105014904504479),(1806,279807698175895011507852148768),(1807,14056855885013754445856),(1808,118761685827750),(1809,972875386315767943),(1810,77380587521253594587480221),(1811,139102516682905),(1812,972895731106504838),(1813,34155991763780352531103776),(1814,287232618070236221363242401812),(1815,2535581006341135292622127065735221),(1816,720662262310903941),(1817,761196308224704657),(1818,761195758468890769),(1819,118761685950662),(1820,12986944728738600329247),(1821,4169401061503622447135),(1822,103366241173652),(1823,1724939137402552390),(1824,25691629156803867679301638),(1825,792726454291046533),(1826,114852565098909482709688373),(1827,9334921795541790883988),(1828,484604630923350162772048779752244475830340),(1829,114852565098911131373051949),(1831,12987016787982039588881),(1832,1139528917520195737),(1833,12986944728738600050713),(1834,981897982155915292),(1835,9003002018649833898131),(1836,8302007694811383079048),(1837,1013431976379072665),(1838,9445872506202622533789),(1839,122060489294039),(1840,6678405983748827086872),(1841,111225344864159681416273961),(1842,1032478869281591418403330236437),(1843,7583957059),(1845,4058720597062372016160),(1846,990910129816969369),(1847,1008928926910234782),(1848,102767107094160415769903134),(1849,1360019),(1850,13826056359),(1851,14966907047),(1852,118761685762215),(1853,106115691282594),(1854,8228220739408004063368),(1856,1728702),(1857,9335065929974743187652),(1858,959366238378950809),(1859,1477256001303920708),(1860,557124100402668533282274451477),(1861,118761685328007),(1862,1008928925903593630),(1863,1013408882473533492),(1864,1720442135448633391),(1865,46246430547039911959314453),(1866,13577312604388730470447),(1867,77380587377136757579727008),(1868,10884056434532395089986),(1869,2150158270771006118235230095859718),(1870,12101532537847171039300),(1871,196823789428840),(1873,9445602253386978427037),(1874,9445602253386978402457),(1875,123705595469972),(1876,1013428674085724308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696085 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c46738c1d0c45 0x5ec21a88df1003 0x282427348d18986 0x20d450f81131323) (w 0x4642cd859f0c46 0x2fb45f3867116df 0x23044c989cb086a 0x1ad2468c8d10986)) (q (w 0x88c6d680c5175a 0x10343368e17020e 0x217c1e688d1159a 0xebc11c8211048a) (w 0x136c4e88cc3068a 0x4943658311004a 0xce45668bc6824b 0x234620a84e6879b))) (q (q (w 0x88c73d4bad943e 0x1b2c1078126978f 0x2f266d3890a824f 0x9143368bc70fe5) (w 0x27446618345071e 0x49c07580fd1792 0x49418881650d96 0x2d3c73d8a7a824f)) (q (w 0x30244ba4bc7872a 0x2f26261836d159a 0x36b40628b370529 0x19b470b87f30446) (w 0x23341e68bc9081a 0x84466189d10d96 0x3161888345048a 0x2f1c5ea82230cd9)))) (q (q (q (w 0x49c1a28211018a 0x3160128311024a 0x21e4092c9850e5d 0x49e2d089d515f2) (w 0x18621e6c1d71909 0x1c1230cc4c30dda 0x323c65847058e66 0xe4c38289570b26)) (q (w 0x49c474895f0796 0x29b4483861912c2 0x3141a286ad061a 0x2642093c347075e) (w 0x21cc2cd859f143e 0x44c4af8ce70aea 0x130c01e83cd1156 0xd1c1d7894f004a))) (q (q (w 0x186637680c5024e 0x339c2ba88fb10e5 0x3a9c455895f0c9a 0x5c21a83d512ae) (w 0xc644a7861910ae 0x49c1a383af068a 0x201230cc6ed018a 0x23a4382c0810b42)) (q (w 0x314261861911f7 0x45c1e588e88c33 0x1ccc2bd88ab1a46 0x257c64d89571be2) (w 0x255a4c8c3af120e 0x1d41ea81450a56 0x3c40eb8857086a 0x257c68a8958966f))))) (q (q (q (q (w 0x390c13d82dd0c7a 0x2025e4c02d006a 0x2cdc47d4bc19782 0x258430c8bc90216) (w 0x130c26d81271322 0xd1418c86ad14da 0x42e1a383af018a 0x49e4ac892118bd)) (q (w 0x130c61146198d8e 0x2dbc2ba48fb8472 0x14ac4af89851156 0xf5431e89570dce) (w 0x942618435024e 0x23ec3768239129e 0x2e044ab48fb818a 0x20ec3718af90e66))) (q (q (w 0x10d409386230c7a 0x23ec4b089850472 0x42c11c80250c32 0x2eac630410b818a) (w 0x10d44ac8c5f024f 0x1ccc371895f0c7a 0x5ec4ab8a4f12c2 0x42c46584c302ce)) (q (w 0xd6a085c0c5004a 0x1fd453f89ef10d6 0x38a1adc55509ca 0x1cd4751895f0356) (w 0x23bc4ab835b12c2 0x241c26181651436 0x2ce45a340e3929a 0x293c4ac85630dda)))) (q (q (q (w 0x194c4ac435b8d8e 0x1ce4371895f0c7a 0x255c4c28b9c8c33 0x1fd45a389ef0c32) (w 0x130c2b18b0b0dda 0x2cbc6f384e68c33 0x1b8c4c2863d12b2 0x130c30c89610e6a)) (q (w 0x232c4a684c306b6 0x94062810b01c6 0x272c68788fc804b 0x21dc5ec8615137e) (w 0x84421a86211072 0x27441a283af0472 0x1aec35f83110d1e 0x19c44c540c58d1a))) (q (q (w 0x38e4d88593137e 0x288c4e0890917a9 0x16ec4ff8b050c7a 0x25d2085c3110496) (w 0x38c70b8bc7159a 0xd141d782390422 0x31408589d11986 0x1aec35f83110d1e)) (q (w 0x38e11389e2818b 0x255c2c98805181d 0x18f44af86e30e66 0x1afc062896112b2) (w 0x9435b868d0d76 0x27dc45840258986 0x42e0e98964818b 0x8466fc84b31469)))))) (q (q (q (q (q (w 0xd6e2618a0b1bf1 0x319230cc0731a39 0xe9463f468f8ce2 0x23be3338294900b) (w 0x101465089e30529 0x9ec13f82cd159a 0x23ee0f883f0880b 0x2eea0b5c16b0e1d)) (q (w 0x1d440649099696 0x1b7c13f496580f6 0x3cc1c783349323 0x155c0e5821093c7) (w 0x49e09384e68423 0x30f24fbc67f0891 0x28d635f8bf514ea 0x2e0c536ca211bf1))) (q (q (w 0x130c46f89730aae 0x2ce642387aa966f 0xcd465287190c19 0x8ac54584048e33) (w 0x2a2e35f8cce880b 0x3a525a5c6711481 0x2adc30a4b6f9a5e 0xdc5194ab79586)) (q (w 0x186201bc6110c1a 0x196469b46198602 0x15b42bc80129467 0x15e641584e08adb) (w 0x20ae35f8e4909c1 0x2e06465839f1299 0x26dc5c1c52b0dc9 0x2f9e0fa8ea29793)))) (q (q (q (w 0x15e25fac63d1609 0x287c48e4579882a 0x130c56184f11006 0x13c62f484150d86) (w 0x1a7c27383270bf1 0xc9e3618a1f13b6 0x32406f8ea711bd 0x39403a880e923b)) (q (w 0x7bc49b8ea9028a 0x2f645d68872980f 0x5ec46f8c0711fa 0x14ac36184c3123a) (w 0x14ac7548e70923b 0xcb46f684df17b2 0x27bc26186c30192 0x219c4148a2f10c2))) (q (q (w 0x1b0c468837b1162 0x22c44338a2f0986 0x9448e802506f6 0xd3445f48d18dda) (w 0x139a5d6c025123b 0x2f5c196831f0be6 0x22c44308867145e 0xdec36184c30dda)) (q (w 0x23445d6831f804a 0x37c75388e08be7 0x9cc0124bad8192 0x167c21d8c2c84e7) (w 0x301e1a688c097af 0x9ce2f982731395 0x37c6e88ea711b1 0x1fba2f9c31d0192))))) (q (q (q (q (w 0x5040728a0100ea 0x30260f7893711ee 0x2ad42738b890a0d 0x21d42af854d143e) (w 0x168408d811d10e6 0x30245ec8ced197a 0x236437689830a56 0x37520bdc4c302f6)) (q (w 0xec42cf89e51466 0x2adc2ba8803076a 0x22e255bc6ed1586 0x17cc1bd817b069a) (w 0x925c4c0250d86 0x2e244e04c09869a 0x312c13c427384e6 0x166c55b4279844e))) (q (q (w 0x375255bc8bf0aea 0x103c32884e71646 0x2e2636186110c1a 0x130c1a686ed156d) (w 0x5c255bc0250d86 0x2ade0128ab7069a 0x188c2f3869f1069 0xc8415d80490c1a)) (q (w 0xaee36180c91c82 0xd0c53283af13e5 0xaec5c486b10bce 0x228c66f8b29044e) (w 0x19c421a85750b42 0xd3445f88a71142 0x2f74363863d0986 0x386c4be42bb8dda)))) (q (q (q (w 0x2adc15d80248643 0x17642e985cd0a56 0x9cc363863d0dce 0x18f42958c7c8577) (w 0x9cc01282bb180e 0x2a9457b89d484e7 0x1d4215dc5550b26 0x2a9402588671c82)) (q (w 0x1b0c26183d5008a 0xaee15d855506f6 0x9ce13983cf0e75 0x2d8a2e6c5951c71) (w 0x1b0c15d45d38fb6 0x85c46442bb86f6 0x105426b89cc8bb3 0x164c4e085e90986))) (q (q (w 0x1d465ef840889af 0x25f636180df02cd 0x275255bc4c31929 0x245449c85ef13c2) (w 0x34407080c30e86 0x28644e640c38aa6 0x2b8a2f7c4c3082a 0x130c20a84b3086a)) (q (w 0x27860eb83e09273 0x286660c83771805 0x2332571c5a10ae9 0x1d45ee87f301ca) (w 0x78c5008ea9105a 0x2e2457188ea9713 0x1ce429589730dda 0x315c5ee88d6980f))))))) (q (q (q (q (q (q (w 0xc8453d82ff07e2 0x1bb448f83c503c2 0x308c57188f49847 0x301c4b589b70dda) (w 0x3312603c273004a 0x308e338843513da 0x19dc52b4c4b896e 0x1ca42b083bb18bf)) (q (w 0x279443c8bbf067a 0x200c57c855f0a9a 0x1b0c2d089d51746 0x295a632c6ed01b2) (w 0x312263fc55f0a9a 0x45c6324c858706 0x21e4496834698cb 0x2b0c5f68af90472))) (q (q (w 0x33340328436925b 0x1f7c435861b089a 0x1fd43fd8a7f1522 0x44c08c8a0909ce) (w 0x10d4496859f0b36 0x1b0c26186710aea 0x9406c897312c6 0x1ce445687390dda)) (q (w 0x31b4190443784e6 0x23d46b0892d878a 0x26dc6428c6511ae 0x25fc48f896b116e) (w 0x942618c07086e 0x10de13989ff04e6 0x27d2320c6410cc1 0x10da0c7cd89031e)))) (q (q (q (w 0x1f444e46818d02 0x3240d5813f096a 0x130c5d18e190712 0x2f7446f43898aaa) (w 0x1bb449781e1125a 0x1e6433e8a4093eb 0x1e6601280e10e86 0xe043cc8c990ff1)) (q (w 0x46c08e818f06e6 0x164c1c489f511fa 0x943618503117e 0x30420c7c55502e2) (w 0x2d1a1c4caf910f2 0x130c3768b9d0cfe 0x27bc40d85bf0aaa 0x1e6627287f5143e))) (q (q (w 0x10dc3408b4b031d 0x15542618798831f 0x273434989808f33 0x19c42c98575086a) (w 0x26024fac9cb1303 0x63c4fa4ba38986 0x237a0c7c4370986 0x23f43358d47125a)) (q (w 0x139453f886b125e 0x1b0c26180d90aaa 0x1e662c9879893eb 0x2fb60e784b90b91) (w 0x206c098879913e9 0x130c2aa84e5143e 0x272a098c0d90d86 0x1a040c781311746))))) (q (q (q (q (w 0x63e21b8273004a 0x2e52139c1db1259 0x201c57c883910f2 0x1a061798e06886f) (w 0x13c41ad87010be9 0x276c36185e9082a 0x24b62618ac31006 0x27d62728a210b7d)) (q (w 0x22fa510c63d15b9 0x5ea18fc8d1063e 0xdec18f88b90be6 0x2e220bdc0250d86) (w 0x5ec45686ed0a56 0x1bb4571431f804a 0xc7c0bd88eb12e6 0xd120bdc18f1442))) (q (q (w 0x2eb4093431f84d6 0x10d415986c30986 0x14ac374863d1382 0x940bd89cb1182) (w 0x2346604817b831e 0x2c3432985e91515 0x2884468897312da 0x5ec06c818f0986)) (q (w 0x5640c248d1804a 0x2b8e3388aa095bb 0x10d455089f71515 0x1fec54887df0bd2) (w 0x270415984e70fea 0x25d24fbc4c31442 0x5ec4688b89869a 0xaec4d8417b804a)))) (q (q (q (w 0x26dc1308ae291a3 0x9446880250576 0x3a6215dc18f1442 0x16442c581611b8a) (w 0x2adc548878d11a3 0x1fec49685e9086a 0x25b42aa8df90fea 0x130c0b882bb12d6)) (q (w 0x28840bd80250496 0x24e44b942bb831e 0x3024510896d12d6 0x9436182bb01b2) (w 0x26e215dc17b031e 0x63c510817b09ae 0xc7a0bdc2bb004a 0x7ec37281450d4e))) (q (q (w 0x22fa15dc7130a56 0x286c59088a109d2 0x17a418e82bb114e 0x3a8c46b431f882a) (w 0x26da26bc91f0256 0x22dc26b80df09d2 0xc7e2f48415063e 0x514064805b16ed)) (q (w 0x14ac26bc1fb195a 0x63c18f80249273 0x234455b431f82f6 0x92c2f48435125a) (w 0x1e343fa8a91004a 0x15542618df90ff6 0x23f218fc31f02e2 0x45c11c8653181a)))))) (q (q (q (q (q (w 0x17a44968ad91516 0x105427387f51522 0x5ec06c86c30986 0x4c218fc025063e) (w 0x3a9446c4131879e 0x26c415d88b891a3 0x63c0bd831f1442 0x18f45a589be8577)) (q (w 0x234649188d0925b 0x24b4374852d1442 0x16ec28184db17ba 0x5ec0c780250dda) (w 0x236215dc2bb063e 0x248c2618a1b190a 0x5ec0c78a211362 0x4c401282bb063e))) (q (q (w 0x4c60bd80250576 0x18f415984351271 0x238215dc4c30e26 0x24cc21a8ba51d4a) (w 0x1b0c46082bb1372 0x4c40bd818f004a 0x1b0c4fb89ca82f7 0x288415942bb81b2)) (q (w 0x63c15d431f89ce 0x4c6012817b0262 0x24aa0bdcc1d1961 0x19c421a8a9113de) (w 0x89c1808274831f 0x141a0d2c07d034a 0x113215dc435086e 0xbec14a401d803a)))) (q (q (q (w 0x282c27344378602 0x24b60c68e929257 0x30c22880430891 0x24e619580448187) (w 0x1c5a4fbc36d0315 0x3644ea880b0eda 0x89c4d84717822e 0x139c36f841504fe)) (q (w 0x77c180892d028a 0x211c3d5889500fa 0xc840c786710fea 0x24b648f86c30986) (w 0x24b4505c34d116d 0x26dc37f89ff004a 0x4c439985a111ea 0x23d41db8d4a9697))) (q (q (w 0x9450584c3125a 0x1ccc4db86ff13fe 0x164c496cb4b0262 0x10d425a844e9697) (w 0x38d409f889d00b6 0x22fc46f88fd03ae 0x2c760e98b1c975b 0x18f4603c52d0dcd)) (q (w 0x1f7c5d18bac9813 0x37c5a589d5100e 0x11449680c9004a 0xcae012892d0656) (w 0x12cc67184df0185 0x1f7c40c832b12e6 0x1cd44ea880713be 0x5c45a5892d0262))))) (q (q (q (q (w 0x300c39840c3804a 0x163c2b08c1906ee 0x2eb40df8045076e 0x1f7c41c881910f2) (w 0x141c40389df15f2 0x5c426185031932 0x12c0248c508657 0x130c19589391c82)) (q (w 0x37c0648b4b125a 0x25ca061c0c3004a 0x130c06184df8576 0x30e5a581310e6a) (w 0xc5c646886f091d 0x9144df83450c7a 0x39440785ef14ce 0x22fc46f832b01e2))) (q (q (w 0x24b249cc97d0d86 0x178458e497d9746 0x24e25d6c4b905e6 0x2d2c496802512fa) (w 0x1cd426184df0186 0x941a68b4b0262 0x137e5d189728187 0x30c0988735125a)) (q (w 0x1b145e488be8187 0x4c406180d9125b 0x25f601285931273 0x112427084af0acd) (w 0x178a2b3c7f50fb2 0x69444a4b4b8a56 0x2d2c48f88f51362 0x159c2088793094a)))) (q (q (q (w 0x211c41c87ab15c6 0x29f44f688070472 0x1bfc36184c31586 0x167c2c480d902e2) (w 0x37c2d08a890b36 0x10d44be8671004a 0x69609885930186 0x14ac03e86811129)) (q (w 0x2f40a08e93007e 0x3640648a89034a 0x164c01280e101be 0x159a01fc97d0b42) (w 0x105457184351522 0x130c01f8a211172 0x30c09886ff0d86 0x9406c817101be))) (q (q (w 0x25f42cd859f0b26 0x30c4968130807f 0x69649c8024817b 0xfc2b3c4c30575) (w 0x32419541a5834a 0xfc01280d901be 0x26040d2403f834a 0x2f201fc4c3007e)) (q (w 0x26fa05ec025069a 0x9436185ef1442 0x2f42c9803f0186 0x10540c78dba817b) (w 0x130c5108df11362 0x22e420a8126831f 0x130c21a818f1442 0x30c01f80bd069a)))))))) (q (q (q (q (q (q (q (w 0x260401286c30262 0x20aa01fc4c3017a 0x200c3758a1f13b6 0x10542618ac309e2) (w 0x1bac41540bd8bd2 0x49e50f89db064e 0x2b6450286751451 0x17a405e8127106a)) (q (w 0x38421a84c3082a 0x28842f989b08263 0x2d8c33f8a04831f 0x2a2c09387db106a) (w 0x5820d2c4150bd2 0x4643a388350f12 0x2f410e81270226 0x130c19984150bd2))) (q (q (w 0x2f621a80d90d86 0x49c3ed8e87027d 0x10d426185e9082a 0x1a145ac85c6864f) (w 0x92c098818e8657 0x37c44d841318d8a 0x130c09881a51442 0x1b1421a892d02e2)) (q (w 0x3a240d288b88263 0x10d409888b71442 0x1b1437f84c3125a 0x63e29686e48263) (w 0x49a0d2c8d112d9 0x692093c5e9082a 0x2e9440181271442 0x1b142618435139a)))) (q (q (q (w 0x140c26d818f0b26 0x30c09885bb0d8a 0x153c1fa4131804a 0x23da0d2c1db1636) (w 0x1c5c44b43339442 0x2884578838b0356 0x248a12ec25d0666 0x9740c744f19442)) (q (w 0x13c426d85030246 0x10d42838803024e 0x37d212ec4c30d8a 0x290c4df83f30ce2) (w 0x97439086f91442 0x21e4272854509e2 0x2be450f81271072 0x130c2838803100e))) (q (q (w 0x10d406c86c30d8a 0x23b405e833284bb 0x13c2199c24b0d8a 0x92c3628911017a) (w 0x9742d083331b02 0x4c40918025031e 0x136c28186c50186 0x1b8c05e8a2284bb)) (q (w 0x94125825d12c6 0x2f606186c50262 0xfd4098c2cf14d5 0x136c033852c84bb) (w 0x2e52199c5030a96 0x22da278ca9113de 0xccc454454f80ce 0x17be53685be8667))))) (q (q (q (q (w 0x130c4e681271005 0x397430941278d8a 0xefc73d886f0cce 0xe7c51d81ed07ea) (w 0x103c4df88df125e 0x201c50f87df121a 0x26044e689491006 0x130c2c98127086a)) (q (w 0xccc36181710d8a 0x1e42093c0df017a 0x1ac2d08e5d13d6 0x225443788f50cce) (w 0x2b9c1df83c51cf6 0xe7c51d89b107ea 0x247c4a088d7064e 0x37c0938d791be2))) (q (q (w 0xc7436284c30192 0x972093c0bd0666 0x24bc1cf8a3b03da 0x2e943fc854511be) (w 0x1b1426184351302 0x49c05e83330d86 0x188c6698730824f 0x201c57c883910f2)) (q (w 0x3a5a12ec4c30a0e 0x23d408f83c519be 0x19c412e85890b42 0x10d46f8891f136e) (w 0x49e05e8333024e 0x22b46f884df12d5 0x14b2093c12704bb 0x96c644854b0baa)))) (q (q (q (w 0x28d212dc8a71156 0x20e44924327882a 0x200c40389db0fbe 0x2cbc55886bf0bd2) (w 0x130c49a895712b2 0xc9c58f4333886a 0x37c437f84c30666 0x38f43028a50864f)) (q (w 0x257a26fc6c5066a 0x184e4ab85f39302 0x1b8c261832709be 0x184a193cdf10d8a) (w 0x37c419384df8732 0x140c26d825b0986 0xfd442e83c684b7 0x229c451811f1722))) (q (q (w 0x2caa193c5bb0732 0x188c3988239075e 0x201c57c883910f2 0x10d419385a10a0e) (w 0x152c29688bf0ce2 0xcca193c8ab0a06 0x2ff2199c6c518a6 0x217414a86f90626)) (q (w 0xb3c19986131b36 0x1b8c26183f507f6 0x37c409c84df0d8a 0x96c19384c30a96) (w 0x49c05e84c309b6 0x1abc5cf412784ba 0x159c4b9425b8d62 0x49c4fe85930e6a)))))) (q (q (q (q (q (w 0x9761a78018824f 0xc0a189c127017a 0x79457383f9071a 0x335474b4327878a) (w 0xffe1ff8a088667 0x140c26d8a99070d 0x137e0938123017a 0x140c26d8a99031d)) (q (w 0x2f409381230d8a 0x8bc066896c817b 0x386c56682390cda 0xebc5234567875e) (w 0x137c189894d13a2 0x164c4ea8af910f2 0x23aa309c0bd13fa 0x330c4e883450ace))) (q (q (w 0x164c1888613022e 0x25344b980bd13fa 0x137c48581270626 0x49e4c089c2817b) (w 0x26ec189c4151515 0x49e261812689bf 0x2f22b3c52b0a95 0x3541894127824e)) (q (w 0x288445d88db1376 0x26cc54c85671c4a 0x24a432184c3024e 0x2f44b787350c8e) (w 0x2f43138b74817b 0x159e3178972824f 0x97205ec127017a 0x78452441278496)))) (q (q (q (w 0x19fe40d85be8c27 0x1a0654889ef133d 0x31ba12fc1e104bd 0x2602043c16f010e) (w 0xd4405e46af8c5e 0x1cc647182948e2f 0x235a3c4c62d1b31 0xec460147918386)) (q (w 0x255a394c72d0e52 0x3174464482b9532 0x234633c8c5e9153 0x1cc2471c6f911dd) (w 0x1cc639286671c36 0x1c8a477c7770179 0x238e1c9872111c6 0x26fa1d4c3610751))) (q (q (w 0x2cf2485cb4d0576 0x14e414a490d80c2 0xf6456745399c36 0x12cc2fd855b10a2) (w 0x18ec26185f29223 0x23bc49a882b12be 0x14ee07a853a8be7 0x2b92225c3110895)) (q (w 0x100c562482b8c6a 0x249635e8e4a91df 0x2efa130c62904c1 0x18a410c492d8d7a) (w 0x24e635c8dec8433 0x1c524a0c6bd1ba9 0x1ae45dd47158d7a 0x238e36688e292fb))))) (q (q (q (q (w 0x1d3a4eac21315dd 0x1aec574474f8d76 0x28e00680a293d7 0x11aa504c6431465) (w 0x1914468446b8c86 0x28a61098cf091a3 0x13a2519c6bf14ed 0x18bc2ba44e981be)) (q (w 0xaee31782ba8aeb 0x2a3a454c6291151 0x18c436d4a358c56 0x1cc636687308db7) (w 0xeca12cc1af04b1 0x1c6e343b38e0e 0x1acc27f8609115e 0x160419c86ad0e4a))) (q (q (w 0xe9408083350da2 0x1c1e3998c1e8c13 0x1862457c62b1541 0x1054136461983b2) (w 0x28e23280a284db 0x99a521c1e10839 0x394008426783c2 0x8e35c80228023)) (q (w 0xeca398c3930e61 0x10540b143b38c86 0x944261892102c7 0x26da128c4c309de) (w 0x18cc4c04921966e 0x237a523c8b7117e 0x294626189b71bf6 0x37a470d8acd0f61)))) (q (q (q (w 0x10d45bb4a6d8686 0x94620a86bf04a2 0xc4a490c921137d 0x19e434986f308d6) (w 0x1fd44f7872f0e5a 0x2014490431382c6 0x1bd45198313042e 0x141c39684310d26)) (q (w 0x58c3fa89df13de 0xc4e05e83cf0986 0x94626182511361 0x242c20a8b870625) (w 0x2d3452382510b26 0x2a6438b81710986 0x2f46ed8a5084a3 0x23d41888a6c8627))) (q (q (w 0x1b142c985a1123e 0x94452383130576 0x6426187171532 0x38c14a42518be6) (w 0xc4e39886a90df2 0x1b14218c7330dc5 0x136c0918c068a0f 0x141e28386c50a06)) (q (w 0xfc321864709bd 0x1c5e6b3803e89bf 0x130c313863d09bd 0x141e05e850709bf) (w 0x26c42c982bb137d 0xc841438312900b 0x139c2238da911fa 0x277c2a28a1f1032))))))) (q (q (q (q (q (q (w 0x10d44e687f91006 0x1b0c2c9816711be 0x130c4af892f136e 0x201431780bd09be) (w 0x1b1421884c30c56 0x26ca0b3c0bd09be 0x22ec6f889c31302 0x2f42618167007e)) (q (w 0x18bc45f41678a0e 0x59e0b382508863 0x1c64373813b0fb9 0x1b14202822b17ea) (w 0x1e343158716880b 0x105435f81630ff6 0x130c40280bd0986 0x137c26d8503080a))) (q (q (w 0x1ccc5824405817a 0x94426f8167080a 0x37f41984167817a 0x386c65c8b2884a3) (w 0x111e3798a56880b 0x137e0e581d11141 0xf3c36280c91451 0x59c2f984e7817a)) (q (w 0x256c31580248a0f 0xfa38bc5070be7 0x36445d87198c56 0x141c0b38dd10e2e) (w 0xc5c21b4717817a 0x140c60487168fbb 0x1c5e362850709b6 0x94402c6270dc5)))) (q (q (q (w 0x1b1428380d912b6 0x242e0b387170e66 0x242c45d8805007d 0x141c05e87170e66) (w 0x96c07147178d8a 0xf341f08321101e 0x286439740e383ae 0x6fc022858f0ac2)) (q (w 0x21e407188fd076e 0x2ac44ef8af91032 0x24bc4db88df0b26 0x10d4317862b137e) (w 0x5c428380c90986 0x37c05e87170246 0x292c6a440e382ce 0x26cc4e185930966))) (q (q (w 0x96e01f86430c8a 0x141c12d862701c5 0x18bc4af40bd817a 0x141c05e895b004a) (w 0x59a05ec7171be2 0xe6a05ec0bd09ce 0xb8c3ce40e3882a 0x1ac41a1416785d6)) (q (w 0xf360f7810c84b7 0x22aa1f0c6f7121d 0x139e3bb801906a2 0x29ba283c5e10b8d) (w 0x26822c7c0ed09a2 0x72445045e18e0e 0xc9c1fa887d073e 0x1c5e0d588a7078a))))) (q (q (q (q (w 0x228443e839f15cd 0x1c5c45181b3037a 0x13e238bc8a70356 0x3fc0c54805806a) (w 0x126405b490b8116 0xfea490c0a1034e 0xa52098c3f50262 0xd344b5492f859e)) (q (w 0x195425786849303 0x215a50ccbf108b2 0x3b45cb4a3381da 0x3c0098406948f) (w 0x2946212842108da 0x347c009840b09fd 0x11b6236800f0016 0x34ca536c1e911d1))) (q (q (w 0x3842537c56f0afa 0x34346a04a7783b2 0x213a53ecc190b8e 0x203a544c0e901f2) (w 0x29ec4194a8b81d2 0x2a3e1ce8e7b14f7 0x24840d08541034d 0x160469a4541813e)) (q (w 0x39ec1a446cf8d9e 0x2a4463d8ad89243 0x18cc3178948958b 0x204e4098b809293) (w 0xaea571c6eb1aa1 0x25cc15dc5750d2a 0x2b966cd89068aeb 0x15a2574c0fb15dd)))) (q (q (q (w 0x277c23345698b8a 0x164c15d446793de 0x2a2a577c95f0b8b 0x27bc4d54a8b81f2) (w 0x191445749ab93be 0x190c3228af2963f 0x112400f841e95e7 0x40c422401f889e)) (q (w 0x2cde0328d729657 0xd5e21a897906ad 0x2a444f78b070e55 0x164c2ba4b078ce2) (w 0x277c5488356967b 0x17c032881906af 0x2d3621a8ac10b8e 0x22dc5acc5c5117d))) (q (q (w 0x72c0e9887e96ef 0x324c54581409703 0x18c0144a8b83be 0x87420c80db0106) (w 0x18d420a8da08053 0x270c2598af28107 0x298e2918a6281b7 0xd1a5c3c5551365)) (q (w 0x40c1194b919cea 0x267473688da8467 0x2e5e2a285550aba 0x2e7e4ad894112dd) (w 0x5140728e8b0fd5 0x236c70a8141105a 0x192432189410706 0x3a042884ba38a42)))))) (q (q (q (q (q (w 0x36e31380da974b 0x192430a8e9f19a1 0x16243974bbb8c4e 0x2efe1a38a9d075e) (w 0x211c54889ef1775 0x26cc37389c301b6 0x36e2918df10d8a 0x262a5ddc5231cf1)) (q (w 0x2f2632286470c4e 0x22c44be8ba3170d 0x256c4ce89c30c92 0x31f45e28b931376) (w 0x1cbc43989e51792 0xebc11c85230c8a 0x1cbe06d89c71776 0x1b9c31389f30c3d))) (q (q (w 0x1454288842f0d4a 0x1914324872f0b12 0xebc11c85230c8e 0x2e5c4d9461f9776) (w 0x2794694870b1746 0x256c35e8bbf10e6 0x271c30f83450622 0x1924321852301b6)) (q (w 0x124c4d440db8c8a 0x1cbe20a8d668c3f 0x34a24f9c42f0c35 0x26741b6872f14f2) (w 0x18f41b48b6d1376 0x1b2c52c86e70fd6 0xd344ad43698622 0x147c3b88a9906d2)))) (q (q (q (w 0x320c3fb4b878c5e 0x147c39c85e30bb6 0x125c352850e8bc7 0x116c39c85e30dca) (w 0x270a2f1c51f08ca 0x178e2f1896f170e 0x178c35d8e0f1339 0x36c45d861f138e)) (q (w 0x147c23045e39352 0x13a2230c5e31352 0x189c4dd85e3882a 0x1ba451088db133a) (w 0x25bc39c8a1b1906 0x270c3238929069a 0x1ae44dd461f9532 0x189c31e8c4306d2))) (q (q (w 0x1b2c52c86e7087e 0x2a6430f895b0622 0x147c45d8493138e 0x26a406d84610b56) (w 0x118631789c286d3 0x187230fc5571339 0x1cac43a883708c2 0x27441a283af0472)) (q (w 0xc4432386450c92 0x1fde260851688c3 0x36f25c3c25d12b5 0x144c2c4851b0c3e) (w 0x236c35981c50a2e 0xd344b782731a02 0x187e32286491252 0x2e5e3248df31385))))) (q (q (q (q (w 0x187c47c81b90b32 0x189230fc95b170e 0x2a441e283470472 0xd342aa8b4912de) (w 0x10bc32386450c86 0x18bc3c94b4981b2 0x2c445b0881f109a 0x191422b845308aa)) (q (w 0x114e4e184b3130e 0x38a189c63d0625 0x38e32386430c6a 0x974189c4890625) (w 0x155c46d80e31376 0x270c25984530a8a 0x26743618b49138e 0x16242cc88f91c1e))) (q (q (w 0x2e5c217895b1252 0x127c24b802a81c7 0x15c73a87eb0606 0x34041a38319062e) (w 0x23e444c896f078a 0x6ac0dc81cf03a2 0x1184494861f01c6 0x36c45d83691366)) (q (w 0xe0c589402b9352 0x38e31d85fa81b7 0x432044c4790111 0x26821b4c24517e6) (w 0x71c3e383df05e6 0x325c344445386f2 0x11564d086e70c4e 0x115402385931639)))) (q (q (q (w 0x208433589a30d8a 0x1f343e789e5109a 0xbcc25c83df0f92 0x26640e581231342) (w 0x16cc21f445586f2 0x2ce222bc5110a26 0x332c4b388911522 0x325c4cd8a0303be)) (q (w 0x18f4135882d1342 0xc6437387f10c4e 0xd0c53382390d4e 0xebc22a4461868e) (w 0x280c4b38a0108c2 0x254c46981df1122 0x75c0a183690502 0x28f44d04369828a))) (q (q (w 0x1b144cd89a306f6 0x2f143738c7d12a6 0xd144b3823904d6 0x1d43f883191a02) (w 0xcf21b4c36900f6 0x268c56c883910ee 0x1b9c63e86c51336 0x265c11c826b075e)) (q (w 0xc6405d83450686 0x23c403d80750fe2 0x86c468445586d2 0x276c41c88c9115e) (w 0x1bbc2858803100e 0x1ae43868adb0d2a 0x209c6e284350ca6 0x288454c446190c2))))))))) (q (q (q (q (q (q (q (q (w 0x2cbc194895888f3 0x7340db88808c3f 0xf8e1f18a7a8c8b 0x27621cec39d0e45) (w 0x2f44aa4647801a 0x181411b47c992a6 0x224213ec27d04ea 0x2bc454c460580d2)) (q (w 0x1c1c48b47cd8e6e 0x189c62589a08f9f 0x1cdc36286e30c0a 0x23c408b81fd1122) (w 0x22cc3e787cd03d2 0x276c69f46058e0e 0x1c1c24989968f9b 0x105469f46058c0a))) (q (q (w 0x19443ed89db0f9f 0x1afc20a87231946 0x26b44d385d500d2 0x1b8c51086e50c4e) (w 0x224c39b8af10d8a 0x22d405e891b0716 0xf8c2498605017a 0x1cdc249891b15e2)) (q (w 0xd021c5c605017a 0x1ab453583e38ffa 0x2a622eac72107e6 0x16da1c5cdf10716) (w 0x181628a85130a7a 0x17da1f6c62f07d9 0x21d44ed8837049a 0x30443388bcb10e6)))) (q (q (q (w 0x93632986b90bd2 0xa36144828d0611 0xc26528857309ed 0x1cde26a8319018d) (w 0x2266204840b0a1d 0x1992494ca270e55 0x3242332c79d1086 0x9844a249878962)) (q (w 0x24f431e899b13b3 0x37c44d18bcf00ce 0x14ac65989671342 0xa0466c893a9403) (w 0x28044cb8a29068a 0xc442958cb317fe 0xc1c04e4a018d96 0x309c100845b0932))) (q (q (w 0x134c1f5819d0b6e 0x1c0c74582451556 0x376407982811276 0xd1466189d10d96) (w 0x265c023885f0622 0x28043658123122e 0x289e2e289a08503 0xa061408a011332)) (q (w 0x2662500c3790089 0x152c5d44a7b9532 0x23c41b48ba895b7 0x2c761bd804486d3) (w 0x22425a4c28112a6 0x156c46982f303d6 0x325c2cc83b71402 0x268c36286e70c4e))))) (q (q (q (q (w 0x268414089531692 0x303a5a4c455028a 0x1bb42cc866b13e2 0x259c530854b1346) (w 0x268414089531692 0x27bc2294a6188aa 0x1bb464b83b70e56 0x234c448828112a6)) (q (w 0x37c40f781f91346 0x5145308999150a 0xa2c4cb445388aa 0x115648b85890b42) (w 0x234a530c5fb14f5 0x50433580710a76 0x1ce40fb8999028a 0x29841778cfb12ce))) (q (q (w 0x279442686c70dca 0x93443988771336 0x18c414089531822 0x115464b89a1127a) (w 0x2b6c4d1445588a6 0xa044a9845308aa 0xd1c02787f088a7 0xf145018319105a)) (q (w 0x114c4788d0103c2 0x1154229836888ab 0x2662140c28112a6 0xa0429580470b8a) (w 0x1182140c9a10246 0xfd21b4c62b0bd2 0x1b92229c1f518ae 0xd3445944559856)))) (q (q (q (w 0x289c033899888c3 0x2b3451e89a28a77 0xdb448b82390482 0xc841a28223166a) (w 0x245e3658311122e 0x23c4530c5a10575 0x14ec49e89a1122e 0xd344b349179336)) (q (w 0x1ce4182889a94f7 0x22440f3834d12ce 0x23c43158c23096e 0x226e14088b30b42) (w 0x226c032805f0e91 0x25e4561882b08b2 0x20ec2cd882715f2 0x25146168bd713da))) (q (q (w 0x26744bb89a1192e 0x18ac2f482811166 0x2862415c999086a 0x2cdc15d87490b3e) (w 0x20e458c884710ee 0x325c4a2883b1522 0x20ac08981191342 0x26744bb862b086a)) (q (w 0x289c14088b31336 0x245c4a9853b127a 0x4660188ac88227 0x3a7229dcb8b1169) (w 0x20542d2482b88e6 0x13345aa8a1c8b4b 0x10cc22448158a3a 0x2ae248bcdc91137)))))) (q (q (q (q (q (w 0x10e43a1493d81a2 0x52513c0d101c2 0x125c21f4a858706 0x936316824c9573) (w 0x241c1cc86d115c9 0x20644f78cb09593 0x20c33f4adb8b8e 0x16fa572c4b30aaa)) (q (w 0x11941c84b499b56 0x2e1e426879296ab 0x275e208865913ad 0x2a62564c31d1591) (w 0x3143434b8b8c7a 0x194c31486710dda 0x219c41487ce818b 0x151454685f4972f))) (q (q (w 0x147c2874a8d8d32 0x2394204840b1747 0x383429085129753 0x2ea42d68543036e) (w 0x1174231840908d2 0x144a5d4c8e50816 0x239420584090a46 0x1dbc0e88e0d1777)) (q (w 0x117423184691752 0x15343874ba991ca 0x20644f78e089793 0x166471d4bd78b8e) (w 0x17d25f8c5431752 0x17a46fb8bfd8886 0x1fbc32986b918c2 0x301e37686270c7a)))) (q (q (q (w 0x1b2c3f78e4510ad 0x20dc60386e70d8e 0x21cc43a89db13ca 0x1bb403387ed1c12) (w 0x2e8c2c48493101a 0x150c5f8876f0a3e 0x1174231840908d2 0x1a025f8c8e50816)) (q (w 0x27bc658862f19a6 0x12cc2e38819180f 0x145c51885890ede 0x118c204846917e2) (w 0x2ea4472840b08ba 0x275e2af89d69753 0x2fc620584090a2d 0x1d1a604cdcd14ad))) (q (q (w 0x3792065c0cb01ae 0x30cc68c4c198a36 0x117423484631752 0x1bac1474c2391ca) (w 0x340c18885430d6a 0x2ea468c840b042a 0x308c3b78bbb108a 0x2394234845d08c6)) (q (w 0x18a4149428f8d96 0x20343f887ef0aaa 0x1adc36286c90d8e 0x115441b8d528527) (w 0x1fbc608862910ea 0x1b143638589101a 0x10245d187390a3e 0xebc5d48d190816))))) (q (q (q (q (w 0x118c149876f0ce2 0xa4e472846908ba 0x288431e8735158d 0x39541cf880c88ab) (w 0x6ac0e2865307e2 0x17ec2e3868505ba 0x117423184690966 0x308e423881911ca)) (q (w 0x215c5dd834f1089 0x301c611428f851e 0x1fb422a87ef0c5e 0xebc2038215051e) (w 0x1dbc3388bbb108a 0x2ea468c82931862 0x2394234845d08c6 0x2394205840918f2))) (q (q (w 0xa4e2598ada851f 0x241472a827304b9 0x1fc468188570d86 0x146c2c485b7108a) (w 0x16ec28985170a46 0x3464147840b0812 0x117423484631752 0x30e43b7427391ca)) (q (w 0x118c205840904e6 0x9ce472845d08d2 0x1722204c5550b7d 0x15dc27b44558266) (w 0x18f456345778d92 0x9cc2e28d6c908b 0x11a422e8463120b 0x378c3f74ba991ca)))) (q (q (q (w 0x368c31e837f0682 0x379437387f31bae 0x1c1c2928cb3101a 0xc4435a8ba90ede) (w 0x1fac10a80250fe2 0x9cc6b6840b080e 0x2394234845d08c6 0x1fce31786cb063a)) (q (w 0x1fb63f980670fd9 0x35b43f685c50edd 0x11a422e846304e6 0x1aec1f347ed91ca) (w 0x17a4274801487cf 0x34643f78a1b082a 0x1fac061803f1442 0x2f440687ed10ae))) (q (q (w 0x117423182731ada 0x2a6431788e508d2 0x11a422e84630ede 0x130c35744e991ca) (w 0x117423182731ada 0x13a627488e508d2 0x174e25980830ba5 0x58c2fe832f1201)) (q (w 0x1b0c50f89db13ca 0xc8c38645fd882a 0x276c4f2869f1192 0x1af43768945106a) (w 0x9cc6b685e90ca6 0x1fb442b846908c6 0x1b2437f88450fde 0x101c22e84e90fe2))))))) (q (q (q (q (q (q (w 0x3a0a191c21511ca 0x171434fc76f0a4a 0x102c2038323101a 0x117423182731ada) (w 0x13a43f888e508d2 0x14942bb8a848647 0x2a443b7850506d2 0x19c44a28a410576)) (q (w 0x35b4205840707fa 0x11a422e846304e6 0x1fc43f6885711ca 0x2034191863509d2) (w 0x1fc436488450fde 0x2394203845d09d2 0x2ea434f4215842a 0x118c2038469042a))) (q (q (w 0x1fc4472840b08ba 0x1dba10aca9909d2 0x11742318215120a 0x299210ac8e508d2) (w 0x1a5428543238ce2 0x1a4c346857886d3 0x101e38583fd8d2a 0x117607380f7102d)) (q (w 0x118e03b8071102d 0x11a603a807b102d 0x1c42274c43911dd 0x1a745ed450593ca) (w 0x1aec3a283310d2e 0x276c4e284e08a17 0xd5a2bbc6bf143e 0x17221abc06500be)))) (q (q (q (w 0x13f22bcc4ad0ab2 0xe440244818902 0x2e424d80ae89fb 0x315a34bc1f10937) (w 0x1654617469f85fa 0xe401a8c188d5f 0x2b3c4174039899a 0x2f5418b82948e8b)) (q (w 0x15c434b800a8edf 0x15c400546978afe 0x75c00847eb8afe 0x1fb62d38e5e8023) (w 0x29423f8c5231789 0xb3461d47f38b62 0xb3604c85b50a82 0x27022a0c5290281))) (q (q (w 0x21d441b89451716 0xedc37389cb1962 0x16d6383852b0b42 0x14ac7078e8b19ad) (w 0x51403a8a98900b 0x3a4406852b108b 0x23fa482c70701f2 0x26bc48281e30b6a)) (q (w 0x16ec37289ff100a 0x3e4074880d0a56 0x201440a49058e0e 0x3aa447f85b5135e) (w 0x1c1c29586e5120a 0x16d44ff86e48b6b 0x16122dac52b0b76 0x361a2c2c45b08ca))))) (q (q (q (q (w 0x30844a648058b26 0x27163768bbc920b 0x286e0628cab1a29 0xdb41d781a90e19) (w 0x286c16e83fb07f2 0x286e37686b90ca6 0x34ca282c5051091 0x29ca25dc4bd0976)) (q (w 0x16d43e444bd8c7a 0x1b9a542c96112a2 0x1b1c2958acf9716 0x222401a8e589717) (w 0x1ec16e82f304fe 0xbbc6ae8be09753 0x25341308ccb0472 0x14ac4af86290e26))) (q (q (w 0x22a25ddcb8b12b2 0x1ec5d4827b042e 0x332c11c8bbb126a 0x2614329862904c2) (w 0x256429586b912be 0x2ea6389894d1716 0x258452787330dc1 0x2e2370c52b1752)) (q (w 0x254a019c1470066 0x263407c8711172e 0x1ec0fc8937028e 0xbbc17989351112) (w 0x189c295895f0ca6 0x256474786b90dc2 0x2cbc7014b979716 0x3e40788953131a)))) (q (q (q (w 0x2ea64ac86b90192 0x51c03b8c9f1111 0x2ea45cb86b90a56 0x3a3c2a289590ca6) (w 0x2e5e5c586e10c4e 0x22244c685050909 0x2e5c282c1f903de 0x3a3c5c589590ca6)) (q (w 0xf9a5cbc95f0a8a 0x286c4ac43fd87fa 0x253439c85bb1506 0x257c7478b8b172e) (w 0x2ea660b8ce6972f 0x25142178e5b12a9 0x239c4a6826118c2 0x3a3c5c58959172e))) (q (q (w 0x22240fc8032972f 0x2f2c25284b705ba 0x1bb45cb85891bee 0x194c033893500f6) (w 0x189c5c589590a56 0xce4af8e8f0dc2 0x254c012826d1269 0x310a370c62712b6)) (q (w 0x3a2c42b8b97887e 0x2ef621f85129777 0x2e0c60f86a5021a 0x2eec0a181450ba2) (w 0x2eee2d580330a56 0x1a9c4c6814b1389 0x14ac38986e7129a 0x2e2c4ac86b90b12)))))) (q (q (q (q (q (w 0x213424288888297 0x23a443488571926 0x50465e8aa501d2 0x24142e8898d12be) (w 0x25540a586e1180a 0x1ae4019852b1776 0x25520a5cb8b12b2 0x28fc42b8e8b0a02)) (q (w 0x3a9c0a280c901ca 0x257c4be8867145e 0x14ac0a5816503de 0x2e2c4ac86b90066) (w 0x219449a414b8dda 0x1c403a8889165e 0x5140728a3f10ae 0x14ac0b281ef1d4e))) (q (q (w 0x274a280c0331716 0x215c4f78aab19a2 0x50445880e910c2 0x301448285d1131a) (w 0x1404465856312a6 0x1bb42c480330a56 0x2e2c4ac86530296 0x2a12019ce8f12be)) (q (w 0x1a2a0a5c6ff0d8a 0x21a442686e90c4e 0x194c4c685630e22 0x232c179814b12c2) (w 0x7e40f784a51112 0x239c2ef85db129a 0xcc5c589590a56 0x2a0a280c95312be)))) (q (q (q (w 0x256432985bb0a0a 0x12946ef45059716 0x1ba431385051696 0x254c35f80330a56) (w 0x258432985010a8a 0x52c4af8b8b12b2 0x984630414b983e 0x141628a842f0a03)) (q (w 0x98431489851541 0x1ccc4b0850512aa 0x52c4af8739129a 0x14ac5c589590066) (w 0x52e1778e1c8067 0x1f3a282c821105d 0x18a435f84b30e8a 0x1b862a5894c8bb7))) (q (q (w 0x383a3a2c2ef0ab5 0x74473588658b12 0x239e2598aef12aa 0x21d441b89cf18c1) (w 0x18f44ac88651962 0x133447388ab175e 0x152c4a6895f130a 0x258457789550a36)) (q (w 0x23a4533845691cf 0x253447383af076e 0x258428d84cd0a96 0x3872473caef12aa) (w 0x18bc465855707ae 0x241645581d10966 0xb744268d1b0579 0x12cc5888e1d103e))))) (q (q (q (q (w 0x256432885da931b 0x154c39887251b1e 0xe4c048898d0a8a 0x89445581d1120a) (w 0x20fc22b828f0a46 0xa5c35686b30632 0xc8424483430c5e 0x23a4533895f130a)) (q (w 0x253c48383af076e 0x2554527896112b6 0x246473895315de 0x332c228888f0081) (w 0x276c5488b191092 0xa3e3178827105e 0x4843558d9d10c5 0x403280d70e4a))) (q (q (w 0x34fc10f86510006 0x1afc2f4828f18c6 0x25645978297074e 0x258448383130642) (w 0x18bc1258955149e 0x162457788e90ce2 0x1e2c3c185450b32 0x253c4ad89150eca)) (q (w 0x19c40488e6b0b2e 0xe47389530966 0x2784008875b1131 0xc455852303ae) (w 0x2bbc4aa89070a8a 0x39ac2cc88e90b12 0xe25986710122 0x1a5452b841109c1)))) (q (q (q (w 0x27bc30a8d690d1a 0xb8c40d8819143e 0x18bc70e85c905d6 0x19c4735859719ee) (w 0xc46540d78966 0x256c4a780d70aae 0xe04888e712a6 0x22ac44485230409)) (q (w 0x72c0e881d31196 0x244001895e8123 0x176a001caef12aa 0x16640dc8a9b19d6) (w 0x232c40981a511d2 0x257c35f84b3118a 0x28844558959165e 0xc4a687351bb2))) (q (q (w 0x258448388e712a6 0xe5778955149e 0x163437981510fcd 0x1e4c17382df0cca) (w 0x10cc071868511de 0x213409a804b130a 0x105420b84110eda 0x2afc412881b103e)) (q (w 0x18ec2598b1118ee 0x253c590855712be 0x24d4036812312b6 0x12e46581c50006) (w 0x24628d83510dc1 0x254a082c0070209 0x25544b0804b0122 0x12e001893515de)))))))) (q (q (q (q (q (q (w 0xedc4af89850e89 0x148c2a5894d11d2 0x18cc577895512c2 0x1b9a048c003126a) (w 0x2442d88a510c7e 0x383c7028a6f09ee 0xc52784cd10ca 0x258402588ab0a46)) (q (w 0x398a048caef12aa 0x18cc4af89850966 0x2614259814a8243 0xc49a863312be) (w 0x148c2a5894d0396 0x25544b0804b1156 0x2444a9855715de 0x6ac70e404b9196))) (q (q (w 0x17541fa82dd0a8a 0x18cc3338e7b07e6 0x26140018935149e 0xe7c39a895f0966) (w 0x24648389610096 0x2a6c47481db1491 0x12cc048871f0dd6 0x22ac025839f12be)) (q (w 0x293c4b087351bb2 0x2efa025caef12aa 0x2a72048c99f0472 0x145421786230472) (w 0x2a444f780910b12 0x139c42385230123 0x25344af89850242 0x18cc57789550096)))) (q (q (q (w 0x1b9a025c003126a 0x12c001863f149e 0x139c5b9894c8243 0x293c31f81210a46) (w 0x258457789550006 0x124c4b040038096 0x1f22025c00312ae 0x255c4b0804b0e0e)) (q (w 0xbcc14d40038006 0x48628f8a448097 0x11e20a5cb230881 0x158c6ef41518e72) (w 0x7d444488cb096e 0x257c3298a1b03fa 0x256435c87390c4e 0x1b244a9800302a2))) (q (q (w 0x1ce428f86e91862 0x1b242f9895282a3 0x255454c86c712b2 0x168453641a582a2) (w 0x18f44ac82bb1436 0x1ce4001895f1532 0x2eda0a8c15112aa 0x11320a8c151034a)) (q (w 0x2ff450241a58872 0x21844338a911052 0x145c4aa421f8bd2 0x174c0128589085e) (w 0x25644a9863515ca 0x256c35286c70d92 0x10bc3fb428f8006 0x155432985d307ce))))) (q (q (q (q (w 0x184424181188537 0x340208cc22d0c1a 0x162421785170d66 0x164c4aa859911d2) (w 0x1ef43db835285bf 0x253c3aa842908de 0x18f412583cf12b6 0x5444ab858d0b2e)) (q (w 0x2c9415a840485cf 0x71409788891196 0x20842e48bed0356 0xb9c328870b10d6) (w 0x148c45586bb120e 0x256431e828f0dce 0x254c2aa86ed0536 0x164c4aa859911d2))) (q (q (w 0x255c4af84b30b12 0x113a097c00302a2 0x20ec58c882108aa 0x179c4c2862f0c36) (w 0x4ba173c95f0966 0x22ac16f82e70232 0x256431e86e70a46 0x1bfc4a985550536)) (q (w 0x257c14780030dda 0x255c2c989550b12 0x164c4aa8e0f02a2 0x4660a889570b12) (w 0x4be2df855512a5 0x21e44aa88211726 0xc3768c0f0b8a 0x194c6fb428f8966)))) (q (q (q (w 0xa3c313863d12b2 0x12cc00186ed0232 0x4660a8895712be 0x206c22881330b81) (w 0x1e3c31141338fb6 0xa6e3198b3f051f 0x257c0a885c512ad 0x4bc2918e3685bf)) (q (w 0x20dc4108623085e 0x306c43a887904a6 0xc3768985181e 0x4be4af84b30c76) (w 0xc37685551551 0x273c14d42e78966 0x18ec4c28c1b04a6 0x146c266895f0966))) (q (q (w 0x4bc45582e712a6 0xc49a82df12aa 0x4be0a8895712be 0x145c21789850535) (w 0xd0c1a386b30472 0x257c49a88ab078a 0x25542cc88e90b12 0x5444ab812f0b26)) (q (w 0x20b4509840a84a7 0x78450185110176 0x255447482530a46 0x4bc2c485930b32) (w 0x241c0a889570232 0x1aec2618db28233 0x2b542df412f8aaa 0x2e920a8c6bb0aaa)))))) (q (q (q (q (w 0xb9c4a94253878a 0xb7e34c8d768537 0x194c31a8df912fa 0xb9e35d8959165e) (w 0xc4e633869f15cd 0x274a1a9c1570305 0xc6c06343e799b6 0x1b4c1848d328853)) (q (w 0x19402f87428613 0x66e0fc819a88ab 0x19c454889ef1179 0x54e0a9806e88af) (w 0x145a237c4b9154d 0x27cc28744838d66 0x3a32244c4c10d32 0x10445bf44e188b6))) (q (q (w 0x176e1da879c8bab 0x17ce2cb84a70b7d 0x19ec4e684cb0fd1 0x1f3442444cb8b26) (w 0x18ac24286530c77 0x1cec641469f8d72 0x9843148a048d57 0x1b8464589588dc3)) (q (w 0x13345d18a99085e 0x1cec4af894d0d92 0xc37f8c830232 0x276c61446e1930a) (w 0x21cc3178959081e 0x172c608830909ee 0x1b842c485a70b56 0x1b24266895f0e76)))) (q (q (q (w 0x320c00186ff0232 0x172e07f8a328613 0xef2370c5991ca5 0xb2c6268a5706fa) (w 0x1f0c376872d1456 0x34082472d8f7a 0x169c2d58d32820b 0x1cc62b88adc8b57)) (q (w 0x2d023aacc5707e1 0x1d6e17e830318ae 0x353a184c51b0611 0x36a3b2c6d3084a) (w 0x36e376855d0d7a 0x2cc05b81eb0125 0x276c4f289008167 0x18a431d86868f17))) (w 0x194c30f463b8ce2 0x187e4ed8a1f12b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12080611380),(2,1769950938648330244),(5,119860593524869),(7,119860593524871),(8,8191345248066774179987),(9,119860593524883),(10,702641815212294172),(12,1376296),(14,12101532525202183069701),(15,812186592599971418776158175302),(17,37783101282034714921107488),(18,6235476935654773530676),(20,15385039450175134900229),(21,876630),(25,123707138973748),(27,73753035317191154599231637),(28,118211795525765),(31,6235476935654773530689),(32,1324083581899038729),(34,436884902009806879),(35,119302783664152),(37,508954591010955281),(42,13826056335),(51,1843241),(64,1720443782971269151),(65,15385147569556373119061),(66,1139548705978130594),(67,3166850113202627106908418604445470220431294481),(68,9887945740058032709636),(72,15237983500608685850728),(74,118761685926022),(78,4422080338314117699579800034803847),(81,8191286701821508419719),(89,4219246330294658315468693994274948),(93,14497276051),(94,16979255381),(95,963853888912891957),(97,9482387620504831451221),(98,563012082606768176),(101,14942245541958624911366),(102,508962289538809894),(107,2292174757820812967930894626570272),(109,4612122919271846379549),(113,13577312605487772336169),(130,810733705035423879),(132,954862087519273109),(133,1585320401322909713),(134,954862087519248519),(135,1026939476591943827),(137,125358553358420),(140,12953485364),(143,869283245211238424),(144,123709488251087),(146,1720474020010770484),(147,3557105689),(149,869283249036984348),(150,287233524395634517416398233620),(151,37782510954693660795731988),(152,633901773675207332047424340128),(153,1029997548335838108322143698969),(155,972883634532098201),(165,14056873898312282120217),(168,37783433305411993446514748),(169,163420175329391131706479656964),(173,7084410007501344563347),(174,9224371956933029240979),(176,108209708009452894366793751),(177,1531279404348096532),(179,15089945617330784911409),(180,1134986279256858705),(181,309521886338942854160829792316),(184,548888),(188,62870636581021727692275848),(189,197369921257534),(190,73752887527039391577047172),(199,9445831967208034173080),(201,4612122919272450531357),(203,9664471121),(205,1013428674756812945),(210,1477237856945635335),(212,209465354625086),(258,972870438781919377),(259,197370525392990),(260,9482599337520234963080),(261,623991905946860888497117528197),(262,120960709206164),(263,10939957300),(264,34155881083312062117453853),(265,134152566628500),(266,80273342496881),(268,13134644792563807461417),(271,115154464458373869125541969),(272,10773348923201055662084),(280,8707908163811694452869),(281,1031441424804364421),(282,1026915284316102788),(283,1026919682631049348),(285,59156568563266547544185103954687098884),(287,1324083581899038726),(289,8265100717857529208985),(292,95668787273862),(294,563012082607046697),(296,107900909315475872514605076),(297,999917878962036895),(298,11990861078954968186946),(300,389300641935232441916208542080267184160785),(301,1859774),(302,11274723353),(303,1153027619224281241),(304,1616860993286873153),(305,711654512695975969),(307,7121289982101236686996),(310,454914145738465321),(311,9445746396616225054880),(313,968354193227153521),(316,604184865318429917036764512392),(318,586837986777181534616590286980),(320,14228332628),(321,990910129817165977),(322,1769972931565568044),(325,999917878961832098),(326,102816216842384),(327,1481744757524316198),(328,15906668685),(329,508960090515554336),(330,102266259734690),(332,1787954343518199814),(333,7822230197314693873716),(335,107598678058756990325727277),(337,307042983687519092713074475045),(340,210014908981327),(342,31435797944143149395132424),(344,125906229502109),(345,1135032458745126981),(347,972894629648474259),(349,7584071767),(358,4543789646985221830505886540431495),(367,115154464449364470646071364),(371,6896583820305756195725442808455220),(374,79169199677481),(385,869296994543485073),(388,118211795648564),(389,864796143695265936),(393,9445602249538553487505),(399,6896653166710244252571496797061140),(400,94569342714015),(401,1612350795985731671),(402,37783101282028116039114769),(403,9445872482558760181905),(404,7221379653189542463486212480466964),(405,279807698323500492044639010848),(409,9445872482560639352992),(410,103366241058964),(414,1720443782971244575),(425,56826413324834500674486412),(427,1022569908136987775326440595465),(428,118757524668449),(429,454914145738465302),(430,309520072249205632218578780192),(431,130870721258093759498174490),(434,544759509646406076895413289100),(436,1540298698364862486),(437,75564874335441879278280861),(451,9335061425275536941208),(452,188574633697374),(453,16980385985),(455,851279847053607069),(456,138555311210682),(457,1139514621251829917),(461,287234733948715503539704086596),(462,9445872506202152771757),(464,8117540287063797440645),(468,7084410015749225414812),(469,9482599337521778466964),(470,15053034108739421585474),(473,56494725401866776300593043830074408966),(483,869299742987010207),(486,68009899583546597808709767),(489,972894628239089817),(490,4612122915425703477313),(496,77380587606841232384024780),(497,9445602264933595496623),(499,37782400143611083771740192),(502,1477242806023618628),(510,37782916828106975731163218),(511,32039855016569794759639046),(512,7084364957209204359196),(514,67101729398244386517786769),(515,940872213068883037126799360085),(516,12987070831177568526416),(517,950348591616016516),(518,12617949317),(525,1878069770868924493),(526,999905231423930527),(527,11953940565911115702276),(531,125358554316997),(532,945858736420978835),(533,125358017388676),(534,125906229428372),(536,10201407512),(539,837766848812695697),(543,13826056326),(544,12544240884268098887705),(547,304565289076457720656460890156),(549,125906229338245),(553,77379554359468629844836509),(554,1787965337627672585),(555,1860048775490879550),(556,15053020595190753755202),(558,7896021699202881994838),(560,954846689523933237),(561,7895895594564756512854),(563,227056131227735),(564,7895967656007152246870),(565,279807395833728110513388732462),(566,604183656060532902276514807956),(567,106389641527148872808505361),(572,17181745377),(576,73753072152125359902728340),(577,122060220711091),(578,13577366650332836798481),(580,108207052182773762571960403),(581,32038674249289998237229062),(582,13577312604388730724423),(583,1044928033289609351),(585,16980386007),(586,128452427041132916653998094),(589,7637744768020833730696),(597,170159960956085300133604519592278347857964),(605,8302016732799110881332),(606,1153047413789106329),(613,56826748429743767002486871229150052356),(619,37388918859816248543101238050267119684),(620,563012082606784572),(623,702645111263600673),(624,123160269267102),(625,1531274456545656852),(627,98967322034241),(628,32039670540121858879578116),(629,287231408959917638049996210196),(630,4501514512425909108806),(631,454910297111822356),(632,227056735289438),(634,309521886338924840860489351197),(636,990910679573102740),(638,990910679572848773),(640,563012082606850113),(642,2924897),(643,279807698175895012607363776544),(644,1540278906819698713),(645,37782326446705681499455508),(652,123709958054101),(664,12101573076290526978065),(666,126941712488478997090025498),(668,95669055668383),(669,963862689435271233),(672,117108727029908),(673,711649014467035166),(677,16980312257),(679,83569326497816),(685,34156213156237184156024880),(688,210013029621791),(691,12885762112),(692,2515281262251981731506388558430236),(694,1013431426018943123),(698,105559425212480),(699,126034354072506568653963300),(700,1585335794821341216),(706,1135030266232430748),(711,1139529467276009619),(722,2150173131189928875084353894891550),(725,8302039254097393516596),(730,1099002018431967356),(738,7584096343),(741,7859123709654858776628),(742,12986944727638753157151),(745,4612194980717128228934),(746,12544308441011288948813),(747,1535796199994228823),(748,13134824938198975479909),(749,15089914069593270730796),(752,139103321325652),(753,309519165813126866774692110365),(757,130307430383788),(759,30528956037008634526974032),(761,193520556802127),(765,13577312605488242499632),(766,1032479775680835256241130979381),(767,4501442454832206561312),(768,1531279404817883156),(770,8265114240752717185182),(772,139102516584605),(773,1720443783642538046),(775,1062977070777794724),(777,1153027620096696473),(778,210014909112382),(779,15369699497),(780,6383334645262242160775),(783,69290634115374569810721048154618626068),(795,972865490711093383),(797,4280153591238915293232),(800,277331515939669825596911108140),(802,711647910324084761),(803,999917328870785171),(805,210014103412795),(806,15089828501747556081668),(807,14020088509751603191861),(816,13429734148748914294828),(817,307042983687519092713074475052),(818,307042076882518952194490089516),(821,1711436584387518493),(822,12617949348),(831,1873550777609060432),(832,1860048775491076134),(839,1612356294147899462),(843,4482939943200919493154118489407621),(847,4612194980715181907985),(849,1022438075987951764),(853,1135030265829826752),(855,4169401057653117149206),(871,9445872513898264404125),(877,115154464471885767787716649),(880,1585320401322631193),(894,12148048020),(897,972895731106242695),(898,562997787680579615),(899,16980386005),(904,1711436585126035516),(905,127558449897625),(906,14020088505352482988085),(907,77380587377115861690359832),(908,6235476934005506089025),(909,77378373745327714468077713),(913,1153060608667254972),(915,12618009843414641926169),(916,945823065719922027822490066988),(918,63473172362401890795986598423542865950),(919,13134604256868827963477),(920,66196547657539709675143308),(923,118207835963539),(926,1751936540138848260),(927,869291495844470845),(928,1751958533056086060),(929,1787965337157812228),(930,279807698175895012606357258281),(931,1823994134176776196),(932,1842008532686258180),(933,9924825742699498405954),(934,126035017979635242799374362),(935,15385147560759206117436),(936,896314193254432900),(937,13577312605488242360365),(938,58337681351883070110957725),(939,3547445),(940,1711436585461653596),(941,4462608011159476633745091311313036),(942,3318025),(943,14315015698960621871108),(944,972877036053012627),(945,7010478906672380321934),(946,8449599695888791535749),(949,12138101729434332725256),(950,3547417),(951,106114550431906),(952,122060287959187),(953,1153060608667254963),(954,3547421),(955,11274821685),(956,3547423),(957,3350817),(959,3252517),(961,3350821),(963,3252519),(964,13134604257418381959204),(965,126035128867289459990233148),(966,3481957),(968,8264843959344669401113),(969,500916249433740747871160036878566971506754),(970,14352044320389790793794),(971,1585329197751713884),(972,37783212016542352371523604),(973,1819512527466643500),(974,1842030525603495980),(976,119304528494616),(978,3350833),(980,262463237744553761983627837444),(981,13577312605488242237457),(982,32519705020853701596584455240803633361169395597356),(983,83572548050968),(984,1099004215777730733),(985,563012082338611285),(986,3252537),(988,1139516821349040288),(989,114852565098911131977089069),(990,14942340130748496445506),(991,1032479775865302696979031826468),(994,118208238657672),(997,4501514520123631476830),(999,13134604257418583777365),(1000,3547457),(1001,12953444521),(1003,968391031027835033),(1006,806241651421102225),(1007,3481929),(1008,1481741458586779686),(1009,1013428673951506580),(1010,1153049062989807768),(1012,14610298737421724516418),(1013,995412629462950021),(1014,123709756735703),(1015,1026900988382969956),(1016,127557778710681),(1017,69219231389185426411004063),(1020,35062427851553545898213396),(1022,1153027620096827559),(1024,4612194982364583542822),(1026,37783211944482009554321440),(1028,954848886466486293),(1030,1134987379439861884),(1031,80273342496880),(1032,12987070831177568067609),(1034,118211795427462),(1035,963850593599782998),(1040,3514721),(1041,12986944723789992796192),(1044,3449189),(1045,1477237858623922246),(1046,118757994471557),(1049,1139516821281816738),(1051,3449191),(1052,3481959),(1055,1819512527936544812),(1056,2271899778577775274351287710793772),(1058,1013428674152833159),(1062,3481969),(1063,1008886589873487968),(1066,76170628652454438862200956),(1067,810728206269186100),(1068,657604719426961424),(1069,37783101322570959992201233),(1070,1153060604975915181),(1071,134152566620308),(1073,257515709270439689015296950280),(1079,105015844151461),(1080,73750083410241861267726360),(1089,972895727750684807),(1090,1134992872366907445),(1091,8412728725737361965191),(1094,127558718513305),(1095,13577312602188096593959),(1101,1477237857751523396),(1106,126034501659974905484714052),(1108,35063018228440243842187300),(1111,196819964174423),(1112,14020088513050473963580),(1122,35062427820024499074736153),(1124,13134604260167631282212),(1128,34156249986663390040768556),(1134,14094924823110082936894),(1137,77380587539282836839481501),(1138,163),(1143,32039670540121858879045636),(1149,7121298999746992775313),(1153,990910679573217413),(1156,63145550647122476797166260155119796292),(1157,66498779238544706290983045),(1158,12101573072442370629639),(1159,77380587633871626778149068),(1160,34156213156237184156049456),(1161,1026919682966593668),(1163,13209345994634998440004),(1164,83572547723273),(1166,83570400436277),(1168,869292596161462434),(1170,14020088513049064284205),(1171,1098994319703179412),(1172,169882734673982),(1173,35062058885144124395274260),(1174,14020088513050473570349),(1175,860289795288826018),(1176,105559559241769),(1179,7969754636151019479173),(1180,107599010140684363212816420),(1181,999917878961823879),(1182,14647097636781151133702),(1184,14020088513050138124341),(1185,12986944727638283100185),(1186,196820165501015),(1187,1612380483202383942),(1188,1376361),(1192,140754468659353),(1198,1612349146718060607),(1202,9297920205609078169724),(1208,479138177930515798609600180125229056884768),(1212,188022327025683),(1214,14020088513050473963612),(1216,1008911876090142745),(1219,111225344864159682825822285),(1220,1612356293946572838),(1221,4058752124459726389286),(1224,9482603831774214914184),(1226,35893476405906341103971200473248530449),(1237,227055460081726),(1242,1612345847780466735),(1246,972894630453682329),(1250,210018667307102),(1252,945843343459516563),(1254,188022797295698),(1255,118761685925959),(1256,1556661),(1257,210015110283326),(1258,134152566595732),(1259,114860497212373626771906637),(1260,563012082606989377),(1261,3416421),(1262,2353039321721917269672125079879748),(1263,3383639),(1264,761195758737367173),(1265,6678505071188846551193),(1266,3416445),(1267,3121505),(1268,13023964333070359560284),(1269,15385147574503101579341),(1270,15237506058023544078358),(1271,3383679),(1272,3137917),(1274,287231409033736142291944996884),(1275,8117288054694178029629),(1276,140751918243993),(1277,194071185047614),(1278,141304223498304),(1279,141295566454848),(1280,436884901539864605),(1281,972883633055670408),(1282,1612349146718314566),(1283,8302025742199402438809),(1284,309519165997544756919495245870),(1285,1008889885857685557),(1286,96718234826099057001496593),(1287,869283249036984350),(1288,7969682565358747648030),(1289,999917878961578119),(1290,3137889),(1291,1724931989905735712),(1292,555404300915976843947222945646310935085122),(1293,9445602248436692688997),(1294,122060220833945),(1295,3416405),(1296,17181745321),(1297,1049444273005002792),(1298,29319919527919614859722784),(1299,14647097639530802880533),(1300,134153304973460),(1301,210015110414430),(1302,16980386008),(1303,3449173),(1304,123709488251039),(1306,108210962374533060286029861),(1307,210015110414398),(1308,210562315444249),(1309,9445872482559699689625),(1310,563012082606768166),(1311,689132662241525788),(1312,563010433540956247),(1313,999905231423922329),(1314,1013428677844287695),(1315,66498779238544706425299091),(1317,14130714927699797540944),(1318,210021687181425),(1319,16442687540),(1320,1031444175731146949),(1321,139102651064513),(1322,1031421083033845924),(1323,262470492037476332793191841836),(1324,11946762375),(1325,1098981675319402643),(1326,1098995419684708499),(1327,9445872513898734166197),(1328,7584014367),(1329,127557778849945),(1330,1612349146718290007),(1331,12752068743),(1332,1556627),(1333,633901773675207329297907171490),(1336,134153036538004),(1337,140753059455129),(1338,2924885),(1339,626464157218677831915835392145),(1340,3121509),(1341,954868679756390425),(1342,980554900497293909559236362269),(1343,3514709),(1344,9297843613625530097688),(1347,7895931627206777421888),(1348,8265100695865148883040),(1349,7969952793984599466096),(1350,59155838735741774843885306342414114884),(1351,1139516821281775778),(1352,3383655),(1353,2941285),(1354,196825936961637),(1355,1728678),(1356,1843368),(1357,4501514514074706370585),(1358,122060287959206),(1359,972894629648400537),(1361,9482590271490060886045),(1362,1711436585662906428),(1365,972869339471618183),(1366,118757524570133),(1367,1026940575633997924),(1368,1540284404713799750),(1369,711652310518341665),(1370,3449175),(1371,454915245585653845),(1372,14027382918),(1373,3449161),(1374,31435650401719606072344584),(1375,31435650392705809076453384),(1376,31435650401713008331194376),(1377,188022327492630),(1378,227061097341015),(1379,76171329691790631067287748),(1380,139101174407331),(1381,134704671678632),(1382,1139514621721690274),(1383,134155788361944),(1384,309521886338974382107604516944),(1385,7010550965916021244049),(1387,309521886338924839761984585760),(1388,196819360079910),(1389,4169401061504629325856),(1391,61147003104702867600267799411873644610),(1392,2793801),(1393,9445872510600198709357),(1394,4612194980717128302677),(1395,9445602263832338890897),(1396,9002970474207566356633),(1397,34156213156235533949059120),(1398,1031423832416821381),(1400,9445872482559229968544),(1401,202317321011280),(1402,1724931989905834064),(1403,3121495),(1404,3514711),(1405,869283249305419806),(1406,104463805612056),(1407,12544308442110800461844),(1408,9335151503865624019122),(1409,12544222866021097578525),(1410,17181769909),(1411,1860048775491018814),(1412,3579091739247999860816),(1413,12544348966810663755796),(1414,1026926273861558336),(1415,140753059487960),(1416,1585329197751697440),(1417,309521886338924840862301519904),(1418,1544788004811014176),(1419,114852565098911132782436397),(1420,3514697),(1421,9445602257235269116061),(1422,563003284097769503),(1423,196819762847831),(1424,810733705034899477),(1425,3121493),(1427,940937193163764738970586939412),(1428,67101803230257777208451229),(1429,64381978300462753186365464),(1430,117658348167263),(1432,114852565098911131373248581),(1433,1531305793096949828),(1434,134153036538020),(1435,12101532542244747419653),(1436,15200626083974682779665),(1437,134705074340055),(1438,105559626539072),(1441,7010605009111549714574),(1442,114852565098911131977130029),(1443,37783433354950489835978772),(1444,29319919527918515213860884),(1445,9445746397715199426713),(1446,17281951861533844799669548812526157849),(1447,869298644079460514),(1448,103366240018453),(1449,1032498818955718821412696924228),(1450,138555311120570),(1451,14020088509750529646652),(1452,83569393983512),(1453,279807093712985204193264795680),(1454,1589827848435712068),(1455,31435650392705809076748320),(1456,34155881083315910609518624),(1457,12101573074642400837702),(1458,287231408701640696420439924756),(1459,287236244847695065249961213972),(1460,2924873),(1461,1932101420115869764),(1462,1098981675319574661),(1463,115465993126336620609208367),(1464,250093207781356229803022483476),(1466,16980443329),(1467,123155503570968),(1468,12544222866020157857817),(1469,864776896871931929),(1470,954848893111279751),(1472,702640713217089569),(1473,140753864761497),(1474,14020088509751603241019),(1475,578500629091714717540809447373010123718722),(1476,1135012667535564825),(1478,3579082729299630407712),(1479,9002984002601855197205),(1480,13826056382),(1481,15571017941),(1482,1720571877821055070),(1483,972895730837643398),(1484,62870636653085369849487502),(1485,29319919505397767626555414),(1486,1720443784515035223),(1487,114855037223830736656498795),(1488,117108659953811),(1491,963875884648546357),(1492,196271215091774),(1493,2941269),(1494,34156213156237184156049425),(1495,15571001497),(1496,9335025395928627650713),(1497,66499000599473590939918484),(1498,972864940955279496),(1500,37783433305411991298629661),(1502,972895731106562182),(1504,4612077876679644028959),(1505,1855540226450571332),(1506,15571026101),(1507,869298644079419554),(1508,114852565098911131306205244),(1509,4612194984565888761904),(1510,36876406948852788856479785),(1511,127558449799321),(1512,12987016787981905698841),(1513,68010194893611054185111712),(1514,12953469100),(1515,34155733495845923638738975),(1516,1720442133703827487),(1518,4612235505416387600413),(1519,13356122247),(1521,108209708009454543634235398),(1522,6493974569610130817105),(1523,9445746381769663594653),(1524,1589822351347335190),(1525,562997787881807901),(1527,1612349146718167110),(1528,8191322731717166416004),(1529,1482918),(1530,140752857768105),(1531,9445602259984048185489),(1532,102763306875727298473205780),(1533,12544348967910376710169),(1535,17181638837),(1536,140753864761559),(1537,4095582550115855319084),(1538,17181614233),(1540,59485244986133108283040691807511232556),(1541,4612068869479717904404),(1542,12953370783),(1543,210014909112414),(1544,210015110439006),(1545,262472003526792244406432153644),(1546,2150128559605231334346751075393563),(1549,37783101322570959992520752),(1550,3137895),(1551,17181712597),(1552,15101239489),(1554,864796143695233182),(1555,105565935476894),(1556,13134644792564009181252),(1560,134155519844545),(1561,123709488111797),(1562,13171538285660035973180),(1563,508945244021202952),(1566,6896653167013176940455133813817412),(1567,1013430327178879174),(1568,7047444454062500708488),(1569,118761685827731),(1570,107606942200102011332231188),(1571,14020088509750529458235),(1572,4612068869479717904409),(1574,210013029638203),(1575,116009752346758),(1578,14610330271413866733609),(1579,869298643609600157),(1580,4280059004100794302484),(1581,1860055373164904535),(1584,196820165500998),(1585,107598678058756990325923876),(1587,9445602257235269124253),(1588,15638233129),(1589,12101573076292473487368),(1592,140753126490280),(1593,864770297587703849),(1594,1135024764445753439),(1595,31435650392705808942235656),(1597,1458215),(1599,2535563671855448907461402672087084),(1600,77681785940487368946647176),(1601,17181630677),(1603,8781442908838572581009),(1606,1044931881915850887),(1609,972864940955279495),(1611,14227988564),(1612,14362214471),(1614,4612194982366194303024),(1617,12101573076290526912520),(1619,968371786755506323),(1620,119311306506264),(1622,123708011389076),(1623,968373436022988947),(1624,210014304976958),(1626,123708011618457),(1627,1873557925105778726),(1629,864796144500588702),(1630,37783211921961261162004511),(1631,15975173135897138167840),(1632,114852565098911130903347229),(1633,1482927),(1634,1855540226450571272),(1635,119688268305299409180672066),(1636,725166961448943632),(1637,1612349146718314534),(1640,1359935),(1646,11946737727),(1647,122057536045215),(1650,4612068869480053448724),(1651,210015110438974),(1652,4612122919274463871008),(1655,864788446912512165),(1657,118761685950535),(1658,684626311486185496),(1659,436899197338763296),(1660,1134986279256465449),(1661,954842291477291049),(1662,4612077878328240087065),(1663,6494006103054195196039),(1664,12953469087),(1665,12953493663),(1666,37782141889192951520952351),(1667,4612068869479718101021),(1668,972895731106332841),(1669,118757994471445),(1670,1585320401255530525),(1672,287231409033736142290602426388),(1673,1026918033095172228),(1674,563012082606784560),(1675,841870561897736514734740119572),(1680,134155989606553),(1681,633901773896676362166604251298),(1682,9298185897643912855619),(1683,12987070831176964505632),(1685,1711436585461653564),(1686,7748189990479801147633632612286495),(1687,210014908588079),(1688,972883633055670420),(1692,59243416400319521383055493),(1693,1612345847981678639),(1694,139101174407316),(1695,13134604257418583777348),(1697,13577312602188096741417),(1698,1135026966690889852),(1700,25636462686),(1702,1612345847981465607),(1703,9003002018100078477460),(1706,1878056576125411410),(1707,4612181467719021592608),(1708,12101532540045589946385),(1709,1585320401322639391),(1711,76170185763930494244798588),(1713,118761684983879),(1714,58336611337101117405700117),(1716,210014103388219),(1717,5111771402567281864138860839272596),(1719,31435650401713008196976648),(1720,12544308438262912557124),(1722,117110941851805),(1725,12544736293421719396420),(1726,14020088509751603454037),(1727,73752887684684622807072900),(1729,1134993975838253151),(1730,122060220711078),(1732,37783211944482007742152735),(1733,4612181467719021535264),(1734,111225344864159681416372293),(1735,14942340134597927993410),(1736,14610298741271156064322),(1737,2292187139941215097370564656316460),(1738,8560320671284534255752),(1739,9445602263832808669344),(1743,8264952076524132671509),(1746,869294244891959444),(1750,1868003),(1751,14161346694),(1753,287231409033736142291944603668),(1754,4501514514075646296096),(1755,227057339318334),(1756,13134604255219358924836),(1758,4501501003276764282912),(1759,810731503327289365),(1760,53198639737299335484866695),(1761,8412399899736201928725),(1762,13134644787616005505101),(1765,1477290086164463684),(1766,196820165476431),(1769,12544240884268098854917),(1772,140753864679577),(1773,139100368904345),(1774,1585320401456857105),(1775,37783212016548400826384464),(1776,725163654659670032),(1778,972894631594852500),(1780,11946811551),(1781,1914091971019407408),(1783,123705796796552),(1784,16980385945),(1787,4501514520123631452240),(1788,1531279404817883218),(1791,53199193144132843315757192),(1792,972877036053045401),(1794,118761685926095),(1795,508954589870039048),(1796,1720437186371264543),(1797,13826056329),(1799,14899929301),(1802,1013398437112578076),(1803,125906699329705),(1804,29319919527919614859411478),(1805,105014904504479),(1806,279807698175895011507852148768),(1807,14056855885013754445856),(1808,118761685827750),(1809,972875386315767943),(1811,139102516682905),(1812,972895731106504838),(1813,34155991763780352531103776),(1814,287232618070236221363242401812),(1815,2535581006341135292622127065735221),(1816,720662262310903941),(1817,761196308224704657),(1819,118761685950662),(1822,103366241173652),(1823,1724939137402552390),(1827,9334921795541790883988),(1831,12987016787982039588881),(1832,1139528917520195737),(1835,9003002018649833898131),(1840,6678405983748827086872),(1841,111225344864159681416273961),(1842,1032478869281591418403330236437),(1843,7583957059),(1845,4058720597062372016160),(1847,1008928926910234782),(1849,1360019),(1850,13826056359),(1851,14966907047),(1853,106115691282594),(1854,8228220739408004063368),(1856,1728702),(1858,959366238378950809),(1864,1720442135448633391),(1869,2150158270771006118235230095859718),(1874,9445602253386978402457),(1875,123705595469972),(1876,1013428674085724308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696085 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287c20a86530651 0x3074630432993b6 0x1ab41a0478f9c12 0xd84155892e8f6f) (w 0x44e08989968f87 0x1f267028e0b0a25 0x76418183c11685 0x13d60e584f48783)) (q (w 0x10642648d4d0995 0x37142fc89cd0a1a 0x21d44ed8ab5106e 0x17a435c859310e6) (w 0x17e63158a41086a 0x132426584190039 0x22bc2868dc50092 0x17e43158ad9139a))) (q (q (w 0x21cc4ed8593086a 0x21d441b8abb156a 0x5c458f85f98bd2 0x1d0a3e6c875106e) (w 0x234a088c111022a 0x203a3a1c96706fe 0x134c58047e7842a 0x39ec5a787b089a7)) (q (w 0x6dc46147b18daa 0x3ac07e87e68fef 0x22cc05e88b4901f 0xbb61768c729027) (w 0x2ba2432c0ef1655 0x19a41ce48998dae 0x32c2638162873b 0x1943be87810e7a)))) (q (q (q (w 0x29645cb40cb80be 0x1df652c8bbc8e7b 0x22f64e982cb1455 0x2542473c1e31bdd) (w 0xa9c04449018e6a 0xa9e36b8a5c8113 0x172a28cc5ad0a31 0x3ec43245cb8202)) (q (w 0x24165648e4690cb 0x1cba48ac31d0049 0x1af4327472f8d7e 0x16d636485b48c9f) (w 0x35f23d8c3c30f61 0x1afc3e7492f8d76 0x199632186648f9f 0xc8a4a8c6bf18c5))) (q (q (w 0x84c42f43238c5e 0x10160ec84048427 0x15da42fc62f160d 0x7c43ad4577882a) (w 0x26162c48bf08eb7 0xd5a10fc62b043d 0x1afc203435780da 0x21e0d78086880f)) (q (w 0x1cb20d7c6351431 0xb44052472d9a92 0x2582052c0b90162 0x2e7a058c8c101b2) (w 0x116c2c342d18c86 0x2e00587e68b0f 0x208a4b0c6a71a01 0x8e47104823895a))))) (q (q (q (q (w 0x3b472b498d885e 0x18463518610933f 0x1a8e16382cb0c45 0x227c4ba81fd1b2d) (w 0xcc4298834d06da 0x20bc34e87571632 0x24cc6dc84ef1062 0x1dac298469d81b2)) (q (w 0x7f45c4476b80d2 0x3640d5876b113e 0x17942d3885483fb 0x15144d785df04de) (w 0x9be0b184e30986 0x1fa447784550349 0x69626284c7122e 0x2b0c4d781210ef9))) (q (q (w 0x1e343e78655034a 0x1fec4ef8a910fbe 0x264c4e3826f0fea 0x1b6436e86a70d4a) (w 0x7f406c89c10bd2 0x189c36382b31396 0x48652786c91346 0x7044ba8be711c1)) (q (w 0x48444f876b039a 0xacc36c86271266 0x293c06c89cb0d8e 0x24aa090c6c91346) (w 0x87409041a58986 0x1b6415989cb0d3a 0x1adc36489a30c4e 0x48652786c71382)))) (q (q (q (w 0x1b7435386a51a11 0x25d468088fe8383 0x7044d7803f022e 0x268c35389c70242) (w 0x25d2090c6270d92 0x10d4261803f09ae 0x189c35b89c7135e 0x268c36382b30dba)) (q (w 0x70609088c10d92 0x10fc0a283cd0285 0x7042898e050f92 0x1b7436486cb0d4a) (w 0x26ba090c1211182 0xacc35b851f034a 0x70636489a30d8e 0x272a0fec4c302c5))) (q (q (w 0x23fc37489ff0f1e 0x1444518842f0b12 0x9be2dd851f0a26 0x48436389c10d4a) (w 0x2c40e043cd9296 0x25d44ff87130dd2 0x1b244d186cb0b76 0x27044e387190242)) (q (w 0x252c36489a30d8e 0x30a0e0c3cd135e 0x27044e389cb0c6a 0x26bc36489a30d8e) (w 0x2704090826f14e6 0x25d21e6c6a50d8e 0x45c47f8d010e32 0x9bc4d783cd1182)))))) (q (q (q (q (q (w 0x27044d181210382 0x1a9435386c70d92 0xfa090c94b138e 0x272c29289a30c5e) (w 0x271c37186e713fe 0x26bc090894b0b76 0x2304058812c8383 0x271c48a86bf086a)) (q (w 0x2eac0fe426f9296 0x9bc65680c9128a 0x271c159803f12ea 0x6ba01fc9c11296) (w 0x2cdc15d864d0b3e 0x20e458c884710ee 0x2514338883b1522 0xfc4d185b51182))) (q (q (w 0x10d44e08993138e 0x704313863d1396 0x270201fc9af1296 0x201c25e8839115e) (w 0x271c3178ac30186 0x272c33889cb0986 0x70601f89af1296 0x287c36180d9063d)) (q (w 0x18bc40180c3004a 0x252c26189c71586 0xfc4d181c11182 0x1caa0e0c9cb135e) (w 0xda40d7864b0bb6 0x20ec41c8af910ee 0xa5c31e89c1115e 0x31d42cf83210dce)))) (q (q (q (w 0x211c37289ff0576 0x271c21a862f13da 0x19c44d789331326 0x16ec0e085251396) (w 0xfe01f81211296 0x383c2c489cf0f1d 0x272c266851911fe 0x27042dd8c0113fe)) (q (w 0xfc28f86e70c7a 0x273a0d7c94b0242 0x3640b141c18a3e 0x32c477823b03fb) (w 0x113432a84a900be 0x2c643e78b3716c6 0x20d441d8a1f13b6 0x32e35f85e9140a))) (q (q (w 0x32405882290df9 0x332c11c8a968163 0x2c40b187f51522 0x1acc2608a5904e6) (w 0x10bc09181c11886 0x6bc4d182b30196 0x189c31e89c10ce2 0x271c4c989cb0dce)) (q (w 0x252c090803f0a3e 0x332c4c68c608163 0x19c43d588471522 0x32c0cd889e8197) (w 0x18f44e080b11182 0x1b9c4e589ff0c4e 0x16ec01f851f1802 0x2e0a01fc1211296))))) (q (q (q (q (w 0x161c2dc40b192c2 0x14ac5a585e50a6e 0xfe033803e8197 0x48650f89db1889) (w 0x20320cdc1cf113d 0x17ba0d7c0f701ce 0x17144e541c18966 0x9ce01f89b904df)) (q (w 0xc7e267856b140d 0x15cc1418273135d 0x9cc52289ae86d3 0x351413989af099a) (w 0x26e4293831f06d2 0x1fc29b8a12863f 0x1f5c26680311ad6 0x7b413989af0506))) (q (q (w 0xc7c2dd86d703ee 0xc607d8143153e 0x3ec15b89650285 0xadc0188a28856f) (w 0xc629486d701f6 0xc4407b80e70ea1 0xc7e3528926856f 0x2dc21b4c6cb0425)) (q (w 0x272c4e082b30966 0x1fc44dc863d0aae 0x268c13989af007e 0x3cc47080c90062) (w 0xffa1e6c1ab06d2 0x1f1221fc4c5098e 0xda40738965079a 0x13921b4c273135e)))) (q (q (q (w 0x272a1e6c4e3087e 0x206434689ef181e 0x72426085c71b66 0x5a42ab85130b12) (w 0x23840288a13113e 0x32407981af00e2 0xfc4dc8141028a 0x268c13989af0a46)) (q (w 0x37ac40f41698062 0x238425c855708de 0x360c44f8cf91396 0x268c0f081f703da) (w 0x189c39d803f1372 0x26bc01f87f113f2 0xda44a5803104e6 0xc244a9403182d2))) (q (q (w 0x6be2c988bc82d3 0x25620b4c55502d1 0x1b9c31e84350a02 0x2a6408c894d0006) (w 0x921b4c5250d92 0x254c03389350c5e 0xda64af895b06d2 0x2b3a21fc7ed0975)) (q (w 0x255428f84558d8e 0x2c8c3ac446f86d2 0xb9e4ac86ed05ce 0x16b40f3843f0bb9) (w 0x274c2d18c7e83cf 0x27bc58b8b851d22 0x2d8c3ed87d913ca 0x129425d8c3f085e))))))) (q (q (q (q (q (q (w 0x1aec376894f12b6 0x79c47483b70ca6 0xc9444482e70a8a 0xcc455846f12b2) (w 0x147c4af830912a6 0x2534001836912aa 0x3244fb443f8232 0x1aec4f2861f1162)) (q (w 0x49225dc9590c6a 0x16ac04784bb10e6 0xedc21f85dd0b12 0x232c0f381f311d2) (w 0x222417385450ac6 0x25342378959064a 0x147c01988ab0232 0x254c00186ed12be))) (q (q (w 0xce1b489550612 0x4960df85990bfd 0x22ac47489e11195 0x25340e881bf0396) (w 0x79e01989570232 0xcc4ab81690005 0x2c44041881a82d3 0x4961db81248107)) (q (w 0xc0f9c08312bd 0x25640f3803312ae 0x2d6a173c1690c2e 0x12cc329802307b6) (w 0x254c5c9862712be 0x255c30b895905ce 0x4644a680030066 0x1cf2011c1e702d2)))) (q (q (q (w 0x215c6218771093a 0x1cec37241e794b2 0x1bfc08c81e70d4e 0x8e01180330006) (w 0x79e2038a790f9d 0xcc4ab829b12bd 0xa2a14dc3090b12 0x8e14d8023120e)) (q (w 0x2552145c1d70289 0x255c4af80230b8a 0xf5400140238066 0xcc4ab8119129a) (w 0x2fa42e6429b886a 0xa6c4a942e78b2a 0x8c29189550a52 0xc9640d88228537))) (q (q (w 0x146c0b4808312a5 0x255c0e880230006 0x20e08c894d0066 0xa6c45581d103e5) (w 0x255c001855512b2 0x5a608c894d0066 0x27120f9c41b0649 0xc244aa85930bf2)) (q (w 0x253c4ad816912a6 0x2564001803312ae 0x129c2198b5e82d3 0x12b432e839a8613) (w 0x132451243258d72 0xd5c40c43698b16 0x164425385c3157e 0x257a1abc62b0bd2))))) (q (q (q (q (w 0x256414d88ab0106 0x164c2fc872c8107 0x1bb440281250737 0x253c4ad835706d2) (w 0x1ae408c894d03a2 0x255c2f4862b064a 0x34fa20dc0030066 0x1ca432f8b4514f2)) (q (w 0x1ae437685930bf2 0xc9420d85490c56 0x22ac001894f12b6 0x253401989570536) (w 0x256431585e90232 0xc960418955086a 0x1ca42658af71689 0x1bb42c985f91482))) (q (q (w 0x13fc46585cb007a 0x256c2a285490aba 0x4644a68957129e 0x1a9c31580030d72) (w 0x14b44aa81690d66 0xa6c01180330106 0xc9420c8413081e 0xe6c402402392b2)) (q (w 0x193417386b903a2 0x8c1ab836908b2 0x744001894f12b6 0xcc4ab829b1156) (w 0x255421a8119129a 0xc9420c84130106 0x1cec371402392b2 0x1bfc31e86c70107)))) (q (q (q (w 0xc01181190066 0x4644a6829b09ce 0x1164330892e8007 0x12cc6e540239086) (w 0x12cc2ae89428067 0x5a674085168233 0x1c9214dc1d31bb9 0x1e7401142e78d4e)) (q (w 0xa7614e86648047 0x19422843258586 0x15624f805486af 0x11fc25f84990145) (w 0x26403880b7015e 0xc540738e3c8147 0x4fc07980a28737 0xf941cd8463102e))) (q (q (w 0x246c5fb81e107d2 0x2dc23f80928147 0xe543e182d71882 0x1aec6884093969e) (w 0x32439a8b2d0062 0x6cc07d89970aae 0x2b9c07988d511e6 0x39c2318093075e)) (q (w 0x3dc051891b03ee 0x2a62051c0f3134a 0x28c39c83fb060a 0x3dc079891b0126) (w 0x2744073846303ee 0x28e1cc87b88127 0xa16bc8ef1bf1 0xe6400143e9969e)))))) (q (q (q (q (q (w 0x10662398b308733 0x141a20dc0ef1abd 0x155c4d1443f8ce2 0x11be3528a2888c7) (w 0x11ce24789131919 0x11fe62b875b1bfd 0x55414a82cd0fdd 0x764491876302ae)) (q (w 0x248c70d449d811a 0x133c1b180c6893f 0x26455782950fde 0x248c0d080a1013e) (w 0x764046808b02fe 0x2aba063c08f02ea 0x2aba0bfc5a90b5e 0x31a1b1c5b30b62))) (q (q (w 0x31e04689231c36 0x164056c0ad0945 0x69c21e82d305b2 0x61c3f78159001e) (w 0x31c04581d9148e 0x10f60478363013e 0x10f40bbc1770345 0x27c04781d906c6)) (q (w 0x2b602880ac887b 0x2b402c8497016d 0x69c16982d9059e 0x61c3f78159001e) (w 0x23c0ec8177148e 0x16604f80c70116 0x2b60ec82cf0599 0x321a0acc5711765)))) (q (q (q (w 0x2da055c0ab009e 0x10f404f80ab015a 0x2abc24c84a102fe 0x23c0ec80c702b2) (w 0x2e843f7405980b2 0x68202cc08b00b2 0x16414a8157093e 0x2abc050808d1246)) (q (w 0x23c0ec80c702b2 0x5cc0ec81a080b3 0x16407687ef0132 0x2344918e1b0116) (w 0x2a605483c080b3 0x7640ba8ad318ad 0x386c0ec80a907e2 0x3862054c08d1246))) (q (q (w 0x25b40e8812f0252 0x155426185890152 0xd8c4d380bd1382 0x266c047817f1362) (w 0x1c43f7405980b2 0x7640d0849d02aa 0x22e4047836302fe 0x10a2054c08b00b2)) (q (w 0xa543f7853d01ca 0x27c04c819f155e 0x23c04689230142 0x16604580591172) (w 0x23402c849f0151 0xc6c0c0836a80b3 0xa543f786fb02ba 0x28404f8099155e))))) (q (q (q (q (w 0x22c047808d1246 0x1640ec81a700b2 0x166491808d1c36 0x22e41a683c512d9) (w 0x266075800301ca 0x124452b8e911081 0x269a054c9d30e56 0x218465389ef0c16)) (q (w 0x1af41d78aa50632 0x15b400189c11362 0xdb41c783930a8a 0x27c04c8183030a) (w 0x1640ec89230142 0x1264557409f82aa 0x1f0c29b80b508f6 0x2644918183030a))) (q (q (w 0x1640ec809f0346 0x303a04cca6902aa 0xc44742409f8d1e 0x2c0c34a8ad68143) (w 0x206c50f86bb0706 0x2742055c5550b92 0x1392056cbff07d6 0x3b43f340b58aaa)) (q (w 0x164c09740c781fe 0x4be2628c0281db 0x295a0abc04f068d 0x35d400141598c9e) (w 0x91c04d82da82bb 0x5ce01888c08137 0x5d62aa855d11a5 0x5de14287c10779)))) (q (q (q (w 0x22ca0bfcae109c5 0x14fc1c841818502 0x61601f89b88307 0x25aa0cfc0bd1349) (w 0x27ec2e141a18696 0x91e58a850c8347 0xff2142cb23080d 0x143a166c6530c6a)) (q (w 0xb3421785890982 0xb662aa85d315ca 0x110216dc37d0f39 0xa163298563050a) (w 0xc6e46980bd11a9 0x8321b1c3b71cd5 0x7ac2a0436b8b02 0x15dc33f437d81ea))) (q (q (w 0xef60e480da8723 0x22da1e0c6bb0f31 0x49c45643eb86a2 0x1aec35c899a87fb) (w 0x10a65828002880f 0x242221ec3511169 0x194c35c89db13ca 0x133428d84f688f7)) (q (w 0x4046d244918d92 0x24b40ac44978006 0x5ae35d816a82b3 0x18c0218a1f05ad) (w 0x31dc40d86550cee 0x42c5b08b5b1c3a 0x74c20a86350966 0x13742fe404385e6)))))))) (q (q (q (q (q (q (q (w 0x18d4329847b0652 0x67e0cf899880c7 0xb5e32984150f15 0x85214fc29f0f59) (w 0x1bb40924215905a 0x12762918e0088f7 0x15545a9836d0e9d 0x127624e8002893f)) (q (w 0x2d1a250c1cb16c9 0x33f2251c56301aa 0x13f449344bb86fe 0x23521d0c3a10206) (w 0x2a25ec96906fe 0xb32005c013001e 0x194c35f875905be 0x12a42468448801f))) (q (q (w 0x39aa009c8490fb6 0xdb45a842cd8cee 0x276c16b83291272 0xb5e31a84150d7e) (w 0xb7e4b5851f12d1 0x3a142c6350509 0x1554007c4150c6a 0x123647e88ff0653)) (q (w 0x2a263c6bf1189 0x2352264c56f0afa 0x103c6f244cb8aba 0x23c424688f6899f) (w 0x30444f88d2a891b 0x1a2c23888d089af 0x7ec50d44718d0e 0x86c45444dd8e72)))) (q (q (q (w 0x1ba2273c2eb0cae 0x2fe413944fd98e2 0x76471844ff817a 0x8c615782308a6f) (w 0x14f643d883d11b9 0xf821cbc3970005 0x2bd460843e188be 0x194c32c801e8a7f)) (q (w 0x162426089f4803f 0x15ae3148c288a83 0x15b62648a510921 0x15be34c8dcd0799) (w 0xa2b9c6951b79 0x14455c457d96da 0x1540468b99015e 0x108c398846c80a3))) (q (q (w 0x1fac0458d4f0eca 0x404001442383b2 0x145402b8dae8203 0xda202bc511153a) (w 0x3cc00143698a92 0x11b64e8800281e7 0xa2c3c4b316b9 0xd745124315862a)) (q (w 0x1b9c303817c86bb 0x1acc27c83a1063e 0x17520bec6c909f6 0x1034001431f943e) (w 0x19e469786888743 0x1ffc4368b26881b 0x1dd40b744fb8d76 0xa2c5c56309f6))))) (q (q (q (q (w 0xcdc00142238446 0xcee19d8002866f 0xa19cc3390005 0x3ec0014395872a) (w 0xcd619a800281f7 0xa07ec0fd0005 0x39c00140eb81d6 0x3be077800281cf)) (q (w 0xa07bc0f70005 0x1b2c00141038206 0x169e36880028b23 0xa2d4c6d70005) (w 0x8a400145ab8daa 0xc4618880028453 0xa115c22b0005 0xc7411b422f845e))) (q (q (w 0xe961d28002846f 0xa1d1c3a30005 0x19b400145af966a 0x16e64ea80028b6b) (w 0xa1c7c38f0005 0x2f3c00145cb8dfa 0x174e5ff80028b9b 0xa2eacbc50005)) (q (w 0x217400145db987a 0x177e56680028bbb 0xa2f2ca290005 0x2d4c00145ef9986) (w 0x17f669e80028bf3 0xa303ca710005 0x340c001410f821e 0x187e44380028c17)))) (q (q (q (w 0xa158c2b10005 0x32bc001466194be 0x19e657680028cdb 0xa33fc9050005) (w 0x10b4001468b93f2 0xa0e1418002885b 0xa121c2430005 0xc74086468d8ec2)) (q (w 0x42618e8108821b 0xa225c44b0005 0x84c001468f9bb6 0x1a7618e8d9e8427) (w 0x2c8235bcbc70005 0x398400146cb863a 0x1b5618e8dbe8da3 0xa36bce170005))) (q (q (w 0x278c00144018802 0x1b7652d80028db3 0xa37dcbf50005 0xc741d446098c12) (w 0x9f618e827c8753 0xa37ec7f10005 0xa9c00147199866 0x1ca63d88002854f)) (q (w 0xa168c31d05a1 0x219400147319132 0x1d6e40780028e7b 0xa082c31d0209) (w 0x32d400142338466 0x1d8e5f980028ec3 0xa018c0310005 0x28400142b7856e)))))) (q (q (q (q (q (w 0x2b605680028143 0xa0b9c1730005 0x24c001445d88ba 0x11be23780028127) (w 0xa051c0a30005 0xe6c001441b8836 0xc7618e84728737 0xa09bc1370005)) (q (w 0xb5c0014473893e 0xe0be800285af 0x5f62b8857f0015 0x110224fc6990c39) (w 0x19442a287cf14ea 0x205a2b8c71f0e42 0x5041a380e91556 0x2aac13582488e3f))) (q (q (w 0x26b23b2c145068a 0x269c1c589af09ba 0x269439c8b830d8e 0xedc17983e689bb) (w 0x1dc629387e28ed7 0x19aa16dc37105b5 0x1c3a1b8c55d1c3e 0x13d23bec37f0d76)) (q (w 0x34b23c5c6910d2a 0x11c0a047998dda 0x9ce05e82728f5b 0x1ec635d83831981) (w 0x6223dcc4c31a0d 0x1ca423641498292 0x1f160d98d5a8f83 0x1f5e07d86d30c0d)))) (q (q (q (w 0x48c65483ab1809 0xeae4b487d701f6 0x389c5968371135d 0x7dc46a8893096a) (w 0x6ac0f081ed150e 0x48c3d689690756 0x13744b4437189b6 0x18bc2f485e289bb)) (q (w 0x18546b484468bc7 0xbac25484af13de 0x18ec4ee882705c6 0x17a420a86bf0f9e) (w 0x2502223c6710c56 0xd1c18883af0352 0x9846658239068a 0x1eb632986710dda))) (q (q (w 0x26b43158df1135e 0x11542dd84dd134e 0x24dc6bf44558a56 0x15540f344dd81ea) (w 0x1b944d380470ca6 0x2ed20f3c62f1442 0xcb40b647d780fa 0x235447981cb182a)) (q (w 0x19d4339837d0fae 0x1214342821b1126 0x1dd4414884d0bee 0x104c436886710d2) (w 0x25ec4d48e2f0e22 0xdec360862b0bd2 0xca44cb84b30ca6 0x185c4d38969135a))))) (q (q (q (q (w 0x224a196c455134a 0x23541be80f5132a 0xca44cb832d0aba 0x11544d2837b135a) (w 0x185c4d3862b12d2 0x2ec455188d4865b 0x122c4da8a9707be 0x332c32584390472)) (q (w 0x1f4454889ef18c2 0x74c3d58853108e 0x92c4d289a905e6 0x1b14372862b0bd2) (w 0x1b044d6867109ce 0xcb44d78617134e 0x23ca196c96908aa 0xdf43eb88d51402))) (q (q (w 0x11544d2832d1126 0x11a40a2432d92d2 0x1624596801103ae 0x23541028893175a) (w 0x1282008c5450aae 0x224c10288d501be 0x265c20a80110086 0x26b42598671065a)) (q (w 0x185c4d3862b0d82 0x25a422a89a51352 0x10e6e68ade8023 0x5b458185330d32) (w 0x1dd450f8a91109a 0x206440f84150822 0x2ac27588251036 0x25ec259862f0b92)))) (q (q (q (w 0xde40e585570d86 0x4fa055c9ad01be 0x7ac71942058192 0x205c10b848e865b) (w 0x32407880e50a16 0xca44d3863d065a 0x2ac46a837b0aaa 0x25a40088123008e)) (q (w 0xcb622a89a5135a 0x9141a287dd04e9 0x246c09f80e5102e 0x13aa1bec1eb00fa) (w 0x103c4798413837e 0xdf40788d390a6e 0x1054209448580fa 0x8b429b89a711e6))) (q (q (w 0xe4430c8b2c8827 0x323431e89a7046e 0x9141a28317086e 0x104c09f80e5102e) (w 0x1b0c48d8485042e 0x1f405588d503d6 0x25a40088123008e 0x18bc22a89a50966)) (q (w 0x23540f58205135a 0x48c023807d0156 0x11544d289690022 0x117c25f80a4840b) (w 0x14dc045836508ca 0x7ac004800701e2 0x8dc1438d22800f 0x10dc646863d0dbe))))))) (q (q (q (q (q (q (w 0x299c1a286ad062e 0xdf40728817048a 0x8142a28007027e 0x7ac19689af0d8a) (w 0x246c03e80ab11aa 0x11c4b48455134a 0x9f2003c1230022 0x1c7439086690f86)) (q (w 0x91418e86df121e 0xc2c646400994ce 0x1ac4004863d04f2 0x91453383450d5a) (w 0x4ec07288170013 0x2cb456d40a59236 0x205c18c8343075e 0x246c09f81d70012))) (q (q (w 0x26b444984b503a6 0x26bc36280a512d2 0x269409180470aaa 0x44003854508aa) (w 0xe4c0ad81868013 0xc641a283430482 0x2940048469027a 0x15142aa89af0d8a)) (q (w 0x11c22a89a51236 0x2600381230022 0x26b431782f31c55 0x224c25a896903a6) (w 0x2422a89a5000e 0x2963768ad68013 0x19c45d689e11659 0x25a400489ad0c5e)))) (q (q (q (w 0x11544d280071126 0x1c05588d4800f 0x26940918011008e 0x1172003c96908aa) (w 0x1794004c31114b2 0x181a003c0070b22 0x246c2c886b70012 0x4fc0d58e6a8013)) (q (w 0xd1c18c83af08d2 0x8944c84011868a 0x11a440b83f30286 0x91417f8319067e) (w 0x18f4113860c8157 0x3344c589a70bce 0x19440558343075e 0x8e434088470d0a))) (q (q (w 0x1dbc59686710022 0x12cc48d82670fa6 0x26b43178455134a 0xc642344011800e) (w 0xfbc1f2813f0686 0x1f4c41989af03ce 0x11544d281231236 0x460088007135a)) (q (w 0x26b2055c78d1b71 0x2cb411c83af019a 0x11544d283450686 0x269c00386a71a02) (w 0x4600880f18d8e 0x152c39a813915e1 0x269c17f8d948273 0x1b7c19487d30ede))))) (q (q (q (q (w 0x26bc0f380470276 0x26b448d80110272 0x48c22a89a501e2 0x3d426540f1800e) (w 0xca432989971bbe 0x1af40788617134e 0x12cc3178139135e 0x246c0048011135a)) (q (w 0x1e0038455134a 0x19c425c82f115d5 0xedc3a240098c62 0x24fc318859912d2) (w 0x11544d28671000e 0x12d417885068023 0x19c400881f71126 0x26942cc89ad0c62))) (q (q (w 0x6ac003893f08aa 0x1c0f08ba681e3 0x35a09cc0f111e6 0x35e4cb83af0aae) (w 0x26b409c873108da 0x26944bd891b1352 0x7844b481ab08aa 0x3c447981d711aa)) (q (w 0x4e6003877681e3 0xa09dc5df0b5d 0x155451f8997008e 0x269409185450aba) (w 0x13ea001c00708aa 0x12f44cb81cb197e 0x32407980fb11aa 0xc23685e5075e)))) (q (q (q (w 0x269409c8591079e 0x24fc4d682ef08aa 0x35c1a1413d800e 0x72c00888f30e62) (w 0x26a4347831111aa 0x11544d2897b1236 0x26bc4d68139079e 0xa3414a4011827a)) (q (w 0x24c1fd85dd059e 0x19fc39a80a30732 0x25a407880071236 0x12e470e40a38022) (w 0x26b4338863105e2 0x269404988930392 0x25a4003893f08aa 0x28c4d780030022))) (q (q (w 0x35e2c886068127 0x290c59640938126 0x21844f78c110b12 0x25a422a89a50e1e) (w 0x26bc37680030022 0x269a001c0070146 0x1aec35c89970756 0x24c1b689ad0006)) (q (w 0xe00880a3135e 0x269c1b880f90e3d 0x24fc6738219075e 0x48c02380f1000e) (w 0x20a44d68011132e 0x19ac430886713de 0x24e0018455134a 0x11c049854b135d)))))) (q (q (q (q (q (w 0x24e00889690246 0x2cb40d986710345 0x28e1d783c511e6 0x2cb425982630a0d) (w 0xccc12f82dd05fa 0x25a4078873507f2 0x1c49f86310022 0x4e63388455134a)) (q (w 0x213407182570a15 0x26bc1c1866b10d2 0x1c49f86710272 0x155c05180df02ca) (w 0x444b480030126 0xe4d68455134a 0x14fc2c4841d1659 0x25a407880070966))) (q (q (w 0x26942aa89ad0022 0x11c1e9409388aa 0x23540918093132e 0x156a049c0f10006) (w 0xfd416e8b2d075e 0x1cd41cf8a3b0c26 0x26943388093135e 0x444b480f108aa)) (q (w 0x26b4318800311aa 0x51a001c007127e 0x23bc0fe400781e6 0x24e11c8cdc8023) (w 0xcea051c19b1181 0x1ca41a340f181de 0x164c3388d568273 0x56e2cc8560827b)))) (q (q (q (w 0x39aa026c04d0915 0x16d20c3c1d10966 0x17bc2ef8295045e 0x79e2b1877c8337) (w 0x11220fec4b30811 0x113a102c411095a 0xb044c440418082 0x12ec13942199a5e)) (q (w 0x8de4da8c08845f 0x19c434a8a4d0911 0x155c0e58b6684bf 0x202436588b284c7) (w 0x9e639789ba84cf 0x176a13ec25f09c9 0x287c20a85f9151a 0x1c1c18d428d93b6))) (q (q (w 0xb3e2d0878e8583 0x1fea103c20718c1 0x180420a862b0156 0x3fc21140ab8d7e) (w 0x27bc4c4861485e3 0x22fa17ec6711522 0x22dc2cc87170526 0x228c1d787350716)) (q (w 0x1f3419e4293878a 0x320c61088b5116e 0x23041e288a3075e 0x2dda185c8b90526) (w 0x251445f431b8e72 0x230419e8875106e 0x194c3e5431d9172 0x22dc45f86270b32))))) (q (q (q (q (w 0x22d437687391726 0x22e418583af063a 0xf1445182931182 0x185c18d80468617) (w 0x12aa18dc4db1442 0x1c2c3278bcd0962 0x18c435e86ed1bee 0x22d46548e36863b)) (q (w 0x22fc45b85c500a2 0x2443e830303e2 0x229c45f831b0032 0x22dc2cc81931142) (w 0xc2c3948c211182 0x229c73d83bf075e 0x2614983c51146 0x21e441081fd1165))) (q (q (w 0xebc2cc88bf1962 0x230400483c51146 0x298445a40518526 0x22dc3638c31117e) (w 0x1461e288a300a2 0x22844f285630eb1 0x286c67381f510e6 0x22e44598739117e)) (q (w 0x1bb40d4897c8327 0x64c45b8555117e 0x2445980511172 0x261d782931182) (w 0x2f22028c6d70031 0x173c0bc41938dde 0xd1428a8053009e 0x164428f8c01184a)))) (q (q (q (w 0x1f3a0bcc31117be 0x118c47041a98c56 0x24744b941fd82ea 0x224405e88928527) (w 0xc6e001843c8617 0xcb622d84650b05 0x22d448d825d0f81 0x1cd4371863f0006)) (q (w 0x15cc6d9425d8d8a 0x25a4001853a8667 0x8ac52a425d84ba 0x26242358239134e) (w 0x1cac6b482190d0a 0xb7454889ef109a 0x38742c68819103e 0x7143178e6b1622))) (q (q (w 0x269446a84870966 0x25ec38386090992 0x26b43388003116a 0x63a19ec54504ba) (w 0xebc19e80030d8a 0xcfe2f785de831f 0x18bc46a89a70ae2 0x265c0c7857b0df6)) (q (w 0x22d4362891b067a 0xebc12e89ad0006 0x1bec22389a6831f 0x26b44cb897b1352) (w 0x386c596433d84ba 0xcf438389a5030e 0x1c844b486510572 0x246c0c786610e3a))))))))) (q (q (q (q (q (q (q (q (w 0x19c400188b50d8a 0x3a6a0c3c3af135a 0x332c4c38439111e 0x165c41b884d18c2) (w 0x39ac43a88770b1a 0x235425981c50e56 0x26a43838609134a 0x92c00188b512f6)) (q (w 0x1bac1d789ad0ce2 0x10a451089a70c4e 0x2120c7c25d030e 0x1854439828d0746) (w 0x269c0c789970d7e 0x1bac2148a210c4e 0x26b448d83af030e 0x99409d408584ba))) (q (q (w 0x1b8c18883410482 0x292c395413b8d8a 0x246c042813a830f 0xebc236408584ba) (w 0x2cb463d80cc8277 0x269c111846d1c36 0x246c36b83110b6a 0x1ccc4d2813b135a)) (q (w 0x246c19f808504ba 0x2fe00180be8277 0x2a3c12e418f8276 0x63e0c789691236) (w 0x39aa132c34d12d1 0xd1c596828d875e 0x2cb406642b9981a 0x8e41f983af078a)))) (q (q (q (w 0x1f4c3b782b905fe 0x28840d589a70ce2 0x63c12e891b15e2 0xe2c4d284b30e6a) (w 0x22d409d8265135a 0x25c0cc413b8006 0x3dc0a140978b46 0x66613f8018831f)) (q (w 0x3dc0c7802f0b95 0x1a320c7c0030a46 0x148c345839b07de 0xc0c78719109e) (w 0x642c4885a831f 0x1c403a8a13112a 0x19c4056825d828a 0x1bf40c28627136e))) (q (q (w 0x62056c5231202 0x2b4001422b8456 0x148442240ad831e 0xc0c780ad03f6) (w 0x39c18a833a815b 0x268464b85fa831f 0x20b403a898484cb 0x12340f08a030d1a)) (q (w 0x1bfc472853f0b32 0x148c25985bb0486 0x1f9a13fc003015a 0x1a3415cc82d00ea) (w 0x1f1447e81e11406 0x189c23988df1036 0x148c37e8415026e 0xc13f89a1137e))))) (q (q (q (q (w 0x9fe05685bb0486 0x9fc19ec5230c2d 0x2404018427f8006 0x4da13fc00304fe) (w 0x9fc48081fd0a46 0x2b42dd82430006 0x105425a84ea815b 0x1f0431f41378d7e)) (q (w 0xc05686fd11ca 0x90e0fb8636815b 0x9fe35086ad0671 0x26c41b2c6170031) (w 0xdf62d4821286e3 0x35c1ca8e7b08d9 0x168426b40d7841e 0x35c07d8280841f))) (q (q (w 0x27bc35180a88737 0x166c32c8c131522 0x2d1c1c283750fea 0x10d415d862f001e) (w 0x235c2b18c0b09fe 0x130c37683c11366 0x48c0b882730d76 0x1d8406b80f30192)) (q (w 0x1fe2054c0ad0736 0x5d613986bb02ea 0x3ec07980c9136e 0x10d43b0839b01ae) (w 0x5d2054c0ad0152 0x1d400c40ad886a 0x10545628bc281af 0x1a9c36384a511b2)))) (q (q (q (w 0x10d40588b830196 0x1c4c313850309b6 0x2c475284fc8163 0x2c629586ff11ca) (w 0x225416e806b1c0d 0xc4c63389b70032 0x4ac05888d71d4a 0x65c58440b191ca)) (q (w 0x130c47285930626 0x237a065c0b10aaa 0x7b406541758b8a 0x237a058c0b102ea) (w 0x7b409581fd027a 0x32e37f84db0356 0x17cc0d78c4d0045 0x206443c870f124a))) (q (q (w 0x277c57c89e513d6 0x164c5588ab71006 0x17144e184350dda 0x1b0c09181710aaa) (w 0x23d2011c4c30152 0x30c2c485a1083a 0x26dc4d9862f0576 0x2c406580230e72)) (q (w 0x1ec2011c0a917d6 0x2ec10a40b18dda 0xc061c5231106 0x20b412187e68197) (w 0x4f60fb85230176 0x92c31f8acb0dcd 0x8c00181af8a46 0x2ec15c42158bda)))))) (q (q (q (q (q (w 0x90e29181e11406 0x30a05dc5230175 0x2a416c85e30256 0xae601180030a46) (w 0x2d241c8832f02a1 0x1bb42aa8599032e 0x1a9c3b24391882a 0x26dc61881fb0e26)) (q (w 0x18ac3e9813d0722 0x6412182b911fa 0xc29180a9042a 0x19f432042158046) (w 0x36f415283730822 0x6f45688151157a 0x1b0c44e819700d6 0x16642aa89c30dda))) (q (q (w 0x252400c80a9027a 0x1b1c61889b7067a 0x8c0018215137e 0x65c2a08a1282a3) (w 0x20b403f87c90192 0x7845018d31027a 0x26dc2aa815111fa 0x26fc19e86c71862)) (q (w 0xc29180a90d86 0x1ecc03fc2150046 0x5462918056827b 0x6f619e824311ed) (w 0xc09e858902a2 0x14fa09ec2150046 0x1554259813d0b32 0x30c03f413d80fe)))) (q (q (q (w 0x4aa061c0230006 0x21cc4f280c30162 0x4f403f80a91822 0x2134206808682a3) (w 0x2184434877513de 0x158c05884b710da 0x35944d988950706 0x30c0fd81f70256)) (q (w 0x48c0b881510b46 0x1fc31786ed0152 0x20b43f34087827a 0x6f427e873904ba) (w 0x18bc3388087141e 0x2ec10a807f027a 0x8e01180030a46 0x1fe01182730195))) (q (q (w 0x7f46c180df0665 0x6ac0f681e111c2 0x1b0c26d867100fe 0xc48081850152) (w 0x24044e5802304e6 0x8e01182730006 0x1fe29187c91405 0x822043c4cd0f91)) (q (w 0x30e26688150e06 0x8c4d180871906 0xa043c5231202 0x389c0c2808704de) (w 0xa02043c0230502 0x7b426e40238046 0x21cc4f2866b11b2 0x6f426685991822))))) (q (q (q (q (w 0x2a42e28003067a 0x194c01185290d92 0x30844d840cb810e 0x4f604386530046) (w 0x1af43878b8f0661 0x32c30b813c82a3 0x26c2065c0230a52 0x189c39c86850966)) (q (w 0x15ac5d78c050c2e 0x14a404384f9081e 0x1ce41fd413d8046 0x12cc16e812b11ae) (w 0x3d431786850d0e 0xdb41c18545027a 0x209c423870d0e16 0x2a404386bd10c2))) (q (q (w 0x2e74508412b8046 0x383c3f3800300ea 0x21c1e780e901f2 0x50203ac0230a52) (w 0x8c2948123023e 0x133454a850e81f3 0x3e42c98003037a 0x2a44011852900ea)) (q (w 0x4ac4f78c110b12 0x21c37686710196 0x168450e800280eb 0x27bc608858900ea) (w 0x1bb401180cb0256 0x15a03ac671010e 0x2a2202bc0230a52 0x14a40a0814502ae)))) (q (q (q (w 0xc2d0811f1842 0x30441d7858900ae 0x8c043812319ce 0x93c0a8405780ea) (w 0x26f454b88d70706 0x2994311869b0472 0x1b240548087086a 0x19c454c80230a52)) (q (w 0x20dc43d87570c62 0x279403a801910ea 0x21c376805710e6 0x1d63e480c280af) (w 0x15c0018dd9099a 0x15e01185290d92 0x1b246ec852900e9 0xa03ac023099a))) (q (q (w 0x15c03a80c38b8a 0x1d6266807e80af 0x16643768bb90151 0x1fe043805711fa) (w 0x14a403f89bd11bd 0x26f203fc0570046 0x8a065c0230a52 0xef446f407580ea)) (q (w 0x2a454580cb113a 0x164c0118529010e 0x15c03f80750006 0x1fe07a877080eb) (w 0x15c03a8c21136d 0x1d4471b40238046 0x1d613d801880af 0xdb41bd82230b5d))))))) (q (q (q (q (q (q (w 0x15740e28ad6810f 0x24b411b8ce68197 0x279454889ef0c9e 0x15642a48849108e) (w 0x194c2f48ddf0d0a 0x19c425986ed0d7a 0x15646ef40f98c5e 0x6c4451411f8cb2)) (q (w 0x1fdc450412b8386 0x6dc45b412b8256 0x5209ecab311ea 0x230a0dec84f0396) (w 0x22da0f0c1cb037e 0x150a0f6c4df0f22 0x3dc07380150362 0x545558344802b))) (q (q (w 0x6ac188852b06b2 0xc440278344802b 0x7ee2618ce483ef 0x82600a81f711cd) (w 0x85607b80e70fcd 0x82410a852b1d51 0x3cc7534015802a 0x71c46b4015802a)) (q (w 0x17bc36c8b81112a 0x3dc09f8077005e 0x82600a88e50356 0x11bc0fb89c9109d) (w 0x84a09fc0f3027e 0x7ec01841f78b22 0xc64cc819f134a 0x39c0de8c930a46)))) (q (q (q (w 0x22540fb80c901f6 0x23d409f88d7038e 0x82400a83cf0356 0x148c05688d4827f) (w 0x7845c081bd1926 0x3cc07d80e7147e 0x72c10480150192 0x7da056c13f03ee)) (q (w 0x6c40df88d701e6 0x225200ac015015a 0x22da056c87d03a2 0x33fa09fc1cd03a6) (w 0x23442785b510de 0xf2407e80eb071e 0x7dc1a285ef1c36 0x6f6188891f08da))) (q (q (w 0x186467f8d130b69 0x1b441c782b1011a 0xd142f78e1b01fa 0x744472846d03ee) (w 0x5940d58311037a 0x5409f80ad027a 0x224c26184ee827b 0x225c12282170c3e)) (q (w 0xac444888590b6a 0x3f408080eb071e 0xd142f78e1b0192 0x191423681f711ca) (w 0x6f609e8311039a 0x1b440e3c2451531 0x6f40e6c1f7068a 0x4f40b280150622))))) (q (q (q (q (w 0x5418881cc837b 0x398a0e6c13d02ca 0x23cc42f8671108e 0x386c0bc894911fa) (w 0x2bc05b808d094a 0x14c122801919de 0x6ac1e787e7009e 0x16d407580fd075e)) (q (w 0x23941a285ef071e 0x4f4188846d03ee 0x2be0e681b7037a 0xc440f681c70689) (w 0x22fa05bc015015e 0x8e443888b9147a 0x1d8c01f8c4f0c2e 0x16442498a310a3e))) (q (q (w 0x10c4012413d91ca 0x17bc39e82490302 0x22ec18881f7068a 0x7b4095813d116a) (w 0x4f600a80af016e 0xc441a285ef0491 0x185c29288d282f3 0x140431788d9004a)) (q (w 0xfc54c843511be 0x6de46d88d50582 0x21c46c8a3d11bd 0xc8401f86170472) (w 0x124c28f876302f2 0x4f40e188c7036e 0x4ac0f680b70b22 0x9ca00ac015015e)))) (q (q (q (w 0x4fc056408797f6 0x2be1ea8272815b 0x9ca05bc64905a1 0x1aec0c940ed81da) (w 0x4f624982c08257 0x9ca09fcbdd04e5 0x7c4189417999fa 0x6de35c8b448327)) (q (w 0x191a0dec3111241 0x1aec05a41c389aa 0x71e472876e816b 0x1a5a0e6c6431081) (w 0x1b0427341f78116 0x85616282188413 0x11fa10cc6bb13ad 0x6ec3b5423783ca))) (q (q (w 0x18e35e80628487 0x399212ec6290f59 0x17a41ad81a90e02 0x1f7c51a8019004a) (w 0x17b413c88071072 0x200c4ed8db9034a 0x1aec31584c31586 0x1392012c41504e6)) (q (w 0x69626182730d76 0x6213cc2ff0031 0x89400c427b8602 0x88e1118018844b) (w 0x62152c2f90031 0x18f400c42b9860a 0xb1617d80188583 0x62134c2690031)))))) (q (q (q (q (q (w 0x1ec00c407d80fa 0x1e603c801880f7 0x62039c0730031 0x9ac00c42298452) (w 0x906120801884d7 0x62113c2270031 0x9c400c422d845a 0x916122801884e3)) (q (w 0x6213bc2770031 0x92c124401984ea 0x8d612582348493 0x1d52125c24b060d) (w 0x2a4c4a842759cf6 0x1802168c5e915b2 0x287c2bb874f065e 0x315a17cc4150aaa))) (q (q (w 0x23941a383f10482 0x239420542fb878a 0x23dc04c889685ff 0x20ec04f409991b2) (w 0x39cc3f3409f90f2 0x9ae03d80d704d6 0x1b4c017802d0c21 0xbe1228346805b)) (q (w 0x187430d82c70099 0x27bc548867119ce 0xb1e32183730702 0x9d2180c3190fcd) (w 0x6405c8241011a 0x3943f342758572 0xc160a0882d1106 0x133471b8e051721)))) (q (q (q (w 0xc4e03e8144860f 0x1f9a190c2c11119 0xcbe35984d11c46 0xcf616081a91361) (w 0x1321acce291c6d 0x18746738b6f0772 0x20d442488730c36 0x135a1adc6ed0ce2)) (q (w 0x19c404843918706 0x51e54481468123 0x27bc6588d6308ad 0x324c0ef81468737) (w 0xd1473b8a62828f 0x10d416743ab8a22 0x3dc1148334859f 0x284197848081ef))) (q (q (w 0x2862ea859101f6 0xe608180390b95 0x10bc2c4817b18c1 0x1f9a0bdce371c1e) (w 0xcbe1b5858f01fe 0x9221acc4cd06b1 0xc64739834305a6 0x28622580a0877b)) (q (w 0x26621dfcc69175d 0xd145d78239055a 0x1ec427831904d6 0x18ac21a805b01ae) (w 0x1e342b589b6855b 0x50c06481630ff6 0xab413984c3082a 0x225218cc3651362))))) (q (q (q (q (w 0x23d43e88147141a 0xde41d782cf0a7a 0x6ac12288d7068e 0x51454480fb01ea) (w 0x10d4011896b0286 0xd944d882ad0c56 0x51e18c8999136e 0x324079803111ad)) (q (w 0xab612082948063 0x26c20b0c78502c1 0x1cec37185010582 0x25ac1a286a7136e) (w 0xc663178800859f 0x213c53483af136e 0x8c1678239048a 0x9cc281819f086a))) (q (q (w 0x67e0a385291332 0x582167c2410a71 0x209c02480051522 0x13bc4a882d101a2) (w 0x26c42f4862b004a 0x25fc10b8229045a 0x14a44cc84c3086a 0x160cf8017028e)) (q (w 0x12dc2f387e107d9 0x8c444a860d081e 0x66411c827b055e 0x10d416086c700ea) (w 0x9ca024c9b70c5e 0x9ca0b0c4c30e0a 0xb3c03a423193b2 0x8c44d882c10092)))) (q (q (q (w 0x247c0b088f5136e 0x14a44cc802312d6 0x140cf807b028e 0x12607d837c800b) (w 0x140c02480310bc9 0xd2c2c8802312d6 0x16011896b000a 0x19c4548895d08ad)) (q (w 0x126115842c8063 0x1ec138818f0fcd 0x28e45ec414781ae 0x58600288b70dda) (w 0x247c1118e1b08d9 0x3bc0fd8998833f 0x9141c787e711ae 0xc4448f83450bde))) (q (q (w 0x67c2e580c90b6a 0xd341a8816111ea 0x235a118c005116e 0x40c07e899903f6) (w 0x67c2e580c90462 0xd341a8816111ea 0x16d207ec005116e 0x23d448f819f067e)) (q (w 0x26e44db82bb0b42 0x22dc1a6835101fa 0x1cc6e040fd800a 0x26c4160860c82c3) (w 0x9da0cfc5e70bd2 0x28da0fdc3410f86 0x17da118c3b50cfa 0x30d435e865f0436)))))))) (q (q (q (q (q (q (w 0x9c635e83810cbe 0xe541f482410379 0x36e448b82a2855f 0x259a151c5e90352) (w 0x276c0d442cf8716 0x1d2c04442d18fb6 0x5b40b7814f0042 0x1c941c988cc8113)) (q (w 0xaf219fc5450aae 0xdf6113808d04f6 0x1b3433382270c19 0x35c03d87e68783) (w 0x35e135814480f7 0x62135c2230b5d 0x1d8a1e9c24500e6 0xe8c13543d5848a))) (q (q (w 0x144d2426b8b4e 0x59e0b384588747 0x23021f2caff0c39 0x199c1be43ef8716) (w 0x1534384847087f7 0x1fa432c87108813 0x1a095ccc70256 0x16c0cc400783de)) (q (w 0x27945ab80b48333 0x230205ac555143e 0x2202205c8ff0372 0x23ea206c1cf0372) (w 0xa9422944138572 0x12fa20ec1f507f2 0x2e424d82bd08fa 0xe8c45b40b9811a)))) (q (q (q (w 0x22fc16c88b88747 0x18e20a80628847 0x1a1c34282dd17c9 0x10c621c890c885b) (w 0xb5602982d50491 0x311a030c06107fd 0x1e43f3443786e6 0x1474183407380e6)) (q (w 0x1f9c0478160887b 0x69a005c2f10016 0x16c00c408f80aa 0x29a43f342f185ba) (w 0x23340d988ea88a7 0xf1401741b383c2 0x11560ed82fa83c3 0xfc413c82a5038d))) (q (q (w 0xfc645681ab0012 0x20ca22bc2b905f5 0x12cc6a1445d8482 0x1124030844e88bf) (w 0x145c1ff8d7a80c3 0x5da1ffc42f0872 0xc5c15642cb8596 0xab61a18347052e)) (q (w 0x295c6c786770655 0x1c9414b8651107e 0xc5c1208393052a 0xebc1a183470d5a) (w 0xc5e47283b50762 0x512166c5970599 0x2ec0eb844980f6 0x8e46c244638a46))))) (q (q (q (q (w 0xc417e842f08d3 0x11ae33885fb108e 0xe9c046814906bd 0x192c0ec840510f6) (w 0x59c43e86f5061e 0x162423582f307b6 0xac23186711cd6 0xb341a681710a06)) (q (w 0x37820a4c8e50966 0xe6c06b88470f56 0x228c2918d210ce2 0x1016338855a86bf) (w 0xd7c0a485bd07ba 0x154c2a381650a8a 0x364a0a4c6c5069a 0x39ac1bb836f059a))) (q (q (w 0x5242cc8045037e 0x140c01585530a8e 0x526259834d02e2 0x1b140a483d9062d) (w 0xac2a985470a8a 0x12cc1a681710a06 0x65c6018e6a8293 0x6fc0f5837706de)) (q (w 0x35c2cc83b7008a 0x148c2318d2111fa 0x5c40a488bf0d8a 0x35e2a98547069a) (w 0x39aa03ec07d0515 0x5262cb84a70cf6 0x2472173c6ad05cd 0x1b143138d210c5e)))) (q (q (q (w 0xf5c48840d781ae 0x12cc2b48597059a 0x16343798db4859b 0x5a2166c4b3059a) (w 0x11a417e4169875e 0x2aec415842f02d2 0x1a142c488471096 0x267416684770656)) (q (w 0x23c2166c4b312ee 0x2244459804700fa 0x140c0e981d1037e 0x59437f82cc80fb) (w 0x35c03e8c971342 0xb36728891c83a7 0x108445c8cd102f5 0xc5e266851b0e06))) (q (q (w 0xc5c21582c11725 0x12cc2c385c6862f 0x39441a6831686bf 0x146c481832f059a) (w 0x15140e984cd0922 0xb3631789a083a7 0x35c0e986271726 0x74e73e843c81af)) (q (w 0xf3c0d983631185 0x6cc66481448367 0x1f6401941b3975a 0x363c41f839b0a2a) (w 0x105403d81b30b12 0x19c405d82090966 0x148c19088d90c52 0x237c46d88cf0aa6)))))) (q (q (q (q (q (w 0xd3445040338aae 0x35c0c085570066 0x4141ac4033869a 0x10ac0e984e0820b) (w 0xc840d9c0e900f6 0x146c1068903020a 0xcc2668e0f0922 0xce2dd854501ae)) (q (w 0x35e1e785bb0d55 0x1b1c0e9c2c10dc5 0x3e439d899b06c7 0x25dc4ce85bb079e) (w 0xcc06b85551342 0x6fc2cc8bd68737 0xcc1cd89cb0966 0xd3423188c087b3))) (q (q (w 0xe6c0fe83d911fe 0x20fa019c03301ae 0x35e47283af055a 0xeaa156c8e50a71) (w 0x148c37386a50d4e 0xce1a580328737 0x22fc17784b31939 0xf662d987f28757)) (q (w 0x18cc17784b3087d 0xc16291830487bb 0x41628d81050419 0x2e21fdc3a707f5) (w 0x55403987e7006a 0x76453b818902c2 0x23413d83a7050e 0x2ce444a403591ca)))) (q (q (q (w 0x19c40a281eb0122 0x26c431480bb00f6 0x282c291834b0642 0x124c0aac033136e) (w 0x3600683bc82c3 0x2f2c60d84a91411 0x2f4c73a41d98ce2 0x147c2d68a9d0a2a)) (q (w 0xedc26c43bd83ba 0xd941a688a31172 0x147c1de837b123a 0x7bc05d8448877b) (w 0x55428f834b077a 0xcc2a28161030a 0x586082846082ab 0xd1c1e082410559))) (q (q (w 0x124c0c243bd84b6 0x236221fca0b0843 0x158c46f836504ba 0x282c28f834b087e) (w 0x554019854502c2 0x5ec1d7843c82c3 0x26dc19089b10a46 0x11220bdc9990696)) (q (w 0x83460280e90ba2 0xa0412ec5231c1e 0x2520bdc17b0696 0x1fd408681630982) (w 0x2ec03d80910286 0x1b9c4d889b70c4e 0x614362834b0642 0x148c46b80df0ac6))))) (q (q (q (q (w 0xedc2d2409589b6 0x98426c84d71b9a 0x236c46f88d90bd2 0x22142b1854d0abe) (w 0xd2c1908493030a 0x48c0b8817b012a 0x1514281815502c2 0x309c1d440338066)) (q (w 0x4360fc8312812b 0x22da0aac34f1165 0x15544ba4127824e 0xc920b0c96712d6) (w 0x141c73586f508ee 0x12cc54d81b90656 0x17b41ec856711d6 0x58e4b986710b12))) (q (q (w 0x38dc2178b6b013d 0x25ac20785890966 0x58c0bdc96d0c52 0x383c4b588ad12e6) (w 0x152c28d85450922 0x58e37f80330a36 0x19440d8a1f0021 0x35bc2e384330872)) (q (w 0x4631784b306be 0x386c1568241068d 0xa72032c8e511d6 0xcac28386f50776) (w 0x19c40dc8a9b1cd6 0xf04354833e83f3 0xef403283cb0cce 0x239416086c5031a)))) (q (q (w 0x7e62cc81f8853b 0x23aa162c2c51bfd 0x17b41a781f9053a 0x12cc2b385530dfe) (w 0x1f6214ec96b12e6 0x1a465183af1b6e 0xb9c44586eb0686 0xa1c1d38035067e)) (q (w 0x19c4362854500ca 0x25ac2ab88cd12e6 0x1944472818d0ace 0x25ac25985e913ba) (w 0x1b0c4b986710ace 0x6b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14362550358),(2,123155570753623),(3,8302007697010741805108),(4,106115691118616),(5,2720987676172014131657184407324875306564722728),(6,1204265),(7,563012082607030357),(8,153825244167971894370094424341985618034713),(9,15348200035464847679556),(10,4362502177),(12,792724804889280552),(14,12101532525202183069701),(15,6653432572926306143540192748372038),(17,1581209),(18,55531176370198),(20,15385039450175134900229),(21,876630),(22,70126147137343280271925381),(23,12751790120),(24,227056735289414),(25,118203741642805),(26,2821349192519582040324491707632681805655900185),(27,73753035317191154599231637),(28,118211795263540),(31,16913277052),(32,812177525656234229365937078311),(33,500955129575731389940846596214444041797698),(34,436884902009806879),(35,119302783664152),(36,125904013918248),(37,508954591010955281),(38,32039153918680209994088487),(40,125906698272808),(42,1630351),(43,65289927318506258578948228),(44,8412431456273702166628),(48,54500498020118270004728277602044026898),(49,15385147569556373020725),(50,864785690750418974),(51,1843241),(57,80274080735272),(58,1044926384022028328),(60,79723788017704),(61,84122438541352),(62,532378295753867628045387759649),(63,123709353599129),(64,1720443782971269151),(65,1135041262087045312),(66,1153060607189762100),(67,1531271707766267929),(68,212523987742980980700956184073507477238047535863595024),(71,999908531435208863),(72,1860105407789146216),(73,11945893927),(74,7084410015747748888629),(75,86441110967250403264249873),(76,8412377381734373883920),(77,8781505959783715446919),(78,4422080338314117699579800034803847),(79,1927602769901633606),(80,1031443076219084852),(81,9297843639466133823521),(82,37783211944482009084559392),(84,12953264180),(85,454914145603846164),(86,1008889889078911009),(87,436896998315573313),(88,1711436583582212125),(89,4219246330294658315468693994274948),(90,126035128903314407644692500),(91,1711473419906539573),(92,4543725269871864853119043906969736),(93,14429659283),(94,16979255381),(95,117653516066869),(97,117658012754017),(98,563012082606768176),(99,117108525670534),(101,309521886338924833163572387865),(102,508962289538809894),(107,1819512527936544808),(109,4612122919271846379549),(113,13577312605487772336169),(115,84122639949876),(117,86321663205428),(118,436896998315261972),(119,117107988783156),(120,9002970472558433034292),(121,86321931657268),(123,846760851511083048),(124,37783101304554912416809013),(125,117108257234996),(126,123151745474625),(128,117108525670452),(129,117107988668468),(130,8117535783460545953845),(132,954848893111279669),(133,1585320401322909713),(134,1013428673683005480),(135,1026939476591665204),(136,14647012049144898576388),(137,125358688600148),(140,12987070839973862416409),(143,37783212016546201333268557),(144,15385052987366054330388),(146,549492487027695647),(147,1008889885857587241),(149,8032775075259019681438149892390972),(150,287233524395634517416398233620),(151,33550827814639045165137964),(152,633901773675207332047424340128),(153,1029997548335838108322143698969),(155,30528956027997583424258065),(156,1031430428681322548),(157,16980295766),(158,139103321686044),(159,549486988999696413),(163,9003060530805272379432),(164,53331616055328),(165,14056873898312282120217),(168,4237560856142700392419026187034488278933192740),(169,163420175329391131706479656964),(170,954846689523834921),(171,12751806599),(172,4237311749177297981555786200275051154778791982),(173,210013230948383),(174,117110941655092),(176,9298167936027263213632),(177,76472823200361345253613621),(179,2292174755704676234238833057022001),(180,122060220710975),(181,37783433323425292444385340),(184,548888),(185,138546787024920),(186,85768417239068),(187,32038895686787773401235486),(188,391859900852183065),(189,37887541691807867800531584713239699520),(190,121510330744989),(191,1481734860644581396),(192,14227767320),(193,138555311251642),(194,16912449632),(195,36876406957862187805835326),(199,1098968479300739124),(201,1153027618351849617),(203,9664471121),(204,1044931881579380745),(205,1139536612289691700),(207,73753182868591653694472232),(208,1008911876090142761),(209,4058720597063177322528),(210,1531274456680013844),(212,195720318328917),(215,125358755225641),(217,310374741539290053021954741949421558202408),(219,14020088513049668362285),(222,869289297223893044),(224,34155881083317010591031378),(225,122060220776595),(227,12953436332),(230,277331515718263861816842534956),(233,140753864794152),(236,2535581006340877002162003790659630),(240,106113543495720),(243,14020088513048594620445),(246,1008892088639037473),(249,4612140935321771155488),(251,547233879785268492816664821893),(252,2515298596737446724199836234801177),(253,70124671208640358487703592),(254,1135023664799686749),(258,12101532540046731223110),(259,549501283724935238),(260,4169459612147069132845),(261,623991905946860888497117528197),(262,120960709206164),(263,4612194980716456935455),(264,34155881083312062117453853),(265,16375775284),(266,1720571877216624687),(268,14021056788619625930829),(271,14056941462203841421393),(272,10773348923201055662084),(273,95118829191208),(274,95118829854760),(275,125905692565544),(276,90718635196456),(277,125905154768936),(278,125905155432488),(279,391859901187727385),(280,210015110045743),(281,1031441424602669108),(282,1026915284114505769),(283,4462608014786254088084278891085960),(285,59156568563266547544185103954687098884),(287,1324083581899038726),(288,11745419304),(289,37783101250491923195748369),(290,11208286248),(291,29319919527919614054105110),(292,95668719894569),(293,864788446912544809),(294,563012082607046697),(296,107900909315475872514605076),(297,999917878962036895),(298,11990861078954968186946),(300,389300641935232441916208542080267184160785),(301,1859774),(302,8302025743299115163688),(303,115465624614849586819563603),(304,1616860993286873153),(305,287236244847663530706519433236),(306,13577758458552347426864),(307,954848893110493205),(308,128104984272936),(309,139099831173160),(310,454914145738465321),(311,138546787393623),(312,37783433336941040000999469),(313,8322211925),(314,4219219091986647674909079161077800),(315,1044931881714614312),(316,106114751766568),(317,97318390079528),(318,520010946504559467479931031817868660088852),(319,138001326964788),(320,14228332628),(321,990910129816936500),(322,4612194980716322463769),(325,972864941223780488),(326,7047151685448682307616),(327,1481744757524316198),(328,15906668685),(329,105563317731381),(330,102266259734690),(332,1787954343518199814),(333,1585320401457127441),(334,5132016673968795188449595510661145),(335,32519705020853701596584455240803633361169597022254),(337,32705069114395362032969415778048509946471027081282),(338,106114751782952),(339,117110606028852),(340,210014908981327),(342,11678351519),(343,869298642803392552),(344,125905692500020),(345,1135032458745126981),(347,896305396557455412),(348,106114751537192),(349,7584071767),(352,15638241320),(354,52896408282395678191190056),(355,8376944685474137492908523840249896),(357,33551602492314600683700254),(358,14227939412),(359,1139534415010627648),(360,180876911353941),(362,11208351785),(363,15385147569556373020724),(364,65289926922153753148399701),(365,15089999660526313381934),(367,977386678698819648),(371,1139540462862303411),(374,105562780344361),(376,747687701385641993),(380,126035128849273411945013301),(381,7121235933957905948712),(382,1860048775490813990),(383,116008275722372),(384,12013584516),(385,869296994543485073),(386,118208238690457),(387,118761685950654),(388,3837359667078278709280),(389,1139528367697166352),(392,1466420),(394,12013690932),(395,4361245486787049747423185657462808),(396,563012080526409766),(397,117653516066857),(398,517249969199440316076081236839647364349993),(399,15385107028362559897677),(400,125908511039528),(401,196820165476439),(403,9445872482558760181905),(404,563012082607071317),(405,279807698323500492044639010848),(406,1008927826794635420),(407,9335025397028340605062),(409,287235338153339365326766473236),(410,103365100077108),(411,1098981675118133300),(412,1098981675118002228),(413,1098976176620339252),(414,107602995137306041801941032),(425,56826413324834500674486412),(427,12101532530699741110277),(428,118761685950598),(429,69122391361823175636604669522602164255),(430,2535588431865492539136797061906464),(433,17181745192),(434,15369699368),(436,4612122917624860950560),(437,1139528917520195732),(440,1008925070498463784),(446,71335072812820728521039912),(451,9335061425275536941208),(452,188574633697374),(453,16980385985),(455,851275997957562420),(456,4612194980716926640157),(457,1139514621251829917),(458,106115557072948),(459,106115556941876),(460,139101174472756),(461,15571017881),(462,9445872497405053116589),(464,12617556020),(465,123159664394264),(466,139100905775156),(469,376371554711978228907893923864),(470,15053034108739421585474),(473,56494725401866776300593043830074408966),(478,9335097462317416439848),(479,125358621007913),(483,869299742987010207),(486,841834289473951532704092815366),(489,792723704102576168),(490,9060122664),(492,8449613206687674048671),(494,4169401061503622520864),(496,9445872510600736375003),(497,9445602264933595496623),(498,7261944472396919591301604587126804),(499,37782400143611083771740192),(500,869298643609600052),(501,1008889885857685545),(502,1477242806023618628),(503,1013416029232005144),(504,6936660354045208436760),(509,9335083920729994043432),(510,864774695634247721),(511,462820909450364640639814722193499800264722),(512,7084216325223334969372),(514,4169432588352227885104),(515,125358553669749),(516,500916415587225362380073210931871440306220),(517,9297870665461944557601),(518,711647912471568409),(521,7121298999745717608488),(524,14020088513050675093573),(525,9298118361792853803060),(526,77379554359468629039489064),(527,11953940565911115702276),(528,123709487546464),(529,564565947841177162893889282072),(531,125358554316997),(532,17181769780),(533,125358017388676),(534,7464322918785112699623181562773608),(536,1477242806694387719),(539,14020088509750529450037),(542,118211795730585),(544,12544240884268098887705),(547,279807093786790191037382402110),(548,972865490711101480),(549,125904350126132),(553,12751782020),(554,869291495777345576),(555,7121163875813977890856),(556,15053020595190753755202),(558,9334921799940172955688),(559,13577312602189237592105),(560,954846689523933237),(563,227056131227735),(566,1556532),(569,1032479775533247790653549084724),(572,17181745377),(573,563003285909807135),(577,122060220711091),(584,120960709206212),(585,16980386007),(586,128452427041132916653998094),(587,959372834509135924),(590,968361891352223796),(591,1612349146718167078),(593,37783433354946641343520793),(611,30528955996469639669587993),(612,139103053717710),(613,7895909093815544946774),(615,972894631594459205),(617,9335151503865624060082),(619,563012082607046716),(620,563012082606784572),(623,702645111263600673),(624,123160269267102),(625,1531274456545656852),(628,32039670540121858879578116),(629,287231408959917638049996210196),(630,4501514512425909108806),(631,454910297111822356),(632,227056735289438),(634,37783433390982036237852701),(637,15938549880221713530900),(639,12544308435513730375700),(640,563012082606850113),(642,2924897),(643,279807698175895012607363776544),(644,1540278906819698713),(645,37782326446705681499455508),(652,123709488275615),(664,12101573076290526978065),(666,126941712488478997090025498),(671,4612194978517903704144),(677,16980312257),(679,83569326497816),(691,12885762112),(693,1603350194404761668),(694,9335083945472898539726),(695,59489849117876472060125966590722342918),(698,105559425212480),(699,15385052987366524493860),(700,1585335794821341216),(702,1098981675117879348),(706,1135030266232430748),(709,37782068079683264107937804),(711,1139529467276009619),(712,2007092),(722,2150173131189928875084353894891550),(724,16443416628),(725,16443547700),(727,134153036398644),(730,12617809972),(732,134151090110516),(738,7584096343),(742,127558449569844),(745,17181638708),(747,1535796199994228823),(748,13134824938198975479909),(751,1139514621251829812),(752,139103321325652),(753,4612194980716322660381),(754,134153304703028),(757,130307430383788),(759,1433652),(761,193520556802127),(766,139101174136884),(767,4501442454832206561312),(768,1531279404817883156),(770,8265114240752717185182),(771,134153036267572),(773,12953313332),(775,1062977070777794724),(778,210014909112382),(797,4280153591238915293232),(805,210014103412795),(806,15089828501747556081668),(807,1711436585125765173),(817,307042983687519092713074475052),(818,37480722248663321169739820),(821,1711436584387518493),(822,968358592548855860),(828,1031422181739896884),(832,1860048775491076134),(837,140751918014516),(838,972865490711109684),(839,139098758258740),(846,8264825944947502260245),(847,4612194980715181907985),(849,1612345845901418543),(853,1135030265829826752),(855,4169401057653117149206),(869,702645110458195989),(871,9445872513898264404125),(874,684608721716158485),(877,115154464471885767787716649),(878,1098981673708707892),(880,1585320401322631193),(899,16980386005),(906,14020088505352482988085),(907,77380587377115861690359832),(908,123709488111668),(909,77378373745327714468077713),(913,1153060608667254972),(915,12618009843414641926169),(918,7748189982017836973216184903639070),(923,118207835963539),(927,869291495844470845),(928,1751958533056086060),(929,7822284264151601283133),(931,1823994134176776196),(932,1842008532686258180),(934,126035017979635242799374362),(936,896314193254432900),(937,13577312605488242360365),(939,3547445),(940,1711436585461653596),(941,86321663098932),(942,3318025),(943,14315015698960621871108),(945,1359924),(946,8597155613736376205465),(950,3547417),(953,1153060608667254963),(954,3547421),(956,3547423),(957,3350817),(959,3252517),(961,3350821),(963,3252519),(964,13134604257418381959204),(965,4612122919273859915805),(966,3481957),(969,500916249433740747871160036878566971506754),(970,14352044320389790793794),(971,1585329197751713884),(972,945823971750095858052651909151),(973,1819512527466643500),(974,1842030525603495980),(976,119304528494616),(978,3350833),(980,262463237744553761983627837444),(981,13577312605488242237457),(983,83572548050968),(986,3252537),(987,16845881510),(988,4612077878328240283677),(989,114852565098911131977089069),(990,14942340130748496445506),(991,1032479775865302696979031826468),(992,125907034718260),(993,105016045478050),(994,1585320401322631197),(996,118761685926025),(1000,3547457),(1007,3481929),(1010,1153049062989807768),(1011,9798992004),(1012,14610298737421724516418),(1020,35062427851553545898213396),(1022,1153027620096827559),(1032,12987070831177568067609),(1033,1139528367697231896),(1034,118211795427462),(1035,963850593599782998),(1040,3514721),(1044,3449189),(1045,1477237858623922246),(1049,1139516821281816738),(1051,3449191),(1052,3481959),(1055,1819512527936544812),(1062,3481969),(1073,257515709270439689015296950280),(1095,13577312602188096593959),(1101,1477237857751523396),(1106,126034501659974905484714052),(1111,196819964174423),(1112,14020088513050473963580),(1122,35062427820024499074736153),(1124,13134604260167631282212),(1137,77380587539282836839481501),(1138,163),(1139,123705729687688),(1143,32039670540121858879045636),(1153,990910679573217413),(1157,66498779238544706290983045),(1163,13209345994634998440004),(1164,83572547723273),(1166,83570400436277),(1172,169882734673982),(1174,14020088513050473570349),(1176,105559559241769),(1181,999917878961823879),(1182,14647097636781151133702),(1184,14020088513050138124341),(1186,196820165501015),(1187,1612380483202383942),(1192,13134550210374361849892),(1208,479138177930515798609600180125229056884768),(1212,188022327025683),(1216,1008911876090142745),(1231,9003002018649833971859),(1237,227055460081726),(1252,945843343459516563),(1254,188022797295698),(1257,210015110283326),(1261,3416421),(1262,2353039321721917269672125079879748),(1263,3383639),(1266,3416445),(1267,3121505),(1268,13023964333070359560284),(1271,3383679),(1278,141304223498304),(1279,141295566454848),(1280,436884901539864605),(1284,309519165997544756919495245870),(1285,1008889885857685557),(1290,3137889),(1291,1724931989905735712),(1293,9445602248436692688997),(1294,122060220833945),(1295,3416405),(1297,1049444273005002792),(1298,29319919527919614859722784),(1299,14647097639530802880533),(1301,210015110414430),(1302,16980386008),(1303,3449173),(1307,210015110414398),(1310,563012082606768166),(1312,563010433540956247),(1321,139102651064513),(1323,262470492037476332793191841836),(1328,7584014367),(1330,1612349146718290007),(1333,633901773675207329297907171490),(1338,2924885),(1341,954868679756390425),(1342,980554900497293909559236362269),(1343,3514709),(1344,9297843613625530097688),(1349,7969952793984599466096),(1352,3383655),(1357,4501514514074706370585),(1362,1711436585662906428),(1366,118757524570133),(1371,454915245585653845),(1373,3449161),(1375,31435650392705809076453384),(1376,31435650401713008331194376),(1377,188022327492630),(1379,76171329691790631067287748),(1387,309521886338924839761984585760),(1393,9445872510600198709357),(1401,202317321011280),(1404,3514711),(1405,869283249305419806),(1406,104463805612056),(1413,12544348966810663755796),(1414,1026926273861558336),(1415,140753059487960),(1416,1585329197751697440),(1417,309521886338924840862301519904),(1419,114852565098911132782436397),(1420,3514697),(1421,9445602257235269116061),(1422,563003284097769503),(1428,67101803230257777208451229),(1430,117658348167263),(1433,1531305793096949828),(1435,12101532542244747419653),(1437,134705074340055),(1438,105559626539072),(1444,29319919527918515213860884),(1446,17281951861533844799669548812526157849),(1450,138555311120570),(1452,83569393983512),(1456,34155881083315910609518624),(1457,12101573074642400837702),(1460,2924873),(1463,115465993126336620609208367),(1466,16980443329),(1468,12544222866020157857817),(1469,864776896871931929),(1470,954848893111279751),(1475,578500629091714717540809447373010123718722),(1478,3579082729299630407712),(1481,15571017941),(1482,1720571877821055070),(1485,29319919505397767626555414),(1486,1720443784515035223),(1488,117108659953811),(1492,196271215091774),(1495,15571001497),(1496,9335025395928627650713),(1498,972864940955279496),(1504,4612077876679644028959),(1509,4612194984565888761904),(1512,12987016787981905698841),(1514,12953469100),(1519,13356122247),(1521,108209708009454543634235398),(1527,1612349146718167110),(1536,140753864761559),(1537,4095582550115855319084),(1538,17181614233),(1541,4612068869479717904404),(1543,210014909112414),(1544,210015110439006),(1549,37783101322570959992520752),(1551,17181712597),(1552,15101239489),(1555,105565935476894),(1560,134155519844545),(1563,508945244021202952),(1572,4612068869479717904409),(1578,14610330271413866733609),(1579,869298643609600157),(1580,4280059004100794302484),(1581,1860055373164904535),(1587,9445602257235269124253),(1588,15638233129),(1589,12101573076292473487368),(1595,31435650392705808942235656),(1600,77681785940487368946647176),(1601,17181630677),(1611,14227988564),(1612,14362214471),(1620,119311306506264),(1627,1873557925105778726),(1629,864796144500588702),(1630,37783211921961261162004511),(1634,1855540226450571272),(1635,119688268305299409180672066),(1637,1612349146718314534),(1647,122057536045215),(1650,4612068869480053448724),(1651,210015110438974),(1652,4612122919274463871008),(1657,118761685950535),(1658,684626311486185496),(1659,436899197338763296),(1661,954842291477291049),(1664,12953469087),(1666,37782141889192951520952351),(1669,118757994471445),(1670,1585320401255530525),(1674,563012082606784560),(1675,841870561897736514734740119572),(1680,134155989606553),(1682,9298185897643912855619),(1683,12987070831176964505632),(1685,1711436585461653564),(1693,1612345847981678639),(1695,13134604257418583777348),(1706,1878056576125411410),(1708,12101532540045589946385),(1716,210014103388219),(1719,31435650401713008196976648),(1720,12544308438262912557124),(1729,1134993975838253151),(1732,37783211944482007742152735),(1733,4612181467719021535264),(1734,111225344864159681416372293),(1735,14942340134597927993410),(1736,14610298741271156064322),(1750,1868003),(1753,287231409033736142291944603668),(1754,4501514514075646296096),(1758,4501501003276764282912),(1761,8412399899736201928725),(1762,13134644787616005505101),(1766,196820165476431),(1769,12544240884268098854917),(1775,37783212016548400826384464),(1780,11946811551),(1784,16980385945),(1788,1531279404817883218),(1794,118761685926095),(1799,14899929301),(1802,1013398437112578076),(1805,105014904504479),(1806,279807698175895011507852148768),(1814,287232618070236221363242401812),(1819,118761685950662),(1823,1724939137402552390),(1831,12987016787982039588881),(1843,7583957059),(1845,4058720597062372016160),(1847,1008928926910234782),(1850,13826056359),(1853,106115691282594),(1876,1013428674085724308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696085 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac2cc81b90021 0x2c344b683fd006a 0x22b44b98553053a 0xd64b5896712de) (w 0xf0c39087fd0f6d 0xf0c1f1428791c6 0x1b141a781d2853b 0xcc0b180350e6a)) (q (w 0x76c54d88f083a7 0xe7c39081310dd6 0x1174390431391ca 0x34041e286ad068e) (w 0xc9647287350d8a 0x166454d8ae30655 0xcfc19288f0867f 0x12cc18988d3038a))) (q (q (w 0x189c2a289a1192e 0xc4e36287350dc6 0x227432882d11ab1 0x10541cf81930e46) (w 0xb4647288df137e 0x35ba0c3c671030d 0xebc0c3435f80d2 0x194414e8a6b07e6)) (q (w 0x1c8c25986ad0dd6 0x1b8c313839f0e42 0xe9e47286c50e6a 0x12cc33881b9067d) (w 0xc9416883a71186 0x1cd437186270a8a 0xd3c18985570d8a 0xcc0b1803503a6)))) (q (q (q (w 0xe7c362828683a7 0x2772143c8e50e6a 0x18a438d87af082a 0x194414388b90bd2) (w 0xe7c39087230df2 0x19c436185571142 0x15140e988b3117e 0x58c01a87350d8a)) (q (w 0xcf20e9c8e50066 0x2254328853116d2 0x1cd41cf81930e46 0xb044d884150c4e) (w 0xec3f342d191ca 0xad4039842707a6 0xc0c14a8737073a 0xa440ff829d02be))) (q (q (w 0x1c8c09886ad0df2 0x1b8c16083e10e42 0x42419287350d8a 0x85c128403b91ca) (w 0x1cc3288019067a 0xd040ff830d0ee6 0x9041e1873707f2 0xe34419815f054a)) (q (w 0xb44084803b06da 0x26dc34e88b7064a 0xb041f089990d86 0x239439a86c50dc6) (w 0xd40e981270077 0xd6019854502c6 0x42601986ab02c1 0x1c2402b830d02a1))))) (q (q (q (q (w 0x24b4071831d04ae 0x21dc3ab89e5109a 0x1bb4608887b10e6 0x22ec46088bf0ce2) (w 0x240c01a834f02e2 0x1b24082899f099a 0x151470785890a36 0x33cc22640e391ca)) (q (w 0x304443a8abb00da 0x22dc0c289b70c62 0x162428d803501c6 0x1514248840f1c1e) (w 0x22740e7835e81c7 0x57e07c88b882a3 0xd9421581e109c1 0x240c08280c701c6))) (q (q (w 0x383c248851b041a 0xd40848545099a 0x272c2aa89a081c7 0x360c2aa88f082c7) (w 0x2a0445941d38b32 0xae4051850684a3 0x23fc0ed82fb05ba 0x17b4259862f03f2)) (q (w 0x115c20542578ce2 0x42148c1ab0146 0x27a008c9c10566 0x4204fc681009a) (w 0x268c2a982570522 0x140c015825103fa 0x7c417d88f08023 0x9944488a9b05ba)))) (q (q (q (w 0x208472784b30c5e 0x304443b8879109a 0x7f400886ed0aaa 0x2ca2008c25102c6) (w 0x76c17d8cdf04f2 0x7f4008858903a6 0x46128834f11ca 0x125417a80a7089d)) (q (w 0x295c3cf84a90866 0x21dc33881d90e82 0x18bc60888751576 0x624060818a814f) (w 0x89c05c808d00e6 0x7c415c84131cf6 0xb9460d40c191ca 0x315c0608895096e))) (q (q (w 0x62647289b7057e 0x187466384390531 0x85c0cf8dcd0c36 0xdcc32783310ca2) (w 0x18bc0c480a7061e 0x25fc4d985450d8e 0x157c2a686c30ce2 0x21ec3ab856311ae)) (q (w 0x27944968875106e 0x26dc3768c1110e6 0x62669d804c814f 0x81c66583730812) (w 0x29c4d884d70c52 0x279441b884d125a 0x3044439887510ee 0x26dc338897f1366)))))) (q (q (q (q (q (w 0x8fc1f240a78dda 0x420b8a1f106e 0x1cac110887310ea 0xc3c1b983b90662) (w 0x169452b877f0f0e 0x153437686c3198e 0x23c24140018abe 0x23d457d83c51a02)) (q (w 0x24a2047c5890b46 0x1bb452b80010772 0x62af854d0b4a 0x64416e81990269) (w 0x8b451b86870222 0x1db44f7884d002e 0x2184434802f08a6 0x196c4968e7b10da))) (q (q (w 0x62e47286ed052e 0x213425b82e50d11 0x1cac0608877112a 0x415f83bb18ae) (w 0x23c66385a50316 0x140c2f682c10c5e 0x19c44bf89b30a8a 0x157c2a686ed136e)) (q (w 0x6472856311ae 0x18c047835b0b49 0x194c4bf89b30a06 0x17a431486ed04e2) (w 0x153405380011362 0xd3c2b188d70abe 0x26640c2869d136e 0x4240718011116e)))) (q (q (q (w 0x107a000c033006a 0xb0c04f4011804e 0x206441086f50cae 0x36d419585071cd6) (w 0x9e31486710b8e 0xd62538a170551 0x242c0458079046d 0x9d2047c8e503b6)) (q (w 0x1e6472822d00f2 0x2cea04fc41706ad 0xe4446940a78a3e 0x21ca060c9a11336) (w 0x237c46c8c1100c6 0x39ea060c0c10ac6 0x38e4728c6704f2 0x162406081f5083a))) (q (q (w 0x30041b1803f014e 0x147c39c854b183e 0x1082053c8e50002 0x42600080c18b76) (w 0x5620c5c51f06c9 0x277441a8d3b043e 0x194c031863b0026 0x62c4b68b0d0bd2)) (q (w 0x19c44b1896f0ace 0x153437686bd12e6 0x4e70789670abe 0x332c5e5864f0311) (w 0x25b43148653040e 0x279441b892d06ca 0x1624608887310ea 0x19c408486ed0026))))) (q (q (q (q (w 0xcc053896f12e6 0x403380010a3e 0x83448181b28003 0x259c2668e0f0922) (w 0x25ac29185450aae 0xcc00080230642 0x29e2cc80268027 0x29c084c1ab0289)) (q (w 0x1ec259828b11d6 0x4c46689730176 0x25bc291832112da 0x4011803312d6) (w 0x1c9404a83068027 0xf64301856d0dee 0x12447078b9318d2 0x133470280230d92))) (q (q (w 0x259c4ba81598a46 0x151446685570aba 0x4011803312d6 0x24442341898026) (w 0x148c0ccc6710d12 0x12e401189730c62 0x25cc0f5888b05da 0x4c0c483050046)) (q (w 0xcc000802312d6 0x233470a83048027 0x124c4b3803f0ac6 0x19c011854504ba) (w 0x601980010026 0xab2009c4b31c59 0xce22a8279054a 0xf141a3845d07e5)))) (q (q (q (w 0x1d7c0b7418991ca 0x1dd425684b50f2a 0x21b456b858d0b2e 0x1af433586ed01b6) (w 0x10440e6416f8706 0x1394271870b098a 0xf320cfca1f13ca 0x28bc30d8dcd0872)) (q (w 0x5fc04f41b39522 0x1a64163409f882e 0x287c4f284e50e16 0x1bb435e87690ece) (w 0x186a0bfc76d09f6 0x64434c8135088a 0x303c27284e3032a 0x2a444f78a2f0e56))) (q (q (w 0x646338886110ce 0x23604682270579 0x145c35982d50691 0x15bc272405580aa) (w 0x21cc43a8a1f106e 0x16b412941959822 0x74e4728294839b 0x2c6a0ecc8e5078d)) (q (w 0x23941c941eb91ca 0x836472838e840f 0x315a11bc8e507d1 0x2394419423f91ca) (w 0x94e47285de84a3 0x39ea12bc8e50e35 0x239470d425d91ca 0x9d6472832684cb))))))) (q (q (q (q (q (q (w 0x64a098c8e50261 0x23943e1419391ca 0xa5647287508517 0xada0dec8e50379) (w 0x239409c429991ca 0x66e472819a8273 0x107214ec8e50f81 0x239402b42ad91ca)) (q (w 0xabe47282ae80af 0x69a0fdc8e503f5 0x3a403d405580aa 0x12b44b88d3e81d3) (w 0x13ac184878d1036 0x18ac10d87fb143e 0x1b0c0558601082a 0xa84010816e834f))) (q (q (w 0x226a010c58b0a16 0x5343cc416f894e 0x7641fa42a1876e 0x504072807a83b3) (w 0x28542f940e5828a 0xc7c52b41418552 0x52434a881b0cfa 0x170c0d1837706de)) (q (w 0x1141db812519ee 0x11636181bf0b32 0xb14103835303a5 0x9ec11280b8824b) (w 0x22c1628125040e 0x10dc10c8a568117 0x2e63618a1f13ca 0x1a2410b823905e1)))) (q (q (q (w 0x19c40558ccb18d6 0x1fec54887df109a 0x12cc20a86010fea 0x6241348346824b) (w 0x52639a86e3078a 0x12cc05341898d8a 0x26844cd88f10372 0x166419941a39166)) (q (w 0x23dc4df81b90ce2 0x53c29a42079172 0x12b433186f3098a 0x206c48b85f50b82) (w 0x86c54887df0f1a 0x1fd43fd8a1f145e 0x17a405584150b32 0x237c47e81b90882))) (q (q (w 0x81c09288bf131e 0x89613381a30d86 0x85c15c80730031 0x14c44a88239112a) (w 0x1f7c3c681c31996 0x1fec1968e6f1522 0x19c42f4803b0fea 0x235c4d88441082a)) (q (w 0x89445b8999136e 0xd8c37f851f0a36 0x1b1439a86e30c4e 0x660c485030056) (w 0x207c2cb858d170d 0xee19984150822 0x1b0c33888c50b92 0x25cc46684b316f6))))) (q (q (q (q (w 0xb7c45689670ace 0x140c133801912c6 0x76200cc6ff0a36 0x6260f581db04f2) (w 0x81a0d1c99d0345 0x10320ecc6c31b86 0x1b0c06c84eb0326 0x29a103c4b3082a)) (q (w 0x12cc10388a307e2 0x81e281802b0312 0x8962cc81b90665 0x16640cb8a1f0265) (w 0x23f420a81930c02 0x76410388bf0daa 0x1b8c31381890346 0x146c1cf873506c6))) (q (q (w 0x103c63b41338d8a 0x222c3078069039e 0x1941fd8667044e 0x19c411284b30582) (w 0xbd20d1c0d90d86 0x332c34487a3111e 0x1954548884d1b1e 0x1fd43fd821b039e)) (q (w 0x2ac2758b4913ba 0x25b458685e90c02 0x1b0c33881a30157 0x159c4b984b301b2) (w 0x258c4b788ad12ce 0x4ce00c851b0266 0x1f7c29881931129 0x26c420a84e30ff6)))) (q (q (q (w 0x27f406c862f06c6 0x22dc4b58999136e 0x6428f851b0266 0x131431780428033) (w 0x2a4442684e50d32 0x206c40c881f143e 0x399c27585c90822 0x4c021c6c30966)) (q (w 0x99c23086c3123a 0xbf2009c1ed1416 0x1624217804d02d2 0x27bc3258b950062) (w 0x206417182eb1522 0x1f45e884b31c3a 0x267464b89a1059a 0x13628d80011166))) (q (q (w 0x3640e88e2d0085 0xef2021c4b30d86 0x21f41fd807d84ca 0x19c42598e1d05e6) (w 0x1f2099c2c11146 0x4cc05683fb0582 0x114451851f1172 0x3440a9407d9176)) (q (w 0x31dc179843901c2 0x1b0c70e8b6109d6 0x1e72099c4150966 0x1164665864b111e) (w 0x163454889ef109a 0x2d243fa87fb0b2e 0x105433884b30c02 0xf404587e682a7)))))) (q (q (q (q (q (w 0x5044e488ef00e6 0x22e28f86950982 0x1fd46c88a270061 0x3840458df90382) (w 0x6ac05681530192 0x8244ee86550266 0x228c03e84150bd2 0x22ec3178671008a)) (q (w 0x147c2598e670086 0x13448e86c30dfe 0x4c28f8a0b0002 0x146c00086ff0032) (w 0xe0c06540138a3e 0xcc46940198d7a 0x1bb454d88f10032 0x259c4d089a30966))) (q (q (w 0x2e43c940199166 0x213410a8af30ea6 0x10542088a9113de 0x206440f85970b1a) (w 0xccc2758e1d1036 0x19c425986c31622 0x1cfc28540318c5e 0x363c32d87810442)) (q (w 0x14fc08f8ddf0572 0x2384461887f024a 0x2dec0e281cf11b6 0x89404f80310356) (w 0x12cc31786710d86 0x85c5178d168087 0x142c32888670582 0xe0c6ef866b1172)))) (q (q (q (w 0x10c45088c1024a 0x42598e670c5e 0xe0c01040438d86 0x270c46f89cb038a) (w 0x99c02188bf131e 0x86000851b0032 0x222a021c29112e9 0xcc032896d06fa)) (q (w 0x23412e40458ca2 0x2204026c2b90826 0xdb402288eb03b2 0x363c3c082210a16) (w 0x377c32186510cb6 0x10c007853f023e 0xc4112809f039e 0x1b0c06c86710c5e))) (q (q (w 0xcc45140438966 0x22b4460853f0b32 0x642598e670086 0xe040cf40438a36) (w 0x13ac56b881b082a 0x23f2022c6c31a4e 0x4ba032c1b90066 0x8946d983730702)) (q (w 0xcc47e85991b12 0x5040328045095a 0x263c36a89cb0dda 0x8402188bf12e6) (w 0x146c00080190d86 0xdec35e80a48043 0x22cc4d181d10966 0x3e41b188b88087))))) (q (q (q (q (w 0x399c1a688bb1182 0xf3c48e873b0966 0x86009851f0042 0x218443386990365) (w 0x3641c180b11892 0x11631786710d86 0x28244f783bb19cd 0x6541d9859d0fea)) (q (w 0x45402f886280cb 0x168c032407d8872 0x10dc387807d032a 0x1bb401988f50322) (w 0xd344b5897f02fe 0x3644d9804511ae 0x19631786c31bbe 0x1c3c0c8803311e9))) (q (q (w 0x3640bf86ed0d86 0x235c1a6896b0c5e 0x225203ec9b3008a 0xcc47a81b5009a) (w 0x1b0c6ef865100ca 0x25ac00789b10c5e 0x26cc02288d7069a 0x2fba026c07d06da)) (q (w 0x20dc27184e50886 0x339c4398875143e 0x12dc44a8413075e 0x235c03e836d009a) (w 0x18bc1a6896b008a 0x26e406c86c30ce2 0x22dc4d98999136e 0x147c28d80010042)))) (q (q (q (w 0xec27540138026 0x1c5a010c4b30b92 0x841a588ad0e6a 0x399c0aa86c30c66) (w 0xee37f86710966 0x24f41d78d6918a9 0x2aec0f8843107ee 0x207416e8cf513de)) (q (w 0x12cc2e48e1d1032 0x13636586711176 0x16242c683ff00c1 0x2aec41085f30b7e) (w 0x21244258851143e 0x22ec25986c308be 0xe7c38b804c80c3 0x34403088ad0e6a))) (q (q (w 0x554319803b0d96 0xd3c2598e670a36 0x93c41a849e8077 0xe0c28580b51816) (w 0x152026c6710d86 0xd2c456800903b6 0x228c2c4804d1142 0x136259853f0b32)) (q (w 0x10e4218823d051d 0x47c6c8804d127a 0xec460804d8a7e 0x399c1a788bb0ce2) (w 0x55436186330966 0xd3c45f403b8a36 0x4c28f81270076 0x29d42b540138002)))))))) (q (q (q (q (q (q (q (w 0x236201dc41509c6 0x14fa02ac8db01f2 0x1862598e0f0b12 0x16c40be899f0015) (w 0x2e15c8e0f0b66 0x1b242a580a311c2 0x3e2030c0610356 0x102c47b88f911da)) (q (w 0x152c0dc81c500c2 0x39bc707406186ca 0x2062032c1050b0a 0x18403ecb110122) (w 0xd62030cb930c4e 0x133c0a8408b83c2 0xbc20980c7032e 0x3624674836d075e))) (q (q (w 0x22c47e80650b32 0x2e4c31384cd0b76 0x152c03089cb0d7a 0x237c005889c80cb) (w 0x6e40e281cf11fa 0x1b2403080650356 0x2e1e7854b0032 0x238200cc0d90061)) (q (w 0x152018c1c50066 0x12cc69280310066 0x23da018c1c50d86 0x6e4018840b05b2) (w 0x1b0c2598d250032 0x19ac01988de8033 0x29fc370886b11fa 0x18ac17c86011036)))) (q (q (q (w 0x36400c89cb137e 0xd942a580010016 0x57c460400b8026 0x2c0b888bb117e) (w 0x2e009854b06ca 0x1604707817b09ed 0xc6317807c8033 0xc40e8801916f5)) (q (w 0x29ec26686c50b76 0x2c009800106ca 0x399c1a680aa8033 0x1b0c31784b30ce2) (w 0x641b2803181b2 0x4c00585030056 0xd344b940198002 0x6600580190067))) (q (q (w 0x25b202ac2c1161d 0x10a030c97501f2 0xac73380611906 0xac01885030966) (w 0xa4c2dd873b0a06 0x400c873b00aa 0x6600585bb0026 0x13da018c01306c9)) (q (w 0xcbc2c080ff062e 0x1b1445f801306d6 0x38142644043899a 0x1334021810500c3) (w 0x16241ff40438026 0x16fc5b1816f1ae2 0x2443ec87f51032 0x277432a815301a2))))) (q (q (q (q (w 0x82402188b3082a 0xc445c86c10bd2 0x18bc45d81710026 0x12cc00588ad0ce2) (w 0xc60008019117e 0x1cec460805502bd 0x5c445d88bf0062 0x16ec009800b0032)) (q (w 0xd2c2a588ac8017 0x241834019869e 0xc41a588ac8063 0x19c40264031869e) (w 0x1b0c25988bb02e2 0xc445980191182 0x2c319834f117e 0x2602005c0130002))) (q (q (w 0x124c45b854b0926 0x377a00cc0130016 0x194c3ac8031843e 0x1d6433880308087) (w 0x18bc4b680318ca6 0x30c401889b0809b 0x13202ac62f0d92 0xd9402a8065869a)) (q (w 0x339a02ac1850d7a 0x14644f788a3076e 0x22b41bd8aa510c2 0x1af402a88b71862) (w 0xca02ac6c9030a 0x15445f89b71862 0x2c00980010d92 0x3c1b840558032)))) (q (q (q (w 0xab203ec1851332 0x2362045c1f501c6 0x22c021899b008a 0xd9431786710056) (w 0x10e35e85030e72 0x1f4021836500c9 0x22e2021c1850d7a 0x10c317803106ca)) (q (w 0x61435e80130002 0x10e02a800b0032 0x1a43f481110269 0x6b40b68089029e) (w 0x22c47e88df0706 0x270c4c78739039a 0x6a46e2821d0066 0x1f7c3c6891712a2))) (q (q (w 0x1fec3b687751522 0x105427187ff0fea 0xd944df862b0bd2 0x22fc4db89a101b2) (w 0x61400980010086 0x4e02a800b0032 0x4c005854f069e 0x2542f582e68017)) (q (w 0x2f7c2648c2709c2 0x51471b8e05033a 0x2ec421e8815143a 0x2ec03d8321099a) (w 0x2c009c5230046 0x2a444f7827c8033 0x172440d8819143e 0x50c36181ab0192)))))) (q (q (q (q (q (w 0x1ec2918281028a 0x4019c4b30176 0x148c36286e70c4e 0x3240d340438016) (w 0x26fc0a281430356 0x1bfc00c80431342 0x48c0b885230002 0x2c05d807b0642)) (q (w 0x14440ce83428033 0x25cc58e88fd028a 0x1a9435380331396 0x1ba43728c830c4e) (w 0x148c00080190e76 0x2c05d807b0046 0x50c3fa8b328033 0x4c4cc84150122))) (q (q (w 0x18bc36080311372 0x400c89b71362 0x2ec03d83210a46 0x2d440d40138016) (w 0x2a9404888608033 0x1af4317804d06f6 0x237c150816c8067 0x6ac0f788fd0192)) (q (w 0x37140a288e70286 0x219c3ba89ef1052 0x1c3c138886d10c2 0x1bb41bd862b0bd2) (w 0x8c0198973137e 0x1ec190812302e2 0x16ec0c286bd0176 0x40098523145a)))) (q (q (q (w 0x1840ac40138016 0x1334641873b1762 0x342a019c0230a46 0x17cc2e483cd0356) (w 0x1f643fa88190862 0xcc4b386c30122 0x8c319852312de 0x8c0d0834b0966)) (q (w 0x4005801300ce 0x41a589728003 0x6009800b0046 0x10bc2c48e3f1821) (w 0x2e33885130a22 0x4611080110039 0x22c43278b6f053d 0x2184413884710ee))) (q (q (w 0x316c297859f1072 0x1af415d89450bd2 0x13b2009c6530dda 0x142200ec43b0b3e) (w 0xce26185a10712 0x2c644238d8d07d9 0x10e257883b1522 0x5dc50484af030d)) (q (w 0x1eea02ac6ed14ae 0x2e740ad8c030702 0x1e5a030c6bd0dda 0x1962ae866b13ce) (w 0x7ac0c482a5047d 0xfe4152825080fb 0x1dc17f408987ea 0x18cc560407180e2))))) (q (q (q (q (w 0x1ac25a8077886a 0x15743c58a2480d7 0x3a40a2408d8396 0x24629381e31d52) (w 0x96204ac37b0f71 0x21ec2b282e90ef2 0x2042d08cbd1a0a 0x1d3452b409f876e)) (q (w 0xb841748779012e 0x21ec43985510aca 0x20465e86ed1a0a 0xdec35e81bb076e) (w 0x28e13789ae812f 0x1af41c1855d15ad 0x237c2c98db4814b 0x28c37680a511aa))) (q (q (w 0x2252055c001032e 0x2b6449889d0b8a 0x1da058c6c90291 0x4ec05889190b26) (w 0x2ac0cb81ab0002 0x2a444a340778356 0x18bc22787d9068e 0x1a425b8671086a)) (q (w 0x1dc1d189b7134a 0x80c0ff852d078a 0x235203bc001015a 0x5d2032c9ad00ca) (w 0x26fa032c06501b6 0xd8c02f878717c6 0x20641a7813514fa 0x201c4ef876d1072)))) (q (q (q (w 0x23f439381171016 0x171421a898f1386 0x189c5ac805f81a6 0x79439a8b2d0dc6) (w 0x2ae000813b0356 0x2c659e834d16b1 0x14b436481750156 0x2ae000813b00ee)) (q (w 0x79405ac0fd12d5 0x2e615d85a111ea 0x409d80ab136e 0x403240ab80ee) (w 0x235425980a480cb 0x164c052c6ed135a 0x19600080a300ca 0x2692051c0ab0356))) (q (q (w 0x1dc05189b70172 0x2c42a580778002 0x2d2051c0010276 0x409d80a30a96) (w 0x2944d7407780ee 0x12dc0348cc48147 0x18bc0f280ad18b6 0x168447a80b5086a)) (q (w 0x26dc4d281850576 0x403b80650746 0x17143d040698356 0x12052c12300ef) (w 0x1a400080030b8a 0x189c23388188157 0x77c0568baf0536 0x2f405588fd1342))))))) (q (q (q (q (q (q (w 0x8c59e8a010b26 0x1a4001800502ea 0xc00280650002 0x1a600081ab00d2) (w 0x2ae1e2834f0111 0x2c600085c50275 0x9d4044806b0159 0x1b8c313805f078a)) (q (w 0x22fc1a689730e6a 0x4ec2c986c50162 0x7145ac405f8002 0x5d4034805f00d7) (w 0x2aa02fc0010276 0x168447a80b50e6a 0x4ec1d189b70576 0x17e034805f0002))) (q (q (w 0x235445a81c50145 0x1ac02f80648113 0x17c000808902ea 0xcc41868d0080d7) (w 0x1e0c1a787d50022 0x34ac2b283ad0f2a 0x1f64387870d125a 0x34c62d88610f4e)) (q (w 0x1bb435e84350c5e 0x5e415d859f0b36 0x26cc4bf80b50706 0x61415d85a111ea) (w 0xe8c4db89a511ae 0x46000805f00d6 0x2b0202fc0010185 0x2a2c313805b032e)))) (q (q (q (w 0x268447e8baf028a 0x2cf4500805f1932 0x2f40118593014a 0xc0ba80010006) (w 0x8c59e81cb0002 0x194000800302ea 0x140ba8b3d0396 0x1a400880230006)) (q (w 0x301414040058002 0x22e4011896c8023 0x265c2b1804480b7 0x4ec4d789691842) (w 0x11600089ad1352 0x9cc0c28707059d 0x5e4089405f8b76 0x439c8c2106c6))) (q (q (w 0x4c02640658706 0x1b2437383651446 0x25bc4b186bd0a4a 0x1340bc8966809b) (w 0x17c1c180650ace 0x71a032c067008a 0x337c1fa83f90556 0x23f42c481e9078a)) (q (w 0x31644ef8117139a 0x130c04385630fea 0x25cc39c8c211342 0x11402f86bd00ca) (w 0x22d2022c00501a6 0x8c45f405f8006 0x16a034c97300cb 0x30840c085e308f2))))) (q (q (q (q (w 0x1ae011873907de 0x244511820f11d5 0x2ebc2dd8df1030a 0x1a4000805f00ce) (w 0x22b46f881850706 0x1ee40c040878b76 0x37c40c28383010e 0x17c034806b115a)) (q (w 0x142dd8001008a 0x1ae3838112808b 0x112043c73306c6 0x19c0434089869a) (w 0x17c2dd818504e6 0x43444b40878002 0x24447b85a10486 0x14941b285011172))) (q (q (w 0xb2450440a3886a 0x29943108dcd0e2a 0x1bbc3788a9110d6 0x4fc3fa8a7f0d26) (w 0x60406f856309fe 0xde421a862f0146 0x1af4000805f02e2 0x114002808700ce)) (q (w 0x9cc2f040878112 0x1ea2052c5bb030a 0x4740a6802905c2 0x9c443983e70236) (w 0xedc0d8809f012e 0x227437685a10102 0xde4048810d11fa 0x17a431586bd1386)))) (q (q (q (w 0xa62958365137e 0x19c01480951341 0x17c04388bf014a 0x4022808902e2) (w 0x4c01d4029800a 0x233c317836311b2 0x99c033873911b6 0xe2c4708c2111a6)) (q (w 0xee00088d50046 0x142dd813d0309 0x140446c40458052 0x235421a852506ca) (w 0x20601d88cd0002 0x105434f810d10fd 0x2284295836511b2 0x11404088d3069a))) (q (q (w 0x237c002803b119a 0x1600280670052 0x2bea014c13b135d 0x160409882bb0b42) (w 0x17140c289ff073e 0x25aa01dc6c90052 0xa401d8045967a 0x1aba01dc001000a)) (q (w 0x1f447881170372 0x26644b381810e6a 0x9cc002803b1346 0x1f92040c0010052) (w 0xe1c4d1408798d2 0x226011802904e6 0x64c40c8e4f0615 0x18c439a859309e2)))))) (q (q (q (q (q (w 0x268c4cc89670302 0x9cc00280810076 0x2e6a01dc0010052 0x23f40d58197022e) (w 0x1b1403e813104ae 0x21a03ec735073e 0x1be42c9807d050e 0x8c2c087350d9e)) (q (w 0x1a44e589a1086a 0x1401d89b712e6 0xee000802904e6 0x1714014407d869a) (w 0x206000807d0746 0x44a043c1d701c9 0x50a048c52d06ca 0xd2c07a807b80f6))) (q (q (w 0x1f445f87a10b1e 0xec04089cb1342 0x40148273000a 0x1f6383803e8077) (w 0xd3416740818076 0x9cc040803b007e 0x204a040c0010052 0xfc040807d0502)) (q (w 0x401482730076 0x13cc12d8ac68077 0x82a03ec6ff0afe 0x3fc1168425005a) (w 0xb40178816805b 0xb041e28ba100fa 0x2a6c4d388f306ca 0x1bfc00280f90dda)))) (q (q (q (w 0x26a44bd86c90076 0x44b484b30002 0x1f9a016c001134a 0x7da017cba103c2) (w 0x1f615c808f00e6 0xba040c08f005d 0x95203ecba100fa 0xfb4342801f0832)) (q (w 0x18bc21a86710dda 0x218415d859f0b36 0x2b425b88470fb2 0x168447a807d18b6) (w 0x26cc4b582bb0c5e 0x1400085c512fe 0xec01684db0d7a 0xc041a0401f869a))) (q (q (w 0x1e411f82410136 0x19bc1d789bf0826 0x23f451589d300c2 0xae404089e510f2) (w 0x65c4018af903e2 0x263c5cd850d094a 0xb62ac854506d2 0x193447e8017005d)) (q (w 0xd422c802d022e 0x263c4e183690dda 0xe0416540178ab2 0x17fc6de811706e6) (w 0x1bb400b82471626 0x25cc2c989c30d7a 0x23f403e889c802f 0x25cc00b81b9039e))))) (q (q (q (q (w 0xec0028c99069a 0x7c4db8001135a 0x15642568abe802f 0x5e1a78016803f) (w 0xb61d185c500bd 0x1ea017c001002e 0x16541ae8545133e 0x1af404388fd037e)) (q (w 0xdec26d87a10d92 0x22fc07a803b00d2 0x17c0178c99000a 0xd2c00080170746) (w 0x5e00b802f00d2 0x44b4804d0075 0xbe00b8c210ace 0x28c02f404d869a))) (q (q (w 0x4017837b009a 0x25a2017c0170076 0x19c00b404d9842 0x8c451402f805e) (w 0x30844b9406191d6 0x1e403f891c80f3 0x5e0028017005e 0x265c1948365134d)) (q (w 0x48c296803b134a 0xdc2017c0170002 0x4091852d0b8a 0x20d203cc02f002e) (w 0x1714457899900c6 0xec01780790ce2 0xd3c000802d002e 0x20a016c001005a)))) (q (q (q (w 0x602017c6c70582 0x3643fc4063802e 0x26b435e8069086a 0x26dc0b189a10002) (w 0xb400b803b0dfe 0x268464c80ae80f3 0x26dc03c8001135a 0x12016c02d002e)) (q (w 0x1e601687390116 0x64c4488cfb186d 0x1e439c843500da 0x44cb818112ce) (w 0x5e0168017000a 0x25a403cc7390115 0x1ee01680050002 0x1a8c198837300a9))) (q (q (w 0x21e41918ce70d36 0x2b0c4038af91072 0x24b420b82210c9a 0x21843d3812d0efe) (w 0x7462d8cc708b2 0x130c35e86ed0026 0x258c06c84350c5e 0x4e2a6855f00f2)) (q (w 0x36431785d70349 0x1544b7801280ab 0x5c03d80790066 0x4e002803b005a) (w 0x22b42958e1501c9 0x14016816500f2 0x19c01640138026 0x405f40138026))))))))) (q (q (q (q (q (q (q (q (w 0xd3400940018026 0x10202ac063002f 0xc641ef82e30d06 0x4ac3c387bd107e) (w 0x75405b80418c5e 0x20ac3d583ad0ef6 0x211c5528941125a 0x316c3e388610fb2)) (q (w 0xaec5e0801d0b36 0x1af40b2862f086a 0x5c41bd83cf0b76 0x15433886ed0986) (w 0xb40098001002e 0xb403380050076 0x25cc03380788003 0x140168001069a))) (q (q (w 0x14ac07288be8027 0x4c03388bf03de 0x601680050002 0xe8a002c5970069) (w 0x37a43b2401380ce 0xe2c4b4401783c6 0x12a40b3402d935e 0x269201dc6850d0e)) (q (w 0x14a4050402d805a 0x3402b40558002 0xd9203dc03900c7 0x106a03ec5031952) (w 0x14402481fb048a 0x4160822b0622 0x1c1c5ac83a280ff 0x94c16981fa8103)))) (q (q (q (w 0x8ac188805108da 0x25d2041c0010582 0x230403f8351053a 0xa203fc00100aa) (w 0x1fc02a807d0102 0x21403b85d280fb 0x22dc26d873514a6 0x403f870700aa)) (q (w 0x4ec023819880ef 0x22fc2e282ef0966 0x136c03b88ad0c66 0x1fc3838055116e) (w 0x20c03f407780fa 0x146c188807a80fb 0x1c1c022407b8002 0x1dc1a8807b0052))) (q (q (w 0xa72022c07f00fa 0x11602280778002 0x125a03dc31501e1 0x403d407d8002) (w 0x1d4145815680f7 0x1cb203ac24504ee 0x206408b8b1313de 0x7c40882470d22)) (q (w 0x164c5c6800506d2 0x15740e284350dda 0x1ec03a87e6800b 0x8cc2d5822b00a2) (w 0xd9200fc0010622 0x136c023805f00c6 0x1ee00083110466 0x18a00fc2c1003d))))) (q (q (q (q (w 0x18e00083110a36 0x23445081010bc9 0x10d41e785ab0b26 0x8cc03180670746) (w 0x1ec02a80450622 0x116000801f06a2 0x8cc031829d12d1 0x4022801f0622)) (q (w 0x18e00288de80ab 0x11402a829d1679 0xa744b540558002 0x7c033804500aa) (w 0x2a44b4401f8002 0x1f22022c001116a 0x724445814500e2 0x40d580a9119a))) (q (q (w 0x6ac29180bb093a 0x9cc01440558002 0x2c4406a801880e3 0x155435d8b7b119a) (w 0x1ee00083368033 0x11b203fc0010675 0x419c40818002 0x21e0008394810b)) (q (w 0x39a045c0010669 0x4077408d8002 0x2560008102811f 0x164204bc00106a9) (w 0x42d4409b8002 0x28600085aa813f 0xe62051c0010621 0x41d240a58002)))) (q (q (q (w 0x2ae00085ae8153 0x2bf2056c0010b69 0x42dc40af8002 0x2de000820c8163) (w 0xe8205cc0010b99 0x411b40bb8002 0x30e0008428817f 0x17ba063c00104a5)) (q (w 0x42fe40d18002 0x366000860681a7 0x15f206dc001021d 0x415840df8002) (w 0x38e000866c81c3 0x1a2a072c0010cf1 0x414140e78002 0x3be000868c81d3))) (q (q (w 0x1a3a078c0010895 0x410940f58002 0x3fe00086dc81f3 0xa9a080c0010e31) (w 0x42f241038002 0x436000823a820b 0x1d8a087c0010379 0x414c41118002)) (q (w 0x46e0008172822b 0x100208ec00102b9 0x407541238002 0x496000847281d7) (w 0x3ca093c0010c15 0x407d40f38002 0x4ae000839681f7 0xb5a097c0010eb5)))))) (q (q (q (q (q (w 0x409c41318002 0x4d6000819a8267 0x9fa09cc0010455 0x4114413d8002) (w 0x560008014827f 0x63a0a1c0010445 0x40a341498002 0x1460008050828f)) (q (w 0x3da024c0010091 0x400340f78002 0x536000826a800f 0xaba0a7c00107a9) (w 0x401c41518002 0xe608089668003 0x7ec12080c71395 0x14409c80a30582))) (q (q (w 0x3c40a487e682a7 0x2020a4c1390142 0x7c4d04155875e 0x1bfc1e7802e82af) (w 0x1f9a017c18b02a6 0x12405180e501d6 0x130c67288de81cb 0xb0403a89ad025e)) (q (w 0x4e40a98157005e 0xbe02480c900a2 0xbc028815112e5 0x904063873a805f) (w 0x3ae16080c303f6 0x79a0a9c0d1018d 0x287c4f28b0b0d2a 0x4e405180ea82af)))) (q (q (q (w 0x3ae0c583cf00a2 0xec40218a090075 0x211c2cf859b076a 0x179c33883190c4a) (w 0x10d462d82bb0472 0xb040fd80370c5e 0x25dc4cb80831346 0x28c00f80a1133a)) (q (w 0xbc02480510272 0x3ac038403b81d6 0x18bc65b40838076 0x56646a867102ae) (w 0x56421a81550631 0x39411c80370bce 0x20c160807503f6 0x7c05080eb0076))) (q (q (w 0x32402881390146 0x25aa01bc02f0092 0x31c4ba818b0032 0x394456896701a2) (w 0x7c0a781510292 0xdc017805106da 0x2fc12081328033 0xdc028801f12ce)) (q (w 0x22b40bc88cc805f 0x1d44b4814901ca 0x6401782c102a2 0x4e4028836d006e) (w 0x641a881808033 0x284082402f803e 0x92c24c809c806f 0x13c100845b08ca))))) (q (q (q (q (w 0x4443028c270a2a 0x34408a87e70eca 0x348407a85230102 0x28445f803701e2) (w 0xee00c800d0146 0x22fc024c73b01cd 0x1461e7818d0076 0x20401d83c90269)) (q (w 0x2df407082648077 0x12403ac01f1146 0x44406882490076 0x2840288081020a) (w 0x2df201dc3cf0032 0x344132824901c2 0x28405880810222 0xea024c019003e))) (q (q (w 0x6201dc01906a2 0x6201dc03b00ce 0x166401d801507ba 0x92c27080b280a3) (w 0x14c0278201094a 0x1d940cc8c270a2a 0x34408a87e70222 0x348407a85230102)) (q (w 0x28402888b701e2 0xdc177800d0146 0x6401d8633079e 0x16641d54051831a) (w 0xf3c39d80e7116e 0x14408d80190c66 0x1441a8801880a3 0x67420288f480a3)))) (q (q (q (w 0x148c0a2893b0b12 0xebc1248075009e 0xbbc040811101a2 0xec31983cf006e) (w 0x641a880510032 0x2b201bc01900ce 0x21201dc36d042e 0x62027c0c906da)) (q (w 0x2c4a028c0370636 0x164c0768555009e 0x9cc37680a30142 0x2e2027c2730d76) (w 0x28c2958053802e 0x6401b801280eb 0x54028802f009e 0x25cc009c01906a2))) (q (q (w 0x20402a828c805f 0x7e201bc013115a 0x35bc6c5832b08ea 0x12cc01b806d0372) (w 0x7c4b385ed0b32 0xbc33880190c66 0x644b489310026 0x4d439d402f8026)) (q (w 0x20407380750792 0x25a401788eb0092 0x16842ba402f8026 0xde009802f11d6) (w 0x2c421a80c90ff1 0xdc13986bb0142 0xbc05e816112d6 0x19c009801f12ce))))))) (q (q (q (q (q (q (w 0x1f9a009c0770032 0x6604f810301be 0x7e04780950fcd 0x27c04a813f00fd) (w 0x1f9c0478104805f 0x27c051814f005e 0xde3c0810c805f 0x170c40d86951aa9)) (q (w 0x17c401b40498bfe 0x276c2bb88a50e8e 0x206c06e80cf00ba 0x12d4085813718ee) (w 0x10540e585570d7e 0xd9c0a181d2806f 0x1f9c04680e30116 0x4fc045404f81ee))) (q (q (w 0x53c0a8801880a3 0x25402840198146 0x5345ea40518fce 0x40c028405d8146) (w 0x28c004834280a3 0x1d606480f88013 0x1de6e285050af1 0x1fe1c283750f39)) (q (w 0x1ae432e89e90af1 0x22e31582a28107 0x26c0a7812f01f1 0x23e1328080811b) (w 0x22a04ac0ad0286 0x1f7c3c6881b1a1a 0x1fec50f84ad1522 0x1ed404b408b8fea)))) (q (q (q (w 0x7cc27a80979b22 0x5c402388b91142 0x4c00a86ed0056 0xd845aa8e74813b) (w 0x145c35a80810222 0x162447b84c1012a 0x28c27a847b19ca 0x26c4cd88d901aa)) (q (w 0x101c37681fd1b5a 0x18ac09240a18026 0x170c469881b082a 0x2c6009840709ea) (w 0xf7c118829705ed 0x1e8c3e889ef04ca 0x21b4430808101ae 0x32c5528d8f096a))) (q (q (w 0x234c3a188f10106 0x1664203802b12ee 0x20e00986ed0162 0x28bc4148dd30219) (w 0x1dfc16d8aa510ce 0x165c2c68d9108b2 0x233c1bf816a8167 0x21cc11840b98806)) (q (w 0x17a431581250166 0x52c55240b3882a 0x7cc05c80b2817b 0x27405080b10106) (w 0x1bb401581fd002a 0x7a041c013080e 0x22fa00fc345048a 0x4c02388b90652))))) (q (q (q (q (w 0x1afc06a8262808f 0xacc4e088e11396 0x2c6009811b1346 0x20c04e80310141) (w 0x4c0fe80b1080e 0x25cc35c80308107 0x189c041896d12ea 0x39c37186e503fa)) (q (w 0x4c046809b1906 0x1ae42ae80308107 0x269c46a89ad0c52 0x1cec04680830052) (w 0x158c05e40838026 0x59c31d409d86fe 0x10cc1d8854d0abe 0x2664223800f082a))) (q (q (w 0x1cec32985011906 0x26cc0c286b9136e 0x26c44d2896b12fe 0x1ba007c0130106) (w 0x114427184390036 0x1044102875d16f2 0x192c34286650f36 0x287c4f78abb109a)) (q (w 0x206c40c881d103e 0x172417982e305d6 0x23640e585571c3a 0x19c431784b3011a) (w 0x26ec4b6899b137e 0x21ca00dc0130dfe 0x185406482170242 0xb9c375813d00f6)))) (q (q (q (w 0x122037c6350e4a 0x2ed447e8599076e 0xdc2ab8147113a 0x148c1cd862b0396) (w 0x26c45f89a111be 0x148c084403782e2 0x9c32a80968093 0x60435f841513ba)) (q (w 0x26c1cd81470092 0x19c431485e902e2 0x13a2013c0370966 0x2d8418480dd0caa) (w 0x8442ab826313ba 0x22cc45086bf082a 0x12cc015802709be 0x17a401b86290ce2))) (q (q (w 0x3c09d802f0036 0x22c4624027811a 0x1afc20a85570882 0xde4c789a111be) (w 0x23c4024c14d011d 0x231402488c28107 0x29c04186bf082a 0x74401b84b30056)) (q (w 0xbc01386ff0036 0x82013c08d001e 0xe6c02a8147155a 0x155c46288ad0a46) (w 0x25cc33886bf0966 0x259c2b38b0d119a 0x6c046802712c6 0x4ec37f809b005e)))))) (q (q (q (q (q (w 0x70a00dc013001e 0x1bc3f3832d0b6e 0x19440a980bb012a 0x28c269814f088e) (w 0x26dc046802f1332 0x26c44b5897f1366 0x3c09d809b0036 0x3e0aa80131b5a)) (q (w 0x1b8400dc12711f9 0x8620a81251036 0x18ac00c89a102c6 0x272c45f89b7137e) (w 0x3a013c0130046 0x108c0c040198032 0x4c011811b008e 0x270426388e08057))) (q (q (w 0xde00989a30566 0x1fc54889ef0429 0x71406588191c3a 0x190c22c88d90232) (w 0x504018811f0b1a 0x12cc338853f1bbe 0xdc20380130dda 0x18bc2598e670056)) (q (w 0x9c046801903fa 0x2a00cc013001e 0x235a005c4cd0a36 0x2c4cc8285011a) (w 0x61445b862b0bd2 0x8c01380191362 0x3c02e8013001e 0x1f200cc9ad0017)))) (q (q (q (w 0x212446a89db0bb2 0x12cc01886850aba 0x19c43298329132e 0x269435c80190c52) (w 0x3c0058029134e 0x402b400b8026 0x36c000c51b0146 0x3e2007c0130a36)) (q (w 0x22fa00cc09b01e6 0x25cc00c800b06a2 0xae00981ae804f 0x3e40688b7d0491) (w 0x9c01580378222 0x9e007800b0136 0x145a023c013137d 0xa2426086b50306))) (q (q (w 0x85c11a80c909de 0x2ec05580d9052a 0x3fc6d680470146 0x4c4d0809b0256) (w 0x1566348b748093 0x9a024c0130092 0x2ec083405780ca 0x3c4d0405d81a6)) (q (w 0x26fc01089ca80cb 0x15c007804903fa 0x19400580270c66 0x3402e40218026) (w 0x12401080a50046 0x26dc005800f004e 0xbf44138950801f 0x85c08883af0472))))) (q (q (q (q (w 0x46c054807b0102 0x3400088b30652 0x22e42f4862d0146 0x3c005809b0032) (w 0x48441a40198026 0x85c08882391996 0x48c05480c900f6 0x44b3832912ea)) (q (w 0x18b433880a3001a 0x59400c835112da 0x4c007800b0136 0x4c0d7800a8033) (w 0x3400080368043 0x2c00c809b0042 0x2601180088033 0x16646c580551381))) (q (q (w 0x447b899b0372 0x640048127001a 0x4c00786710016 0x9e00980548043) (w 0x268c47885990499 0x20d43df8d82806f 0xebc11c8ccb019a 0x2ac04082170222)) (q (w 0x12609386710136 0x238447f88210f89 0x8e46658a3d1076 0x4ac04381fd021e) (w 0x401b804906da 0x19c40108127001a 0x3c00c80270c62 0xac1f540018016)))) (q (q (q (w 0x1e22006c0010016 0x20410b83af1752 0x1b6c695836d0156 0x9c0c286b90ca6) (w 0x26c4338800d12d6 0x2c04d800f0002 0x364d680018026 0x1b6c08e84cb0eb1)) (q (w 0xca43298671132e 0x1ae41a88969001a 0xc4d389a5116a 0x4c00580010052) (w 0x91406380508003 0x28c1a280038482 0x140c03889a11396 0x6dc17b400b8002))) (q (q (w 0x1e9416d886107ce 0x19f425a84591356 0x1dc01a8369075e 0x22fc1a18a41169a) (w 0x30c0088c990c4e 0x1cec2f480a3002a 0x263c4e189bf12e6 0x42c9850309b6)) (q (w 0x4c00586ed0dfe 0x3e03a80ec801b 0x26fc4d08163156d 0x164c00586ff001a) (w 0xefa005c0130002 0xd4400588bf0026 0x3a006c9730016 0x41a88181002a)))))))) (q (q (q (q (q (w 0x25cc006809b0016 0xc0a6810e8017 0x1544e540039396 0x140c04480130006) (w 0x972001c0010016 0x5441a180ad0286 0x1446c400d8146 0x1b44c18633023a)) (q (w 0x47403140058026 0x1b40028639131e 0x26fa002c009001a 0x8c0488555156e) (w 0x9b2004c0130a06 0x244df89a102c6 0x2c00186ff000a 0x171400980010b26))) (q (q (w 0x3f400040038002 0xc4db40058006 0x2cdc4bc87488013 0xf458c8af908b2) (w 0x167c2cd883b0086 0xaec191843500a2 0x27fc05280c318d2 0x19c4314800512d6)) (q (w 0x26c44dc85e90012 0x25fc00085030746 0x1600980031366 0x2e00080030169) (w 0x28c04f801f01f1 0x45c68088f4801f 0x4605185030746 0x27bc665809319cd)))) (q (q (q (w 0x18a433880051522 0xc05180091362 0xec46440198026 0x6443088271a56) (w 0x1435c80090ca6 0x1600980031362 0x400580110049 0xc00289991362)) (q (w 0x3bc22440018026 0x259a001c52103c6 0x32ec0274005805e 0x8c0a7808101a2) (w 0xe00080670006 0x32040744009935a 0x2744d0400b81f6 0x22fc046802f11be))) (q (q (w 0xfc4b986b90012 0x19c4d684930202 0x2332004c0470002 0x3a008c8a10046) (w 0x14a00cc00100ce 0x32645e088fd0146 0x130c28180010a56 0x2400c89a104e6)) (q (w 0x94094812c803f 0x22fc64c862b082a 0x1afc0048503003e 0x7e02380191342) (w 0x1a401281170035 0x644d0801f12e6 0x1362004c0470012 0x660048d1507b6))))) (q (q (q (w 0x22e400c83af015d 0x17c249803f0006 0x2001c0130002 0x7e014801b8182) (w 0x97a010c3d70189 0x55c605883510e6 0x266c46c837f01aa 0x3452011c0130012)) (q (w 0x9600483db07a2 0x9400480210031 0xbc04680230033 0x26c28f86e70c4e) (w 0x860008067079e 0x7c0108019134d 0xe2001c0130006 0x1c00580110ac6))) (q (w 0x1b9c45681470062 0x26c08082df1802 0x16ec02d86b90c52 0x4c00180090002) (w 0xf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,224),(1,704577),(2,105558753935400),(3,968342645133082648),(4,112),(6,1581096),(7,1744936),(9,229),(10,532513),(11,8597196167024011894937),(12,8389435457),(13,1761404),(14,549501282785312847),(22,963838496421363776),(25,4612194973019741085721),(32,1280732414133502504069072015338249567231262108882120206174261891891232),(34,117653516058648),(37,508954591010955281),(38,1013427578197426240),(44,8412431456273702166628),(48,86865713807384),(51,1843241),(53,1139536065151549524),(57,80274080735272),(60,123708011421736),(66,134153036513428),(70,1286184),(76,8412377381734373883920),(77,245),(81,179),(86,1540260),(91,12685000861),(128,15101255873),(137,125358688600148),(152,1878069771674361941),(194,16912449632),(210,1531274456680013844),(268,14021056788619625930829),(279,391859901187727385),(304,1616860993286873153),(313,8322211925),(322,4612194980716322463769),(349,7584071767),(354,52896408282395678191190056),(515,125358553669749),(534,7464322918785112699623181562773608),(593,37783433354946641343520793),(620,563012082606784572),(748,13134824938198975479909),(1186,196820165501015),(1261,3416421),(1293,9445602248436692688997),(1328,7584014367),(1419,114852565098911132782436397),(1552,15101239489),(1581,1860055373164904535),(1637,1612349146718314534),(1651,210015110438974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2696085 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x2e009810112d9 0x1404682851199 0x404000800b0012 0x160008003000e) (w 0x1e142804d132d 0x403380050035 0x7d400388d4800b 0xb44b487391436)) (q (w 0xc00289a7008a 0x4c00480010b76 0x234c01988c28007 0x2512002c0030012) (w 0x612003c131106a 0x42dd827300d6 0x2e00980030a06 0xc0048a6111ed))) (q (q (w 0x6400540118026 0xcc47b40118022 0x2c00180091336 0x176405640198026) (w 0x1364439836d13b6 0x8e41a083af19ce 0x19c431482611996 0x2c00486530146)) (q (w 0x308453088ea8037 0x4400180090002 0xc5308060803f 0x22010c0110012) (w 0x12011c00314c2 0x23ac26180790946 0x1bb4001800111e2 0x8400c86530022)))) (q (q (q (w 0x8c0058009003e 0x14ac00b86e6800b 0x4604d80a30002 0x3c203801b1171) (w 0x4c00280110016 0x21406481a48023 0xb1402080b70e12 0x1cc10c8b17085a)) (q (w 0x1f643fa884700b2 0x26444b87c710c2 0x10d462d81dd0b36 0x236431782bb0096) (w 0x6c00e89831376 0x26c05180010ce2 0x101c002818d0dda 0x8bc00a84c30016))) (q (w 0x2400785030226 0x1600980110006 0x14006800712d9 0xc281800f0226) (w 0x19c00980090016 0x2 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h36 h44 h51 h63 h64 h75 h91 h100 h115 h120 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,Z827,(R u37 (R u1 Z1672 1) 37),Z2577⟩,⟨⟨(R Z191 u100 100),Z3897,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1049 21),(R u101 Z1936 101),Z2869⟩,⟨⟨Z504,Z3981,Z504,Z504⟩,Z1220,Z2169,Z3166⟩,⟨⟨Z717,Z4086,Z717,Z717⟩,Z1518,Z2374,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,Z906,Z1755,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z335,Z3918,Z335,Z335⟩,(R u21 Z1082 21),(R u101 Z1998 101),(R u121 Z2931 121)⟩,⟨⟨(R Z538 u27 27),Z4001,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u28 Z1291 28),Z2256,Z3207⟩,⟨⟨(R Z771 u75 75),(R Z4120 u120 120),(R Z771 u75 75),(R Z771 u75 75)⟩,Z1543,(R u63 Z2401 63),Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z967 91),(R (R Z1815 u100 100) u115 115),Z2700⟩,⟨⟨(R u65 Z437 65),Z3938,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1130 21),Z2064,(R u57 Z2955 57)⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4025,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2317 101),Z3319⟩,⟨⟨Z788,Z4146,Z788,Z788⟩,Z1582,(R Z2457 u44 44),Z3608⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3873,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1016,(R u101 Z1892 101),Z2776⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,Z1190,(R Z2138 u44 44),(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨(R Z669 u69 69),Z4048,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1475 85),Z2347,Z3412⟩,⟨Z809,Z1634,Z2485,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2586⟩,⟨⟨(R Z270 u5 5),Z3901,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R Z2884 u64 64)⟩,⟨⟨Z508,Z3987,Z508,Z508⟩,(R Z1231 u120 120),(R (R Z2193 u44 44) u59 59),Z3178⟩,⟨⟨Z721,Z4092,Z721,Z721⟩,Z1527,Z2382,Z3505⟩⟩,⟨⟨⟨Z61,Z3776,Z61,Z61⟩,Z923,(R Z1760 u100 100),(R u51 Z2648 51)⟩,⟨⟨Z382,Z3922,Z382,Z382⟩,(R u85 Z1103 85),(R u36 Z2017 36),(R u121 Z2939 121)⟩,⟨⟨(R u28 Z568 28),Z4007,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u28 Z1299 28),(R u124 Z2265 124),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z776 u75 75),Z4127,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1547,Z2412,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z985 u115 115),(R (R u36 Z1839 36) u44 44),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,(R u21 Z1142 21),(R u57 Z2076 57),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z618,(R Z4030 u120 120),Z618,Z618⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2332,Z3327⟩,⟨⟨Z792,Z4159,Z792,Z792⟩,(R u91 Z1591 91),(R (R Z2461 u44 44) u64 64),Z3615⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3877,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1022,(R u101 Z1898 101),Z2799⟩,⟨⟨Z489,Z3964,Z489,Z489⟩,Z1196,Z2142,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z678,Z4069,Z678,Z678⟩,(R u85 Z1488 85),Z2354,Z3433⟩,⟨Z813,Z1641,(R u57 (R u51 Z2490 51) 57),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z868 65) 85),(R u36 Z1723 36),Z2591⟩,⟨⟨Z290,Z3907,Z290,Z290⟩,(R u85 Z1069 85),(R u37 Z1972 37),(R u57 Z2917 57)⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2219 u75 75) u123 123),(R Z3182 u64 64)⟩,⟨⟨Z734,(R Z4096 u120 120),Z734,Z734⟩,Z1533,Z2387,Z3512⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,Z928,(R u36 Z1770 36),(R u51 Z2654 51)⟩,⟨⟨Z401,Z3927,Z401,Z401⟩,(R u85 Z1107 85),Z2025,(R u121 Z2943 121)⟩,⟨⟨(R u28 Z579 28),Z4013,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1313,(R u37 Z2281 37),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z780,Z4133,Z780,Z780⟩,(R u63 Z1557 63),Z2421,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,Z992,(R (R u36 Z1844 36) u44 44),Z2753⟩,⟨⟨Z469,Z3948,Z469,Z469⟩,(R u85 Z1158 85),(R u121 Z2100 121),(R u121 Z2979 121)⟩,⟨⟨Z628,Z4037,Z628,Z628⟩,(R u28 Z1411 28),Z2339,Z3333⟩,⟨Z796,(R u28 Z1607 28),Z2471,Z3619⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,Z1031,(R u37 Z1907 37),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z496,Z3970,Z496,Z496⟩,Z1201,Z2152,(R u57 Z3112 57)⟩,⟨⟨Z701,Z4074,Z701,Z701⟩,Z1504,Z2362,Z3447⟩,⟨Z817,(R Z1653 u92 92),Z2548,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,Z898,(R u36 Z1728 36),(R u51 Z2607 51)⟩,⟨⟨Z331,Z3912,Z331,Z331⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z521,Z3997,Z521,Z521⟩,(R u121 (R u91 Z1277 91) 121),Z2250,Z3199⟩,⟨⟨Z748,Z4115,Z748,Z748⟩,Z1539,(R u63 Z2392 63),Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R u51 (R u36 Z1775 36) 51),(R u36 Z2663 36)⟩,⟨⟨Z405,Z3932,Z405,Z405⟩,(R u85 Z1111 85),Z2031,(R u57 Z2951 57)⟩,⟨⟨Z604,Z4020,Z604,Z604⟩,(R Z1337 u92 92),(R u101 Z2310 101),(R u124 Z3309 124)⟩,⟨⟨Z784,Z4139,Z784,Z784⟩,(R u63 Z1569 63),(R Z2434 u127 127),Z3587⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3854,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u28 Z1003 28),(R u37 (R Z1888 u5 5) 37),Z2767⟩,⟨⟨Z475,Z3953,Z475,Z475⟩,(R u85 Z1170 85),Z2112,(R u124 Z3089 124)⟩,⟨⟨Z648,Z4042,Z648,Z648⟩,(R (R u28 Z1420 28) u60 60),Z2343,Z3341⟩,⟨Z805,(R u28 Z1612 28),Z2480,Z3652⟩⟩,⟨⟨⟨Z179,Z3885,Z179,Z179⟩,Z1038,(R u37 Z1915 37),(R u63 Z2815 63)⟩,⟨⟨Z500,Z3975,Z500,Z500⟩,Z1213,Z2165,(R u121 Z3138 121)⟩,⟨⟨Z708,Z4082,Z708,Z708⟩,Z1512,Z2370,Z3467⟩,⟨Z821,(R Z1657 u92 92),Z2565,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,Z829,(R u37 (R u1 Z1677 1) 37),Z2579⟩,⟨⟨Z258,Z3898,Z258,Z258⟩,(R u21 Z1053 21),(R u101 Z1937 101),Z2875⟩,⟨⟨Z505,Z3982,Z505,Z505⟩,Z1222,Z2170,Z3167⟩,⟨⟨Z718,Z4087,Z718,Z718⟩,Z1519,Z2377,Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,Z920,Z1756,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z344,Z3919,Z344,Z344⟩,(R u21 Z1083 21),Z2009,(R u121 Z2932 121)⟩,⟨⟨Z565,Z4002,Z565,Z565⟩,Z1293,(R u124 Z2259 124),Z3208⟩,⟨⟨(R Z772 u75 75),Z4122,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1544,(R u63 Z2402 63),Z3550⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,(R u36 Z1819 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3940,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1131 21),(R u57 Z2067 57),(R u57 Z2956 57)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4026,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2325,Z3321⟩,⟨⟨Z789,(R Z4154 u120 120),Z789,Z789⟩,(R u91 Z1584 91),(R (R Z2458 u44 44) u64 64),Z3611⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3874,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1018,(R u101 Z1894 101),Z2777⟩,⟨⟨Z480,Z3961,Z480,Z480⟩,Z1191,(R Z2139 u44 44),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨(R Z670 u69 69),Z4065,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1478 85),Z2348,Z3424⟩,⟨Z810,Z1635,Z2486,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2588⟩,⟨⟨Z284,Z3903,Z284,Z284⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R Z2885 u64 64)⟩,⟨⟨Z509,Z3988,Z509,Z509⟩,(R Z1232 u120 120),(R (R Z2194 u44 44) u59 59),(R Z3179 u64 64)⟩,⟨⟨Z723,Z4093,Z723,Z723⟩,Z1529,Z2383,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,(R Z1761 u100 100),(R u51 (R u36 Z2650 36) 51)⟩,⟨⟨Z391,Z3923,Z391,Z391⟩,(R u85 Z1104 85),Z2019,(R u121 Z2940 121)⟩,⟨⟨Z570,Z4008,Z570,Z570⟩,(R u28 Z1300 28),(R u124 Z2268 124),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z777,Z4128,Z777,Z777⟩,Z1550,Z2413,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3828,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u36 Z1841 36),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z463,Z3944,Z463,Z463⟩,(R u21 Z1144 21),(R u57 Z2080 57),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z619,Z4032,Z619,Z619⟩,(R u28 Z1405 28),Z2333,Z3328⟩,⟨⟨Z793,(R Z4163 u120 120),Z793,Z793⟩,(R u91 Z1596 91),Z2464,Z3616⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3878,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1025,(R u101 Z1901 101),(R Z2802 u120 120)⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,Z1197,(R Z2143 u44 44),Z3105⟩,⟨⟨Z683,Z4070,Z683,Z683⟩,Z1496,Z2356,Z3436⟩,⟨Z814,Z1642,(R Z2537 u115 115),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),Z2592⟩,⟨⟨(R Z298 u69 69),Z3908,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1073 85),(R u37 Z1974 37),(R u57 Z2923 57)⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,(R u121 Z1268 121),(R (R Z2220 u75 75) u123 123),Z3183⟩,⟨⟨Z736,Z4099,Z736,Z736⟩,Z1536,(R u63 Z2388 63),Z3515⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,Z929,(R u51 (R u36 Z1771 36) 51),(R u51 (R u36 Z2657 36) 51)⟩,⟨⟨Z402,Z3929,Z402,Z402⟩,(R u85 Z1108 85),(R u36 Z2028 36),(R u121 Z2944 121)⟩,⟨⟨(R u28 Z582 28),Z4014,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1331,(R u37 Z2294 37),(R u124 Z3302 124)⟩,⟨⟨Z781,Z4135,Z781,Z781⟩,Z1561,Z2426,Z3582⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z994 28),(R u37 Z1876 37),Z2764⟩,⟨⟨Z471,Z3950,Z471,Z471⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R u121 Z2980 121)⟩,⟨⟨(R Z643 u5 5),Z4039,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R u28 (R Z1416 u27 27) 28) u60 60),Z2340,Z3335⟩,⟨Z797,Z1608,Z2473,Z3620⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,Z1034,(R u37 Z1910 37),(R u51 Z2812 51)⟩,⟨⟨Z497,Z3971,Z497,Z497⟩,Z1202,Z2154,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z702,(R Z4075 u120 120),Z702,Z702⟩,Z1507,Z2366,Z3449⟩,⟨Z818,(R Z1654 u92 92),Z2551,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,Z1729,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z332,Z3913,Z332,Z332⟩,(R u21 Z1078 21),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z525,Z3998,Z525,Z525⟩,(R u121 Z1280 121),(R u124 Z2252 124),Z3200⟩,⟨⟨Z749,Z4116,Z749,Z749⟩,Z1540,(R u63 Z2394 63),Z3524⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,(R u51 Z943 51),(R u51 Z1782 51),(R u36 Z2666 36)⟩,⟨⟨Z406,Z3934,Z406,Z406⟩,(R u85 Z1112 85),Z2046,(R u57 Z2952 57)⟩,⟨⟨Z606,Z4021,Z606,Z606⟩,(R Z1338 u92 92),(R u101 Z2311 101),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z785,Z4142,Z785,Z785⟩,(R u63 Z1573 63),Z2435,Z3591⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R u28 Z1006 28),(R u101 Z1889 101),Z2768⟩,⟨⟨Z476,Z3955,Z476,Z476⟩,Z1180,Z2117,(R u124 Z3090 124)⟩,⟨⟨Z650,Z4044,Z650,Z650⟩,(R u21 Z1449 21),Z2344,Z3351⟩,⟨Z806,(R u28 Z1617 28),Z2482,Z3653⟩⟩,⟨⟨⟨Z181,Z3886,Z181,Z181⟩,(R Z1039 u92 92),(R u101 Z1933 101),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z501,Z3976,Z501,Z501⟩,Z1214,Z2166,(R u121 Z3150 121)⟩,⟨⟨Z710,Z4083,Z710,Z710⟩,Z1513,Z2371,Z3475⟩,⟨Z822,(R Z1658 u92 92),Z2566,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z830,(R u37 (R u1 Z1678 1) 37),Z2580⟩,⟨⟨Z261,Z3899,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R Z2880 u64 64)⟩,⟨⟨Z506,Z3983,Z506,Z506⟩,Z1225,Z2183,Z3168⟩,⟨⟨Z719,Z4088,Z719,Z719⟩,Z1520,Z2379,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,Z1758,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z352 u69 69),Z3920,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1085 21),Z2011,(R u121 Z2933 121)⟩,⟨⟨Z566,Z4005,Z566,Z566⟩,Z1294,(R u124 Z2261 124),Z3209⟩,⟨⟨(R Z773 u75 75),Z4124,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1545,Z2404,Z3551⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z970 91),(R u36 Z1822 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z441 65),Z3941,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1133 21),(R u57 Z2070 57),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4028,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2329,Z3322⟩,⟨⟨Z790,(R Z4155 u120 120),Z790,Z790⟩,(R u91 Z1585 91),(R Z2459 u64 64),Z3613⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3875,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1019,(R u101 Z1895 101),Z2778⟩,⟨⟨Z486,Z3962,Z486,Z486⟩,Z1192,(R Z2140 u44 44),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩,⟨⟨Z671,Z4066,Z671,Z671⟩,(R u85 Z1481 85),Z2349,Z3430⟩,⟨Z811,Z1636,Z2487,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2589⟩,⟨⟨Z287,Z3904,Z287,Z287⟩,(R u85 Z1066 85),(R u37 Z1970 37),(R u57 Z2915 57)⟩,⟨⟨Z510,Z3989,Z510,Z510⟩,Z1235,(R (R Z2195 u44 44) u59 59),(R Z3180 u64 64)⟩,⟨⟨Z724,Z4094,Z724,Z724⟩,Z1530,(R u63 Z2385 63),Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,(R Z1762 u100 100),(R u51 Z2651 51)⟩,⟨⟨Z392,Z3925,Z392,Z392⟩,(R u85 Z1105 85),(R u36 Z2022 36),(R u121 Z2941 121)⟩,⟨⟨(R u28 Z573 28),(R Z4009 u120 120),(R u28 Z573 28),(R u28 Z573 28)⟩,(R u28 Z1302 28),(R Z2271 u100 100),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z778,(R Z4129 u120 120),Z778,Z778⟩,Z1551,Z2415,Z3568⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,Z990,(R (R u36 Z1842 36) u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z465,Z3946,Z465,Z465⟩,(R u85 Z1156 85),(R u121 Z2093 121),(R u121 Z2977 121)⟩,⟨⟨Z621,Z4035,Z621,Z621⟩,(R u28 Z1406 28),Z2335,Z3330⟩,⟨Z794,(R Z1603 u127 127),Z2467,Z3617⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3879,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1027,(R u101 (R Z1904 u69 69) 101),(R Z2803 u120 120)⟩,⟨⟨Z492,Z3967,Z492,Z492⟩,Z1199,Z2147,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z694,Z4071,Z694,Z694⟩,Z1500,Z2359,Z3439⟩,⟨Z815,Z1646,Z2541,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z875 65) 85),(R u36 Z1726 36),Z2593⟩,⟨⟨Z308,Z3909,Z308,Z308⟩,(R u85 (R Z1075 u69 69) 85),Z1983,(R u57 Z2924 57)⟩,⟨⟨Z517,Z3995,Z517,Z517⟩,(R u121 Z1271 121),(R (R Z2221 u75 75) u123 123),(R Z3184 u64 64)⟩,⟨⟨Z743,Z4100,Z743,Z743⟩,Z1537,Z2389,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u51 (R u36 Z1773 36) 51),(R u36 Z2659 36)⟩,⟨⟨Z403,Z3930,Z403,Z403⟩,(R u85 Z1109 85),(R u36 Z2029 36),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z587 u44 44),Z4017,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1335 u92 92),Z2299,(R u124 Z3303 124)⟩,⟨⟨Z782,Z4136,Z782,Z782⟩,(R u63 Z1562 63),(R Z2429 u127 127),Z3583⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3833,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u28 Z997 28),(R u37 Z1880 37),Z2765⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R u121 Z2981 121)⟩,⟨⟨Z645,Z4040,Z645,Z645⟩,(R (R u28 (R Z1418 u27 27) 28) u60 60),Z2341,Z3337⟩,⟨Z799,Z1609,Z2474,Z3632⟩⟩,⟨⟨⟨Z175,Z3883,Z175,Z175⟩,(R Z1036 u92 92),(R u37 Z1911 37),(R u51 Z2813 51)⟩,⟨⟨Z498,Z3972,Z498,Z498⟩,Z1203,Z2156,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z705,Z4077,Z705,Z705⟩,Z1510,Z2367,Z3458⟩,⟨Z819,(R Z1655 u92 92),Z2562,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,Z1732,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z333,(R Z3914 u120 120),Z333,Z333⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨Z530,Z3999,Z530,Z530⟩,Z1288,Z2253,Z3205⟩,⟨⟨Z760,Z4118,Z760,Z760⟩,Z1541,(R u63 Z2398 63),Z3525⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,(R u51 Z946 51),Z1809,(R u124 Z2688 124)⟩,⟨⟨(R u1 Z408 1),Z3935,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1128,Z2052,(R u57 Z2953 57)⟩,⟨⟨Z609,Z4023,Z609,Z609⟩,(R Z1340 u92 92),(R u101 Z2313 101),Z3317⟩,⟨⟨Z786,Z4143,Z786,Z786⟩,(R Z1574 u27 27),Z2439,Z3596⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3866,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u28 Z1007 28),(R u101 Z1890 101),Z2770⟩,⟨⟨Z477,Z3956,Z477,Z477⟩,Z1182,Z2124,(R u124 Z3092 124)⟩,⟨⟨Z651,Z4045,Z651,Z651⟩,(R u21 Z1461 21),Z2345,Z3357⟩,⟨Z807,(R u28 Z1623 28),Z2483,Z3654⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,(R Z1040 u92 92),(R u101 Z1934 101),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z502,(R Z3977 u120 120),Z502,Z502⟩,Z1216,Z2167,(R Z3155 u127 127)⟩,⟨⟨Z713,Z4084,Z713,Z713⟩,Z1515,Z2372,Z3488⟩,⟨Z823,Z1659,Z2567,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2583⟩,⟨⟨Z262,Z3900,Z262,Z262⟩,(R u85 Z1060 85),Z1958,(R Z2881 u64 64)⟩,⟨⟨Z507,Z3984,Z507,Z507⟩,(R Z1230 u120 120),(R (R Z2191 u44 44) u59 59),Z3176⟩,⟨⟨Z720,Z4091,Z720,Z720⟩,Z1521,Z2380,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R Z1759 u100 100),Z2647⟩,⟨⟨Z359,Z3921,Z359,Z359⟩,(R u21 Z1086 21),(R u36 Z2016 36),(R u121 Z2934 121)⟩,⟨⟨Z567,Z4006,Z567,Z567⟩,Z1296,Z2262,Z3210⟩,⟨⟨(R Z775 u75 75),Z4125,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1546,Z2409,Z3563⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z979 91),(R u36 Z1830 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z455 u75 75),Z3942,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u21 Z1140 21),(R u57 Z2074 57),(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R Z617 u92 92),Z4029,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2330,Z3325⟩,⟨⟨Z791,Z4158,Z791,Z791⟩,Z1587,(R (R Z2460 u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,Z1021,(R u101 Z1896 101),Z2797⟩,⟨⟨Z488,Z3963,Z488,Z488⟩,Z1195,(R Z2141 u44 44),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨Z677,Z4068,Z677,Z677⟩,(R u85 Z1487 85),Z2353,Z3432⟩,⟨Z812,Z1640,Z2488,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z862 65) 85),Z1712,Z2590⟩,⟨⟨Z288,Z3905,Z288,Z288⟩,(R u85 Z1068 85),(R u37 Z1971 37),(R u57 Z2916 57)⟩,⟨⟨Z511,Z3990,Z511,Z511⟩,(R u57 Z1242 57),(R Z2217 u123 123),(R Z3181 u64 64)⟩,⟨⟨Z730,(R Z4095 u120 120),Z730,Z730⟩,Z1532,Z2386,Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,Z927,Z1765,(R u51 (R u36 Z2653 36) 51)⟩,⟨⟨Z400,Z3926,Z400,Z400⟩,(R u85 Z1106 85),(R u36 Z2023 36),(R u121 Z2942 121)⟩,⟨⟨(R u28 Z577 28),(R Z4010 u120 120),(R u28 Z577 28),(R u28 Z577 28)⟩,Z1305,(R u37 Z2278 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z779,Z4131,Z779,Z779⟩,Z1553,Z2417,Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z991 28),(R (R u36 Z1843 36) u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z466,Z3947,Z466,Z466⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R u121 Z2978 121)⟩,⟨⟨Z622,Z4036,Z622,Z622⟩,(R u28 Z1408 28),Z2336,Z3331⟩,⟨Z795,Z1606,Z2469,Z3618⟩⟩,⟨⟨⟨Z162,Z3880,Z162,Z162⟩,Z1028,Z1905,Z2806⟩,⟨⟨Z495,Z3968,Z495,Z495⟩,Z1200,Z2150,(R u57 Z3111 57)⟩,⟨⟨Z697,Z4073,Z697,Z697⟩,Z1501,Z2361,Z3441⟩,⟨Z816,Z1648,Z2547,Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,Z883,(R u36 Z1727 36),(R u51 Z2601 51)⟩,⟨⟨Z309,Z3910,Z309,Z309⟩,Z1076,(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z519,Z3996,Z519,Z519⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2222 u75 75) u123 123),Z3187⟩,⟨⟨Z747,Z4114,Z747,Z747⟩,Z1538,(R u63 Z2390 63),Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,Z934,(R u36 Z1774 36),Z2660⟩,⟨⟨Z404,Z3931,Z404,Z404⟩,(R u85 Z1110 85),(R u36 Z2030 36),Z2946⟩,⟨⟨Z602,Z4019,Z602,Z602⟩,(R Z1336 u92 92),(R u101 Z2304 101),Z3306⟩,⟨⟨Z783,(R Z4137 u120 120),Z783,Z783⟩,(R u63 Z1563 63),(R Z2432 u127 127),Z3586⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1000 28),(R u37 Z1885 37),Z2766⟩,⟨⟨Z474,Z3952,Z474,Z474⟩,(R u85 Z1169 85),(R u121 Z2109 121),(R u121 Z2982 121)⟩,⟨⟨Z647,Z4041,Z647,Z647⟩,(R (R u28 (R Z1419 u27 27) 28) u60 60),Z2342,Z3339⟩,⟨Z804,(R u28 Z1611 28),Z2477,Z3635⟩⟩,⟨⟨⟨Z178,Z3884,Z178,Z178⟩,(R Z1037 u92 92),(R u37 Z1913 37),(R u63 Z2814 63)⟩,⟨⟨Z499,Z3973,Z499,Z499⟩,Z1205,Z2164,(R u121 Z3137 121)⟩,⟨⟨Z706,Z4081,Z706,Z706⟩,Z1511,Z2368,Z3460⟩,⟨Z820,Z1656,Z2563,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,Z904,Z1737,(R u51 Z2617 51)⟩,⟨⟨Z334,Z3916,Z334,Z334⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z533 u27 27),Z4000,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u28 Z1290 28),(R u124 Z2255 124),Z3206⟩,⟨⟨Z765,Z4119,Z765,Z765⟩,Z1542,(R u63 Z2399 63),Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z957 u27 27),(R (R Z1814 u100 100) u115 115),(R (R (R Z2696 u100 100) u115 115) u120 120)⟩,⟨⟨(R u1 Z411 1),(R Z3936 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1129,(R (R Z2058 u100 100) u120 120),(R u57 Z2954 57)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4024,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u91 Z1378 91),(R u101 Z2316 101),Z3318⟩,⟨⟨Z787,(R Z4144 u120 120),Z787,Z787⟩,(R u91 Z1580 91),(R (R Z2456 u44 44) u64 64),Z3598⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3868,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1012,(R u101 Z1891 101),Z2771⟩,⟨⟨Z478,(R Z3957 u120 120),Z478,Z478⟩,Z1189,Z2135,(R u124 Z3095 124)⟩,⟨⟨(R Z668 u69 69),(R Z4046 u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1470,Z2346,Z3372⟩,⟨Z808,(R Z1630 u64 64),Z2484,Z3656⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3896,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1041 u92 92),(R u101 Z1935 101),Z2862⟩,⟨⟨Z503,Z3979,Z503,Z503⟩,Z1219,Z2168,Z3158⟩,⟨⟨Z714,Z4085,Z714,Z714⟩,Z1516,Z2373,Z3491⟩,⟨Z825,(R u37 (R u1 Z1666 1) 37),Z2571,Z3715⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
