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
private def s2654837 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15772155968) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 6107619411) (lf 210014909087838)) (node (lf 6493974569610265067656) (lf 106114751766673) (lf 51132995575837) (lf 3227961)) (node (lf 1677893641) (lf 106115557138605) (lf 8707908163813707907236) (lf 3359091)) (node (lf 88521357631633) (lf 1026932878448541828) (lf 679987) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 121510330785941) (lf 3187075)) (node (lf 46731190509587) (lf 29140480991253) (lf 53332690034775) (lf 3162443)) (node (lf 837756402579759250) (lf 4228341791) (lf 1908965) (lf 3441023)) (node (lf 8264866511433774596240) (lf 1477237857751449608) (lf 8389566517) (lf 11275624488))) (node (node (node (lf 1677795335) (lf 138553766936676) (lf 1677795335) (lf 1677795335)) (lf 11611185293) (lf 122060220809414) (lf 3408153)) (node (lf 117108525670547) (lf 1556646) (lf 1008928926708973774) (lf 3424599)) (node (lf 8117414155484147122316) (lf 106115691323553) (lf 13429788191944845393964) (lf 15771762704)) (node (lf 55528894341157) (lf 7315497029) (lf 140753864818904) (lf 1335403))) (node (node (lf 1155085) (lf 16040452263) (lf 16846151899) (lf 3457321)) (node (lf 7822230220957885309060) (lf 68723570860061) (lf 9445746396616225063072) (lf 3391845)) (node (lf 35736342749213) (lf 1614019) (lf 17248886993) (lf 15771828248)) (node (lf 2751782919) (lf 16040845519) (lf 68727732019261) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 128104447402121) (lf 14295916691) (lf 1720442135247568958)) (node (lf 7674638256168252850312) (lf 12953460905) (lf 123709890977949) (lf 3375425)) (node (lf 87971199090824) (lf 139101174472877) (lf 7449894983) (lf 3449251)) (node (lf 106113677910169) (lf 647239) (lf 2007251) (lf 98966650126366))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 9003002018649834406036) (lf 3293443)) (node (lf 29138736029701) (lf 33538661720085) (lf 6510338135) (lf 3293515)) (node (lf 33537051025429) (lf 12953575599) (lf 893035) (lf 85771570872336)) (node (lf 303139) (lf 1679555) (lf 2072821) (lf 12886237248))) (node (node (lf 1677860873) (lf 15906218125) (lf 123709622509721) (lf 3293467)) (node (lf 117108525703317) (lf 3557105689) (lf 1004422578034032798) (lf 3391835)) (node (lf 52228882915351) (lf 141300197728417) (lf 16980484269) (lf 10200834072)) (node (lf 95119098552453) (lf 14832738501) (lf 17181769944) (lf 98967321215016))) (node (node (lf 112710479126669) (lf 8781505959783715618958) (lf 53332555817045) (lf 3260715)) (node (lf 47830836387863) (lf 68723839311917) (lf 107598678076773038304280644) (lf 3359079)) (node (lf 53328528793617) (lf 1613893) (lf 1071986469257216176) (lf 10940022812)) (node (lf 11745419399) (lf 6510223437) (lf 14020088513050138345532) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 1744981) (lf 17249050849)) (node (lf 1812111379) (lf 1466419) (lf 139103322218701) (lf 3522881)) (node (lf 118757994471560) (lf 139100905971869) (lf 13208364209916231598118) (lf 3391869)) (node (lf 88521223381137) (lf 113263053914246) (lf 2056371) (lf 116558836432926))) (node (node (node (lf 4764917767) (lf 15772336214) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 1761367) (lf 3449251)) (node (lf 46731190509573) (lf 1098981675319574692) (lf 6510338079) (lf 3375445)) (node (lf 85837127663781805736230924) (lf 12819226783) (lf 1941739) (lf 98965710602256)) (node (lf 1351843) (lf 1794255) (lf 16980549861) (lf 14228414548))) (node (node (lf 92918464454791) (lf 7449485359) (lf 14564368537) (lf 3359007)) (node (lf 99516339626117) (lf 4228358203) (lf 1585320401457348640) (lf 3375457)) (node (lf 122608365609119) (lf 9445602264933595480224) (lf 909391) (lf 105563317338136)) (node (lf 125905424130181) (lf 7449747535) (lf 8389615675) (lf 116559507521576))) (node (node (lf 43432789811215) (lf 106114751783081) (lf 51133398294557) (lf 3326257)) (node (lf 10256524826167014998022) (lf 68723570745373) (lf 107598678076773038304034852) (lf 3506535)) (node (lf 35736342732817) (lf 5704818693) (lf 1007733) (lf 10469531676)) (node (lf 22542605918217) (lf 14027448465) (lf 141304224522429) (lf 138550545711156)))) (node (node (node (node (lf 10000343173) (lf 1925315) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 12544308438262509879316) (lf 2105537)) (node (lf 1220629) (lf 12148170899) (lf 8265136760400524181660) (lf 3424585)) (node (lf 10404224882845128286226) (lf 1564735) (lf 860261) (lf 3539325)) (node (lf 123708011454621) (lf 7047094341) (lf 1126034062429536434) (lf 10604077086))) (node (node (node (lf 11208351879) (lf 15772418144) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 1540282755446259734) (lf 3326221)) (node (lf 86321931657363) (lf 12819259559) (lf 123710025162959) (lf 3490133)) (node (lf 121508719763613) (lf 35738356260897) (lf 1941613) (lf 117657408552976)) (node (lf 1351717) (lf 1053962173398220994) (lf 16443547829) (lf 15033720928))) (node (node (lf 92919001325701) (lf 11879702695) (lf 104576584825608357357961242) (lf 3326245)) (node (lf 7822122132367603810436) (lf 1548349) (lf 141302345490653) (lf 3490145)) (node (lf 999903581619609742) (lf 565315) (lf 16040960233) (lf 117657945423896)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 16980598971) (lf 11275165736))) (node (node (lf 113811198713999) (lf 11879702673) (lf 68725987057741) (lf 3473717)) (node (lf 13745439023113) (lf 139101174472891) (lf 128108474179749) (lf 3309933)) (node (lf 53328528744465) (lf 125908377247941) (lf 1007699) (lf 123155772080156)) (node (lf 2751766537) (lf 1728595) (lf 9445872513900345000124) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 128104447402149) (lf 5839151123) (lf 210014909087806)) (node (lf 7674566190327676371080) (lf 12953460909) (lf 68725718556701) (lf 3178813)) (node (lf 10330320810210796666888) (lf 106115557138589) (lf 9003056068993060733092) (lf 3391859)) (node (lf 106113677910173) (lf 1026937276495052932) (lf 13651140117477859147826) (lf 10603487262))) (node (node (node (lf 11074183301) (lf 125358553464916) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 121510599237781) (lf 3195139)) (node (lf 46732801122323) (lf 4094074917) (lf 6510338139) (lf 3195211)) (node (lf 981886983818403986) (lf 11732417495893935505438) (lf 15638241449) (lf 3506559)) (node (lf 8265006124671624773784) (lf 1477237857751433224) (lf 7852564565) (lf 12080021539))) (node (node (node (lf 2751537159) (lf 16912449643) (lf 2751537159) (lf 2751537159)) (lf 15906218149) (lf 14564384981) (lf 3522841)) (node (lf 117110136283283) (lf 12752142502) (lf 1008928926708973726) (lf 3473751)) (node (lf 8117414157133615890572) (lf 141300197744817) (lf 16980484325) (lf 138548129792016)) (node (lf 55528894275589) (lf 7315628109) (lf 17181868264) (lf 1925283))) (node (node (lf 9887797121270329483268) (lf 12819226767) (lf 14967070875) (lf 3522857)) (node (lf 17044108140563) (lf 35738221977645) (lf 827491) (lf 3424613)) (node (lf 53328528793629) (lf 1630403) (lf 17248886961) (lf 138548666662936)) (node (lf 10846892702916925472774) (lf 16040714383) (lf 14020088513050675347548) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 14698602707) (lf 2105597)) (node (lf 7674638256168252833928) (lf 11879653521) (lf 139103053766869) (lf 3408193)) (node (lf 972865490711117960) (lf 139101174472861) (lf 7449894951) (lf 3187075)) (node (lf 123705863954585) (lf 712775) (lf 2007219) (lf 105563719991326))) (node (node (node (lf 1543626759) (lf 123159664394326) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 9002984002601856041108) (lf 3326211)) (node (lf 46730922074117) (lf 93091568025196665124454420) (lf 53332690001951) (lf 3342667)) (node (lf 51129237069845) (lf 12953575583) (lf 909419) (lf 86871082516496)) (node (lf 319523) (lf 1794253) (lf 2007269) (lf 1597475))) (node (node (lf 2751602697) (lf 8707709976289488437388) (lf 14564384921) (lf 3326235)) (node (lf 99516071190661) (lf 4362412057) (lf 1843297) (lf 3178845)) (node (lf 86441664369572614550798358) (lf 869299194305052832) (lf 139104127590573) (lf 10939990040)) (node (lf 125905692598437) (lf 15906480325) (lf 2056315) (lf 105564391079976))) (node (node (lf 95118293049477) (lf 1450033) (lf 68725987057755) (lf 3309867)) (node (lf 47830433718279) (lf 68723839311901) (lf 107598678076773038304280612) (lf 3408231)) (node (lf 53330676293663) (lf 5704884293) (lf 1153052362329948336) (lf 92369446043676)) (node (lf 783718705347707014) (lf 6510223377) (lf 114852565098911132447113276) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 51132995510293) (lf 17249050817)) (node (lf 12013707411) (lf 3959840787) (lf 139103053717709) (lf 3547567)) (node (lf 972865490711117960) (lf 139100905906333) (lf 1612345847780524070) (lf 3416479)) (node (lf 106113677893785) (lf 5436399685) (lf 1859795) (lf 117658348077086))) (node (node (node (lf 9597689991) (lf 138552827412566) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 1540282755446358086) (lf 3514795)) (node (lf 46732801187861) (lf 1098981675319574676) (lf 6376087639) (lf 3391829)) (node (lf 121506840682651) (lf 864796144299262110) (lf 1958123) (lf 105562780467216)) (node (lf 1368227) (lf 1925327) (lf 16980549845) (lf 14362001443))) (node (node (lf 92919001325703) (lf 4228243495) (lf 15101272217) (lf 3408159)) (node (lf 117108525670533) (lf 12819341499) (lf 12986944728738600452128) (lf 3408225)) (node (lf 855771900802187406) (lf 1153027620231053472) (lf 909359) (lf 10201096216)) (node (lf 125906229502117) (lf 5436465167) (lf 1007707) (lf 117659019165736))) (node (node (lf 87420906365063) (lf 11879702697) (lf 53332555767885) (lf 3375413)) (node (lf 10256777027746147745798) (lf 95507501207548606221221916) (lf 128108474425509) (lf 3539303)) (node (lf 53328528777233) (lf 6778560517) (lf 958563) (lf 13087506460)) (node (lf 3288670247) (lf 14027432081) (lf 139104127525053) (lf 12885450816)))) (node (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 1417379) (lf 12544308434414017740820) (lf 17248821441)) (node (lf 15944596496403) (lf 1532083) (lf 9298167940976811278492) (lf 3457353)) (node (lf 10404369013426366930962) (lf 4362592315) (lf 7047258153) (lf 3359103)) (node (lf 106113677861009) (lf 5436383241) (lf 2007157) (lf 15771877406))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 122060287959250) (lf 3178773)) (node (lf 99516071190675) (lf 12752142502) (lf 123710025162911) (lf 3539285)) (node (lf 6936696433977169445004) (lf 11806208975238779502624) (lf 68726792429645) (lf 123154966773776)) (node (lf 55528357437477) (lf 6241787981) (lf 16443416757) (lf 15301640227))) (node (node (lf 92919001391241) (lf 12819243183) (lf 14967087323) (lf 3211559)) (node (lf 7822230220957885309074) (lf 35738222026805) (lf 141302345490593) (lf 3514795)) (node (lf 999903581552459918) (lf 581699) (lf 16040927409) (lf 123155503644696)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 1135045110511911098) (lf 15771959336))) (node (node (lf 927837191354310790) (lf 106114751766697) (lf 53332555702301) (lf 3506485)) (node (lf 1677910037) (lf 103916399665309) (lf 130307497435301) (lf 3342701)) (node (lf 53330676293657) (lf 117111747289221) (lf 1007667) (lf 125354795368476)) (node (lf 3288670217) (lf 5839167571) (lf 9445872513899808129212) (lf 123158187999296))))) (node (node (node (node (node (lf 1204357) (lf 14227767363) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 14430150867) (lf 210014908956734)) (node (lf 7674638247921714299016) (lf 11879686289) (lf 105181121517887267174711324) (lf 3309887)) (node (lf 119307817394325) (lf 139101174472885) (lf 9003074083391570215076) (lf 3506547)) (node (lf 123705863954589) (lf 1630279) (lf 2056437) (lf 10940039198))) (node (node (node (lf 13221666949) (lf 14227955796) (lf 13221666949) (lf 13221666949)) (lf 1532067) (lf 9003002018649834406084) (lf 3227907)) (node (lf 29139004497941) (lf 4094074901) (lf 53332690034719) (lf 3244363)) (node (lf 981886983952621714) (lf 12953575611) (lf 15638241449) (lf 3539327)) (node (lf 8265006124671624773776) (lf 12175328519692063703106) (lf 7852564533) (lf 12080930868))) (node (node (node (lf 1677795333) (lf 16913358972) (lf 1677795333) (lf 1677795333)) (lf 12684992653) (lf 119311441764505) (lf 3244315)) (node (lf 86321931657349) (lf 4362510377) (lf 1008928926708908190) (lf 3490135)) (node (lf 1302559) (lf 141300197744801) (lf 15906676909) (lf 85772107743256)) (node (lf 88253503491431971867082756) (lf 100344827939109294114897932) (lf 17181868248) (lf 16912449571))) (node (node (lf 86321394720901) (lf 16040583343) (lf 9224371956933029675162) (lf 3162411)) (node (lf 47830433718291) (lf 35738221977629) (lf 1053967672365564066) (lf 3457381)) (node (lf 35736342749209) (lf 1728707) (lf 1153052362330144976) (lf 86871887822876)) (node (lf 11745435815) (lf 1712209) (lf 14020088513050675347516) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (lf 128104984289417) (lf 14430134419) (lf 17249050849)) (node (lf 1204243) (lf 12953460881) (lf 139103053766813) (lf 3440961)) (node (lf 118757994471572) (lf 103915996946589) (lf 1612349146718289990) (lf 3219847)) (node (lf 106113677910161) (lf 581639) (lf 2056419) (lf 10603749406))) (node (node (node (lf 4764852231) (lf 125358687682646) (lf 4764852231) (lf 4764852231)) (lf 3288703013) (lf 9003002017000365523092) (lf 3350935)) (node (lf 46732801155093) (lf 103915996881045) (lf 6510338127) (lf 3391821)) (node (lf 85837127537679366701088780) (lf 106115691307167) (lf 876643) (lf 10939924496)) (node (lf 417827) (lf 1925325) (lf 2007253) (lf 1335363))) (node (node (lf 2751668233) (lf 1433647) (lf 15101272277) (lf 3440925)) (node (lf 117108257235077) (lf 171528109326376) (lf 1585320401457348688) (lf 3277149)) (node (lf 86441664369572614550798350) (lf 1153027620231151792) (lf 139104127393965) (lf 92369177608216)) (node (lf 99517145063557) (lf 13758931085) (lf 1024123) (lf 11274838056))) (node (node (lf 918828892453707908) (lf 35737416572945) (lf 53332555816989) (lf 3326251)) (node (lf 47830836371475) (lf 68723570810925) (lf 107598678058756990325784612) (lf 3424615)) (node (lf 35736342732825) (lf 6778626117) (lf 1153052362061512880) (lf 98966515908636)) (node (lf 1384489) (lf 12396644407632502292496) (lf 14020088509751603462204) (lf 12080472116)))) (node (node (node (node (lf 2483101701) (lf 1925187) (lf 2483101701) (lf 2483101701)) (lf 1044931881915941000) (lf 12544308438262509879364) (lf 141304224555201)) (node (lf 14161191059) (lf 1482931) (lf 139103053717661) (lf 3375433)) (node (lf 1269787) (lf 9298023808194401632412) (lf 1612349146315407398) (lf 3441021)) (node (lf 123705863938201) (lf 7047012421) (lf 1859763) (lf 123155906297886))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 1540282755446358038) (lf 3547567)) (node (lf 46732801122309) (lf 1098977826827436180) (lf 6376054863) (lf 3424597)) (node (lf 88521223348365) (lf 1581121) (lf 1925347) (lf 13087408144)) (node (lf 1466531) (lf 1794243) (lf 16980549813) (lf 14362632278))) (node (node (lf 84122371432581) (lf 7449468967) (lf 1008925627905638552) (lf 3522847)) (node (lf 117110136348821) (lf 16845873339) (lf 1585320401457250336) (lf 3440993)) (node (lf 999887088878043278) (lf 1153027620096835744) (lf 16040714415) (lf 13087473688)) (node (lf 125905692565637) (lf 6375989319) (lf 1007675) (lf 123156577386536))) (node (node (lf 96217938927759) (lf 106114751783057) (lf 68725987057749) (lf 3391797)) (node (lf 1253401) (lf 106115557187765) (lf 125909316706469) (lf 3178861)) (node (lf 53330676293661) (lf 55531042086981) (lf 958547) (lf 116558702215196)) (node (lf 2751782921) (lf 15101206673) (lf 9445872513900345131228) (lf 13087801408)))) (node (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 102762974726246480931749908) (lf 17248821441)) (node (lf 46730922074131) (lf 1466515) (lf 9298154428528259072156) (lf 3490121)) (node (lf 87421711769747) (lf 4362592303) (lf 860201) (lf 3383707)) (node (lf 123708011454617) (lf 1477237857751449668) (lf 8389566565) (lf 138549069316126))) (node (node (node (lf 13356032135) (lf 15301697636) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 118761685926086) (lf 3211543)) (node (lf 117108257235091) (lf 1556658) (lf 122610245099679) (lf 3359063)) (node (lf 8117288054694580748428) (lf 106115691421873) (lf 68726792429613) (lf 125353990062096)) (node (lf 55528894308389) (lf 7315529805) (lf 17248985305) (lf 15302156388))) (node (node (lf 684626317392527492) (lf 12819226791) (lf 16846135515) (lf 3227943)) (node (lf 7822230218758660702340) (lf 68723839311931) (lf 123709890961569) (lf 3539297)) (node (lf 1318945) (lf 680003) (lf 15906709713) (lf 125354526933016)) (node (lf 1368103) (lf 14966972615) (lf 2072701) (lf 138549740404776))) (node (node (lf 1187857) (lf 97318390276241) (lf 68725987057693) (lf 3522869)) (node (lf 2214797335) (lf 139100906021045) (lf 9003074085041039229124) (lf 3285391)) (node (lf 53330676293649) (lf 125908377182341) (lf 811091) (lf 10469859356)) (node (lf 89464347790445215167578120) (lf 6107603027) (lf 9335178535360133824700) (lf 125357211287616))))) (node (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 14698586323) (lf 210014103650366)) (node (lf 7674638256168252850316) (lf 106114751733905) (lf 123709890978005) (lf 3350935)) (node (lf 119307280490633) (lf 106115557073053) (lf 9003074085041038983332) (lf 3252619)) (node (lf 88521357598865) (lf 5839118407) (lf 2007267) (lf 92369580261406))) (node (node (node (lf 13221798021) (lf 15772319828) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 8117540287063797563540) (lf 3252619)) (node (lf 46731190542357) (lf 3557072917) (lf 53332690001999) (lf 3260747)) (node (lf 1286173) (lf 106115691405471) (lf 1908905) (lf 83572547584016)) (node (lf 1335331) (lf 1695949) (lf 7852433461) (lf 12885426211))) (node (node (lf 22541666230281) (lf 15906349229) (lf 15101272279) (lf 3277083)) (node (lf 99516339658901) (lf 4362510361) (lf 1008928926440472734) (lf 3539287)) (node (lf 34636831121431) (lf 106115557105825) (lf 16980484301) (lf 86871619387416)) (node (lf 99517413531813) (lf 14027432133) (lf 16376463576) (lf 16912769148))) (node (node (lf 95118293082253) (lf 16040452239) (lf 1810525) (lf 3244331)) (node (lf 17044108140551) (lf 68723839311925) (lf 1876069) (lf 3506533)) (node (lf 53328528793625) (lf 1859779) (lf 1153052362330144944) (lf 10469269532)) (node (lf 11342766215) (lf 6510223439) (lf 14020088513050675216444) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 1044931881915957412) (lf 8043744303020015894674) (lf 17249050817)) (node (lf 1543675923) (lf 7084346957107568115856) (lf 123709890928845) (lf 3506497)) (node (lf 118757524668552) (lf 139100905971885) (lf 1612349146718289958) (lf 3375485)) (node (lf 123708011454623) (lf 118211393151111) (lf 2056403) (lf 13087522846))) (node (node (node (lf 2617434119) (lf 14362173526) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 9003002018649834291348) (lf 3416479)) (node (lf 29139004465157) (lf 846776247694688404) (lf 53332689936415) (lf 3244369)) (node (lf 85837127663781805736280084) (lf 12819325087) (lf 1007723) (lf 92368640737296)) (node (lf 811043) (lf 1695939) (lf 2007221) (lf 14227767331))) (node (node (lf 84122371432583) (lf 3288719399) (lf 123709622493337) (lf 3522845)) (node (lf 117110136316053) (lf 171527303921688) (lf 12986944728738600452128) (lf 3318163)) (node (lf 86441664369572614550765582) (lf 1153027620231151776) (lf 1957999) (lf 98966247473176)) (node (lf 125906229469349) (lf 5436465223) (lf 8389615707) (lf 13087604776))) (node (node (lf 25840603766799) (lf 11215841098488869093392) (lf 68725718605909) (lf 3309873)) (node (lf 47830836371463) (lf 68723570810909) (lf 107598678076771388835266596) (lf 3457383)) (node (lf 53328528777241) (lf 6778691653) (lf 1153051262549885104) (lf 105563585773596)) (node (lf 2751782949) (lf 15101206735) (lf 141304224768221) (lf 15772057652)))) (node (node (node (node (lf 9463472261) (lf 1597547) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 12544200348022960848916) (lf 2105569)) (node (lf 945853788618653843) (lf 12550840499) (lf 139103053652125) (lf 3408201)) (node (lf 50029725442067) (lf 9298010295745849426076) (lf 1908841) (lf 3506557)) (node (lf 106113677893777) (lf 7047094343) (lf 1728691) (lf 125354929586206))) (node (node (node (lf 13355786375) (lf 15033262176) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 1540278906820018198) (lf 3383707)) (node (lf 83417800140907063963435012) (lf 1098981675319459988) (lf 6376054815) (lf 3473749)) (node (lf 121506840682645) (lf 4362592317) (lf 2056427) (lf 116557896908816)) (node (lf 1859747) (lf 1925339) (lf 16443547861) (lf 15033172003))) (node (node (lf 92918464454789) (lf 7449600047) (lf 1794139) (lf 3227941)) (node (lf 117110136283269) (lf 16845889723) (lf 1585320401323032608) (lf 3473761)) (node (lf 999903581619609754) (lf 1597507) (lf 131407344681134) (lf 116558433779736)) (node (lf 125906229436549) (lf 14027448519) (lf 16980599003) (lf 125355600674856))) (node (node (lf 113810124972175) (lf 12953460911) (lf 53332555767837) (lf 3424565)) (node (lf 18143619768341) (lf 106115557187741) (lf 130307766132933) (lf 3244397)) (node (lf 35736342700049) (lf 55531042021381) (lf 1007715) (lf 117658213859356)) (node (lf 3288670245) (lf 1008921229322190992) (lf 9445872513900345131196) (lf 116561118134336)))) (node (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 12544308438262509764628) (lf 3162371)) (node (lf 29139004465171) (lf 1482805) (lf 1826911) (lf 3539273)) (node (lf 102815008792731) (lf 4362592287) (lf 7047258153) (lf 3408255)) (node (lf 123708011454609) (lf 1477237857080344584) (lf 8389566549) (lf 11274616867))) (node (node (node (lf 1122313) (lf 15772450916) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 122060287959238) (lf 3375385)) (node (lf 99516339626131) (lf 1458342) (lf 122609976598687) (lf 3408215)) (node (lf 8117414157133615939732) (lf 106115691421857) (lf 13429720636300764741676) (lf 9664552976)) (node (lf 55528088969221) (lf 6241755205) (lf 17248887001) (lf 1925155))) (node (node (lf 756683911430455428) (lf 11745419407) (lf 14832853147) (lf 3309863)) (node (lf 7822230220957683957892) (lf 68723570860085) (lf 9445746397715736690848) (lf 3375461)) (node (lf 18144022470681) (lf 811075) (lf 15906709681) (lf 10201423896)) (node (lf 3154452519) (lf 13893165199) (lf 68727732019293) (lf 105565196386356))) (node (node (lf 44531361898505) (lf 11879686313) (lf 68725718556749) (lf 3211577)) (node (lf 1677910025) (lf 139100906021021) (lf 9003074085041039229092) (lf 3482023)) (node (lf 88521357631641) (lf 954875284410613892) (lf 811059) (lf 15771861020)) (node (lf 97318121824421) (lf 5704933395) (lf 9445872510601273245884) (lf 12885778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xada423c38b0865 0xaf2157c2af0b16 0x17343024849852a 0x21361fd84349097) (w 0x213e2f185790829 0x1b82428c5790c09 0x16142fd48538e26 0x12ac21c45fb8bfe)) (q (w 0x215638e86bc8bff 0xe7c21c88578d2a 0x1c4242cc38b0a3a 0x2176369885b8e26) (w 0x2186268885f8bc6 0x141a431c53b08f2 0x18fa280c5010b0e 0x1624213450790aa))) (q (q (w 0xfec20c4427885e 0x219638e871a885f 0x179c30288678e1e 0x21ae2e684b710d3) (w 0x181a2ffc0e90bfd 0x1faa436c6370e36 0x1e72437c7f10a86 0x21c641d8803031e)) (q (w 0x8a2439c18b0221 0x442193c327065a 0x138c286432d8312 0x21de067842890eb) (w 0x21e635e871d0d61 0x21ee1fd8433082e 0x21f60ce81890f29 0x21fe3e8844f0fa9)))) (q (q (q (w 0x1c6c440c71d0da1 0x106a441c4d50e37 0x1c042c1488590f2 0x16b42e047018c6e) (w 0x1bbc37f86c2910f 0x222e2be84ec9113 0x1bb431887210c11 0x223e38986b2911b)) (q (w 0x133c20b88918da6 0x220435e489387f6 0x10ca44ac4cf1103 0x1b6c36c48979102) (w 0xcec26a868f0db3 0x226e2e686009133 0x1ad244ec5a90b89 0x1b4c26b489f8e12))) (q (q (w 0x228e359862f1143 0x21da452c5cd0c05 0x20fc11448778b76 0x229e0d881c7039e) (w 0x1dd2078c63d01e1 0x1e22454c76d019e 0x8a2455c17f018e 0x5fc0aa48ad84f6)) (q (w 0x1734305880282ab 0x33c3e448af8c0a 0x16a43f848b18fa2 0x150c2fd48b38b5e) (w 0x22de2b88604916b 0xe9433586cf0d51 0x79c15f48b9842e 0x22f614c82b29177))))) (q (q (q (q (w 0x17e245fc3190579 0x107a460c5b5060a 0x1ad420bc4170aea 0x11dc096864d0c62) (w 0x85c316866c825b 0x171c2c4843c8cdb 0x231620284289187 0x422463c1e70581)) (q (w 0xa7415e48c98172 0xc442da85f89197 0x233e2a48228919b 0x42a468c5d90451) (w 0x3243f248d382fe 0xafa454c8a9018e 0xa5415948d58b16 0x236611b822891af))) (q (q (w 0x1ada33ac7130ce9 0x106c46dc6e50dfe 0xc4415948dd89da 0x23860f282c091bf) (w 0x238e15585810839 0x1ae220fc8a3083d 0x11d43b148a38db6 0x1fa40ce87de91cb)) (q (w 0x6540bf879491cf 0x23ae29c85fa91d3 0x1b7c476c71d0dd1 0x23c62e9860491df) (w 0x1812479c597057d 0x19ac10b48f58af6 0x23de2c585f48cd7 0x4247cc28906a5)))) (q (q (q (w 0xafa3c2c7850f1e 0x237a3c7c1b3036a 0xd5246fc2950b6a 0x1c5247dc1930616) (w 0x16b42e348fd8e12 0x240623e85e691ff 0x179a481c5cd0bcd 0x219c2f2490588ce)) (q (w 0x130623184c0920f 0x1d1a484c4a90865 0x1c24360490b82d6 0x1a62487c721121b) (w 0x244636a86998e12 0x245626a89138742 0x189248bc04b0e4d 0x433389198e0e))) (q (q (w 0xbf418782288ccf 0x448c86a49237 0x14e42f24919874a 0x18bc38885e6923b) (w 0x248642e85e6923f 0xa5415a492389ae 0x18dc35e8908924b 0x1054494c6b1124f)) (q (w 0x1acc38986969257 0xbfc1898228925b 0xc4e0de84ec85ff 0x1354497c71b0c09) (w 0x18aa498c31f0962 0x15f4274462b8c5a 0x1acc37084150c5b 0x8fc11449338c5e)))))) (q (q (q (q (q (w 0x212415a82b3065e 0x21543874935852a 0x1b1636d86c4926f 0x8a245ec0bf1179) (w 0x34446f49398536 0x179c19c884a9277 0x1b44387872109a2 0x1af436086370c62)) (q (w 0x167c2e683fb0866 0x24408c433988ea 0x11dc05984188123 0x16bc2e141198b4e) (w 0x6f428f84ec8c6f 0x24fe192834e927b 0x1ff244bc89709a1 0x2484268494186de))) (q (q (w 0x250e44084d09243 0x25162d684430b81 0x190a4a3c6db0d39 0xc1c19346438c6a) (w 0x25260c1835506a6 0x1db24a5c36f0829 0x227c38a494d814e 0x179c2bc8418929f)) (q (w 0x18cc38a86b912a3 0x18ce33b867b0c62 0x189631386250001 0x1062313c59f0c65) (w 0x13f2318c6310d6a 0x24a420c46338b56 0x9641a6467787f6 0xfdc2b2492984ba)))) (q (q (q (w 0x25561f2856492a7 0xe7a4abc5ab0b85 0xf942b649598a3e 0x47e08f815692b7) (w 0x1e4a4aec2d90bcd 0x25624afc4a90962 0xdbc3f54959809a 0x258e1e085e292c3)) (q (w 0x1cc24b2c2950561 0xb5c2cc496787d6 0x198e31a866292d3 0x180a4b5c6190fbd) (w 0x18d433e496d8632 0x199e33382168c6b 0x135a33ec1d312c9 0xb1c3e4496f9222))) (q (q (w 0x178c4a7841892e3 0x10642bc85e292e7 0x25d62cf86b10e1e 0x8a2352c6a50749) (w 0xc0c46b497785ea 0x13b40dc82ae92f3 0xc3417d822892f7 0x10542bc85e685f7)) (q (w 0x25f631786b30e22 0x25fe26b89110739 0x1a5a4c0c477083d 0x8c159498390a6) (w 0x261e11f82b2930b 0x170a4c4c60b0b85 0x1a6a4c5c5a90c1e 0x2b44a6469b8dfe))))) (q (q (q (q (w 0x2636033824a929b 0x1dba4c7c92d0835 0x19024c8c17b02de 0x11cc20a4993911e) (w 0x188430f8000932b 0x18861fd89088c3f 0x13424cbc47709a1 0x12a419c499982de)) (q (w 0x18bc38889028673 0x12a444b462f8d16 0x25c616589708e23 0x13424cdc2cb1001) (w 0xdf4281499d8da2 0x268622185c6933f 0x10ea4d1c58b0579 0x220426a49a5893e))) (q (q (w 0x12a43e949a78872 0x102414e85989353 0x26b608e80969357 0x26be204829d0182) (w 0x1c424d8c71d0d29 0x19da4d9c47702ea 0x1f424dac5a708ee 0x1e024dbc7f7058a)) (q (w 0x103c2cc49b988ee 0x26d605989b49377 0x15b24dec45111fd 0x61c08849bf8c16) (w 0x270e0bf810c9383 0x168417781631241 0x271e202843a938b 0xe724e4c90d0865)))) (q (q (q (w 0x16bc2e349cb8d2a 0x25de1808976939b 0x24824e7c23f0629 0x114c4e649d182e6) (w 0x275638e86de93a7 0x275e25b831f0c09 0x10bc4ecc94f0bcd 0x168417780b30906)) (q (w 0x26862d689a093b7 0x7624eec25f00f5 0xac41aa80d1046e 0x277e0cc83030566) (w 0x1bc427681ef0a25 0x168c34e86db0dce 0x25843f5839f09c6 0xe2c29089e18a3a))) (q (q (w 0x11343f387e513c7 0x1342e285c3088e 0x279616487df0c36 0x10e24f3c9df01b1) (w 0xafa4f4c38b096e 0x23544f289eb852a 0xd3c13a897693db 0x120c21749ef86a6)) (q (w 0x17124f9c0a713e3 0x111c2e249f58b5e 0x164411b82b093ef 0x40a4fcc23d0bee) (w 0x26408145078a0e 0x276420c49fb8c7e 0x17344fec48313b3 0x222500c59f13ff))))))) (q (q (q (q (q (q (w 0x120c20c4a0380ea 0x264e4c98102940b 0x1712503c7090e41 0x186c504c5ad089a) (w 0x3763ef80dd1417 0x283610c821d0665 0xe8a507c3290451 0x186c4fb492d925a)) (q (w 0x1b8a509c5af1423 0x28562f288fd91fa 0x16bc3f384470879 0x28443f34a178b12) (w 0x120c20b4a118fbe 0x1bfc2fd86b71066 0x1ddc1b7866109ba 0x277c41681fd06aa))) (q (q (w 0x74c0dc82370132 0x8a44b282b30486 0x212412e832512ee 0x113428b881f009a) (w 0x27dc2e285c31062 0x6cc0ee81ed0c36 0x198c0fe4661852a 0x22bc026872503fb)) (q (w 0xccc16989650372 0x127c25d831904ba 0x145c0ee843f1092 0x198e4fb84470b8e) (w 0x22be14a898512c9 0x284433086630ff1 0x198e4f682c9142e 0x10f24c2c25d0579)))) (q (q (q (w 0x222c20d4a17881a 0x178a50cc5a306de 0x1c844254a1b8aee 0x27fa50ec6c10e12) (w 0x106250fc59f014e 0x27ca510c84d10f2 0xa544c249f38b3e 0xc144228976930b)) (q (w 0x26164c281ea9447 0x26ea512c1b303da 0x13cc1148537076e 0xacc06c89df03a6) (w 0x113431b829512ca 0x277e30d85af0b8a 0x14dc1db85351375 0x212419289df12ee))) (q (q (w 0x24001800d03d2 0xa542e2844d144a 0x6cc07a81ed0b5e 0x1bc24ddc61b0862) (w 0x1344f149df8db6 0x170c2e2844d0fca 0x1062512c2c90c36 0x1af4241871d0d62)) (q (w 0x10d43b68a27929a 0x8a407484b7060e 0xcac19283fb0f12 0x16b445982bd0fca) (w 0x6cc512858b0b36 0x2132514c2c90fde 0x16b43f283fb144e 0x8a2513c76d0b36))))) (q (q (q (q (w 0x28a2515c2f7060e 0x25342834a299376 0x113425b87e5109a 0x16a407480470b8a) (w 0x67c18b87890e62 0xd4c0ae8199031e 0x864110825904ba 0x26ec30d82c91452)) (q (w 0xc5e1b48504808f 0xa6c283c2830451 0x1fbc30d834d057a 0x50c24481249453) (w 0x6641aa823b0276 0x8ec25b8a268477 0x8a40748a251166 0x28a419583250f12))) (q (q (w 0x7ac004800301ba 0x1fbc0d980f503da 0x11c30d89290592 0x168c20d40479376) (w 0x8ee3fe894101bb 0x144c244c9df0d39 0x138c026838b073e 0x145c29087fd1282)) (q (w 0x77434ec6170c6e 0x24a616480470fbe 0x11344efc6170b89 0x16bc49487f71453) (w 0xb2433180470fbe 0x764158404793da 0x1982331c21d052e 0x19862d789eb1376)))) (q (q (q (w 0xafa494c7130dd5 0x260c1cf49bb807a 0x28b6120814293db 0x28be2a885531171) (w 0x1f92518c57d0a25 0x1342d585ad13c2 0x11c1c289e50592 0x215c1cf46618cc2)) (q (w 0x2796198822890af 0xafc14a89bb1309 0x19843d487df052a 0x11e0f682c9008e) (w 0xaf4330c25d03d5 0x4424c2c59711e6 0x26ec3304a33806a 0x198621e82bf057a))) (q (q (w 0x444087819501bd 0x7ac0048003006a 0x28d615f82bd04ba 0xe2c2178879086d) (w 0x16bc51a4a3787f6 0x185c2e2858b0b5a 0x1d4422987a903da 0x6c15a4a39808e)) (q (w 0x172251dc0cb0226 0x28fe2298a3d8c2e 0x1bac1cf81f50a25 0x24f437087130d2e) (w 0x1d3c370c4e306de 0x166c2d585af0eba 0x1d5c28e838b0b86 0x114c223844d0eb2)))))) (q (q (q (q (q (w 0x13b2520c61b0b92 0x291628b8a4386de 0x2cc177848311c5 0xd541948a2a91c7) (w 0x28ac49f4a4786a6 0x291c14182770452 0x1d14524c199127f 0x1d2c30d836f11c6)) (q (w 0x1bfc35b86790ec2 0x138c0de8a450dca 0x1d8c3ae87570e9e 0x16a42d585ad0b5e) (w 0x13b2522ca410b36 0x1a5436f839f03f2 0x144c525c6e90e3a 0x1b843a789eb03ba))) (q (q (w 0xe2c27185a306de 0x293e0ee82c0949b 0x145c52685210eb9 0x1d5c4fb87591482) (w 0x186c52285c5089a 0x29364a785ea948b 0x13aa371c7090dc5 0x14f40dd85eb11fa)) (q (w 0x236c27445eb8b3a 0x294e29c85f694a3 0x1432503ca070dd9 0xa0c193488d911a) (w 0x1bba52ac34f06aa 0x24a435946ef8dfe 0xfec4b0841a9253 0x296633087e694af)))) (q (q (q (w 0x1b7c27681f913c1 0x138c4b086e90e3a 0x7d44f041f98fd6 0x1fac27181f90a26) (w 0x7e617885ea83eb 0x1e940fa838b14b1 0x166c2c5858903da 0x186c2e285af0b56)) (q (w 0xe2c37041f588a6 0x1da4330877685e3 0x1b863c786608bd7 0x1b843da8831127d) (w 0x19e447182f10bd6 0x24f437286ff0d6e 0x6740f6836f037a 0x29663de8a348bd7))) (q (q (w 0x17ae0f685170bd6 0x210433082f11065 0x2962178c1ed0f8e 0x7d417885eb09c6) (w 0x166c2c585890a2e 0x16ac2d785ad0b52 0x7b4229861b0b8a 0x7d43d88a3483eb)) (q (w 0x16b42c58a4103da 0x114c30d85c50b5e 0xbc60238a39148a 0x17ae177848310d5) (w 0x291a330c5ad0b89 0x238a51cc2290502 0xafa33cc6b70cf2 0x1bfc37248e383ba))))) (q (q (q (q (w 0x44400c810c9483 0x29662d585c6948b 0xad415982d3139d 0x296e12c8352939f) (w 0x29761808977064e 0xd3c1aa8281064d 0x9d403a826894bf 0xc044bb8a5d064e)) (q (w 0x16441594a5d94be 0x119c04c85f914c3 0x13c2531c4150836 0xacc0dc859114a6) (w 0xca428344f1856e 0x141e1a78355064a 0x1b6c2bf867b0555 0x105437286b9127a))) (q (q (w 0x19e424180b30dfe 0x8a22bfc1bd06de 0x6c15746b9864a 0x28c421946db8032) (w 0x1bfe2a185f68dcb 0x10dc27689d50d79 0x1af6271838b06de 0xa5c46cc25b11b1)) (q (w 0xade1aa82b3056e 0x10144eac0cf0855 0x18ac0004a318b76 0x294e11e85048c57) (w 0x25da532c04b0745 0x6740864a6784ee 0x29ae30d89f494d3 0xd541a9832912ed)))) (q (q (q (w 0x29be2298a6a94db 0xcca538c6eb0a1d 0x5240974a7385a6 0x1c2435f864d0866) (w 0x4be35986b50e26 0xad20a4c31f10d5 0xaea0ebc5b903ae 0x97415f426184c2)) (q (w 0x8a4326c2951092 0x143a53ac5d90d6b 0x19345394a7789c6 0x261c15a4a739092) (w 0x263e4c7839e930f 0x52253cc3190581 0x29ee17584830b3e 0x27d2500c2eb1401))) (q (q (w 0xbac0a44a7d8c2e 0x1a4c3484a7f8906 0x1c94540c33b0d23 0xb0412f81589507) (w 0x9641604a858662 0xe2c271851284b3 0x275c4878434950f 0x24d4539490f896e)) (q (w 0x2a2614a82b30c9a 0x7aa545c45314f9 0x287a546c0d90012 0xe40404a8f87f6) (w 0x2542cc4a91806a 0x1fe434e87f69527 0x7cc53e8447089a 0x1a76545875105e2)))))))) (q (q (q (q (q (q (q (w 0x57c05380e91325 0x20c4413879b13e6 0x25dc51187610efe 0x66454649938606) (w 0x264c45782b306aa 0x2124326844d0656 0x186c4f58a6b13ee 0x7b414a869d0b5e)) (q (w 0x2a2c17881fb04d6 0x1ba44d8839e8d3b 0x292a374ca8706de 0x138c543836f0b46) (w 0x145c290875d0716 0x2400180d89327 0x292e47189929363 0x181a53ec64d1235))) (q (q (w 0x292c3ab4a8d940e 0x16bc31b85c5089a 0x1a741658a8b052a 0x1bb638486ec9497) (w 0x27da525c6171495 0x1d642d78a958c2e 0x2a2c34e82cb1496 0x1a740d989ea8d3b)) (q (w 0xca412c83528d3b 0xc2417c822884b3 0x169c0598a049497 0x28861fd8a20952f) (w 0x211a2f5c5a10bd5 0x1b0639087090d82 0x17344ed47098c0a 0x1c8425b89c89533)))) (q (q (q (w 0x162c2d68a349393 0x1a740f685c5146b 0x15fa54dc61708a6 0x1a4c32a457f85de) (w 0x241e483884a8cab 0x2a762c4858b0dc1 0x27cc45989e30b85 0x40c32087130d66)) (q (w 0x1e243b6894d01d2 0x7ec0ae818f0332 0xb2c3ef861b008e 0x289c3f846418d3a) (w 0x292c51284b701d2 0x291c19583290f12 0x9ac3f7835306aa 0xb2c3ef861b008e))) (q (q (w 0x190434e8a9b0e9e 0x1f7c30d8a090fca 0x1a7454d874f0596 0x27841c2843c8c83) (w 0x28243f2804703f6 0x111c16587df0c36 0x28442c485ab0d3a 0x1d3c16586410fce)) (q (w 0x170a023c69d1536 0x1d5c17881f31326 0xb143a8861b1412 0x7ce54d80470592) (w 0x16ac3b1857f0eb9 0x6643a281f30b52 0x28243ab83fb0b4e 0xb2416287510c36))))) (q (q (q (q (w 0x1d8a0f9ca9b008e 0x1d143a38a4b0bd6 0x291c18c832b0652 0x1d840f9835306aa) (w 0x28243ab82f104d6 0xb2416287510c36 0x24f20f9c0471536 0xdbc27186791482)) (q (w 0x169c0cc874503f7 0x1d142d381fa8aff 0x1d8c3ae857f148e 0x1d644fb85a90b56) (w 0x7dc504875703e6 0xbc43b0861b04d6 0x11c16282c90ea2 0x7d43d840479536))) (q (q (w 0x114c30d85c91412 0xb1416487a90e96 0x11e34e80470f4a 0x141a0f9c5cd13ad) (w 0xd520faca6d14ce 0x14120fbc3010506 0x14c42fb41fb8b1a 0xd3c15982b70b22)) (q (w 0xdbc42042b7860a 0x15fe25b884a85e3 0x7e00f824103b1 0x7a2f5c03913b9) (w 0x14dc2ed401f8362 0x155e29985568bb7 0x13921c8c3630721 0xd9420744e586ce)))) (q (q (q (w 0xdfe1b0837e881f 0xe0a1c0c3610701 0x6cc0f5438386c2 0x7660d881d883d7) (w 0x25920edc1b103b5 0x16bc49246418b5e 0x1a762228a308cf3 0x1502359c1b111b1)) (q (w 0x14a429f45418a52 0x78e0d581e28a7f 0x267a0e2c1a90389 0x16ec4ea45b78b6e) (w 0x249628c8a8691b3 0x281249ec0e913d1 0xc3c4fc49938b3e 0x198e1128662933f))) (q (q (w 0x218a4eac18d14bd 0x11f44e248638b3a 0x25ce2cf8972938b 0x29724eec52b145d) (w 0x193449a49e1831a 0x278e0cb8a38926b 0x13c24f4c5b514c5 0x18a400044f18b6a)) (q (w 0x631180008c53 0x85a311c665042d 0x1a841d242178cd2 0x19a635183a48ccb) (w 0xe92350c6a70749 0x1aac1d246a38d52 0xf1635683c4874b 0x160a22cc6c908b1)))))) (q (q (q (q (q (w 0x1c142c146a78e06 0x194638e86508b07 0x11621e2c7130789 0x1c4c35344598e26) (w 0x193e349864e8d4f 0x1992311c70b0c45 0x1c3400046658e16 0x19a638686688003)) (q (w 0x197232bc7070cad 0x1c1c340465d8e0e 0x85e37e82168d03 0x1922349c6fd0d41) (w 0x1b3c31446498d9e 0x1a8636786a28c53 0x192a32cc6870cb1 0x1a1c31c464b8d0e))) (q (q (w 0x19c634386708c73 0x42343c8190021 0xd9400843af875e 0xd861b0801086cb) (w 0x42351c7ab0021 0xd5c00846a9902e 0xd8e1b1801086af 0x421b3c3670021)) (q (w 0xed400843a98752 0x1aae3e78010876b 0x42356c8130021 0x1fd400846c9900e) (w 0x1bf640e80108d9f 0x42381c80b0021 0x203c00847058eaa 0x1c2e3f180108e0f)))) (q (q (q (w 0x42386c7350021 0x3c1dc40118ee6 0x1e00383b8801f 0x1a1a006c00d0771) (w 0x6dc27243b98f86 0x1a1e0d386a289cb 0xd5a351c7c10d51 0x6dc1b343578f5a)) (q (w 0xd9e2d788ae836f 0x1ab2354c7a10d55 0x1ec436446ab8f7a 0x1b263d486ce8d5b) (w 0x1c0a367c7c70df9 0x1d2c38246fd8f6a 0x1c163dc87068e07 0x1c32383c7a50e15))) (q (q (w 0x1da4008470b8e5a 0x1c362da899e8023 0x1af2389c16b1261 0x6c0ec46bd8a32) (w 0xaea38ec2b5130e 0x4bc51b472d939e 0xfec05982ef152e 0xad2097c4830716)) (q (w 0x1aa239ac1cf0532 0x1db23aac0bd019a 0xd923b9c2e705d6 0x1ae23d5c8f303ce) (w 0xd541a782750502 0x1f0e19483528d73 0x198c14b80230561 0x1c3412d82290cc7))))) (q (q (q (q (w 0x1c3615b8355069e 0x214c42d8a1b09d5 0xff448c47cf8b3a 0x29c20b47e387fe) (w 0x11dc053841e8feb 0x202e4b783a2900f 0x105404c857d12f5 0x223c42985a3082e)) (q (w 0x17e411e88d0901f 0x110c2e2423d8bf6 0x78433348138b5a 0x16d438641df83be) (w 0x90c0ec4667860a 0x164415882b30046 0xaca386c5fb0bf2 0x8a214bc2970cc6))) (q (q (w 0x23c2140c28104ea 0x129426846638946 0x206638d84d0902f 0x207623484a30cc6) (w 0xa54457c32b0579 0x23c625184d091a3 0x11a440b493188d2 0x21944288418902f)) (q (w 0x134436986d1111e 0x25ee2ec85f892df 0x762478c46d11e1 0x6043b7499f846e) (w 0x35c21449f38e66 0x3400786c893f3 0x1940454a05800e 0x1341b783a280cb)))) (q (q (q (w 0x1cc03380809423 0xc8619086049437 0x135a512c3e300f5 0x17944214a2788ea) (w 0xbca517c5290a5e 0x17442f342f38d06 0x1052170c2e10ba3 0x15aa341c35d06b2)) (q (w 0x1bd42a04a318a9e 0x8c451bc5290cca 0x297629684ea9473 0x144a52fc2dd0ba1) (w 0xc1446b4a638062 0xbc5314a678b6a 0x29b627184e894c7 0x2592543c3e70d49))) (q (q (w 0x121254dc5b5060a 0x1894366809d0136 0x28e204dc6a50d26 0x14ac3004a9f8786) (w 0xf0c2744aa18a5e 0x2a8e2dd88288787 0x17d2552c4e314c5 0x1341d04aa78a72)) (q (w 0x29762948a5c9553 0xe8a555c02706c1 0x12c42684aad87d6 0x3c00686aa955f) (w 0x16d45514ab1800e 0x2ace06b86ce9547 0x288e18287c71445 0x2ad620280d50859))))))) (q (q (q (q (q (q (w 0x2aaa55bc3190c09 0x127c21f4aab8362 0x28164008a049573 0x2aee294852d09d1) (w 0x2af621583c90935 0x25b255fc2970451 0x1be429f496d8a9e 0x3437e4ac18d42)) (q (w 0x2b0e418800f000e 0x135a488c9110745 0xff420a49139226 0x2afe48d8abe958b) (w 0x235a563c373073d 0x2b262dd830301aa 0x2b2e16c83190699 0x10a421583c90701))) (q (q (w 0x212a566c0050186 0x12c43ce4acf9032 0x25941b381d895a3 0x15242fb4ad38b5e) (w 0x248256ac2291236 0x2b662588ad78b9a 0x21245398a0d15a5 0x12b425186a094e7)) (q (w 0x12b425186a495b7 0x11dc053896e95bb 0x21b643686d095bf 0x2b8620284430851) (w 0x25da571c8651095 0x27544f089ef04ca 0x11d426849e1831a 0x2b9623e84d093df)))) (q (q (q (w 0x2b9e14182770451 0x2ba60da81b10561 0xd32575c13701b1 0xe142204aed95ce) (w 0x2b7e2588ade95df 0x25f2488c9110999 0x42578c80f05b2 0x2b8a579c0d501ae)) (q (w 0xd52571c6d10632 0xc0c5744af5851a 0x30c57947698ed2 0x2bde448841695e7) (w 0x106257cc53509c9 0x2bf62688afb9122 0x19e44b2831101b1 0x1b642684aff8b5e))) (q (q (w 0x2c0e16c89209603 0x2c16268871b0c01 0x2c1e06a82fb0565 0x2bb2346c6ed0d19) (w 0x1245564aed852e 0xe741ea84d4955b 0x14ec2744b0987ce 0x213a585c59d06da)) (q (w 0x223c2ce853b06ea 0xf3c286484f90b6 0x16745784b0d87a2 0x22400b808695e3) (w 0x12be25784d4961f 0x712588c1e50575 0x2ac20b41c58466 0xb9c2f24b1386ee))))) (q (q (q (q (w 0x2c5e16b85da962b 0x237a58cc44b0b89 0x18642e44b1b818e 0x5e41f584d4963b) (w 0x22400b806c963f 0x5d44cb4b21810e 0x2c8e2bc8846932f 0x10aa44ec60d1139)) (q (w 0x16d415b4b258b5a 0x193419982bc856f 0x1aa2593c2950bb2 0x44405d8b29806a) (w 0x112415f8a891476 0x2cae14a87a10fb6 0x1d52596c4531139 0x434088843d006e))) (q (q (w 0x2b9c3e14b2f880a 0x1f0e28382f91496 0x167c4fb8a7f0fa5 0x4be2cf812e94ff) (w 0x1f2409786e10fa5 0x29fc2c4858b0b5e 0x57459687dd08a6 0x6543b5818b0f0e)) (q (w 0x2122097c19d0f96 0x29fe2dc8295139e 0x4be0978a090fa1 0x4ba598c02703b1) (w 0x31c086412f8c2e 0x10bc59587d29667 0x120c4818715113e 0x31c2cf876b05d6)))) (q (q (q (w 0x1f2419a80991162 0x114c3e485af021a 0xd412e81ea9163 0x277a595c2bd057e) (w 0x18b420e49df88a6 0x17b438a889f0dc6 0x1e8451a89de883b 0x1f74458829f08a6)) (q (w 0x1722316c12f165a 0x442458c4530c36 0x276c3b54a35825e 0x7d412c8a2b0f92) (w 0x17343d087db0a0e 0x112443f87d30c3a 0x2cb43ee84cb146a 0x4be31687cb025e))) (q (q (w 0x141e15e858b0b89 0x2154423487f8c36 0x17142c58b2a946b 0x1f2c097861b08a6) (w 0xdc1c8412f8c5a 0x2cae1c589148c5b 0x1cbc0b983eb1352 0x1f4c088803f009e)) (q (w 0x3243b58755165e 0x2cae2548b2a8eab 0x145c09787550fa9 0x10d23aac10d137a) (w 0x2cd63688b2f90aa 0xfc1cf85171379 0x1b5434c838b021e 0x119c1b4815d09a2)))))) (q (q (q (q (q (w 0x1f5459285ad0852 0x134a59bc755025e 0xd408744d390ba 0x1024354885d857e) (w 0x1f5259bcb370b2e 0x2ce6218812f1352 0xd8c1ee845b001d 0x43c21e843b006e)) (q (w 0x2b842028b250792 0x1e843ed8b370fa6 0x271c3e94b378b5a 0x2cdc59dc49f1672) (w 0x2cf62588786966f 0x2c9459fc01d021d 0x13425a1cb371683 0xe2c44b4b35966a))) (q (q (w 0x2cfc2138467168b 0x1d540ae812f0faa 0x2d0c1fc8b3b166e 0x1f4c2028b40967f) (w 0x21259bcb37167e 0xeac036825b0ac2 0x131450681a50666 0xec14d82c102a2)) (q (w 0x10ec4dd838f007a 0x1694481403b887a 0x148430587d70fba 0x57426886d310b6) (w 0x18643e589bd05ca 0x1dac3aa812f0faa 0x1b63308b370192 0x171201dc4050075)))) (q (q (q (w 0x1f742d681a58c16 0x4bc3ea806d08fa 0x2cec59b80c90ed6 0x12ac21d87d280db) (w 0x17344e2438f893e 0x7a416045618962 0x173448f871e83d3 0x198623e82ef1096)) (q (w 0x1f0a3aac3eb09ad 0x186428347c38c26 0x16a430785c48a0f 0x2484152896e923f) (w 0x28362e684750b4e 0x28344f181690e5d 0x1e843ed85610ed6 0xca418c806d0fa2))) (q (q (w 0xcac3c384b1064a 0x4bc3ea891f0fba 0x2e43544b378a0e 0x434522872f009e) (w 0x28343b581690222 0xc6403687d10ac2 0x1f7419587870962 0xd1409787d5123e)) (q (w 0x25ba283c507166e 0x28363b580b308ee 0x1b4259bc8551099 0x2cfe26a8b3b946a) (w 0x28d43584b4187d6 0x6962d481a4946b 0x134423a8b438fba 0x11d41738950968f))))) (q (q (q (q (w 0x216c4478b430b4e 0x2d260b58b470da6 0x24541c4838d1231 0x1f5c2d585c70a2e) (w 0x25f42e783c106de 0x1f7423a85e70bda 0xfc39783eb034a 0x434087876b0322)) (q (w 0x2cc15280a3016a 0x1b4c42d8b490132 0x1f643e6879f168e 0x5ac03687d10b4e) (w 0x141c3e5812f0faa 0xf06479843c854b 0x4bc3ea84b10549 0x17b61ee8390854b))) (q (q (w 0xf44c289198876 0x2ca40884b498f42 0x165c15e8151148a 0x2d2421f8a17087a) (w 0x44401b86a89653 0x10ec14e8151148a 0xf0447982bf0582 0x5fc5064b299652)) (q (w 0x2caa506c5a702ba 0x13c39783eb02fa 0x291408886a9007e 0xc642e38517141a) (w 0xb044d4858b053a 0x283659487d3057e 0x11dc0ba831912dd 0x2e4049876b057a)))) (q (q (q (w 0x43401a80990d52 0x24e4d48a450222 0x223c36989a909a1 0x5fc3b584770232) (w 0xfec506809302ba 0xa943c38b290fa6 0x4bc3ea85070f96 0x1b603687d10b4e)) (q (w 0x31c049c1930219 0x18a41bb8ac48233 0x1bc038866b1172 0x5340a58a5f0056) (w 0x1954447885b109e 0x8ac36e86d3022a 0x764268808d012e 0x1b6c157838f0d52))) (q (q (w 0xd417d87870e5e 0x5740bf81910632 0xaf415f864d021e 0x16d43ee8475021a) (w 0x1e7c3ed85890b16 0x1f543d087d90f9a 0x4643e580c7025e 0x1f5c2d1806d0f92)) (q (w 0x43c14a871c80df 0x1bc03687c9018e 0x2bc4450406f8fa2 0x145c23a836f07d6) (w 0x1e843ed8a8880e3 0x1bc06381190b72 0x432037c06d0f92 0x246421e408d8322))))))))) (q (q (q (q (q (q (q (q (w 0x2d12152c40d022b 0x61c086438f87f6 0x1b7602789c08a0f 0x2d1a38ec5211399) (w 0x2bc45a148a18962 0x1f441b788a10da6 0x5d423b89cd0a2e 0x1bc3b5871d0fae)) (q (w 0x4bc3ea806d0f92 0x2ec354471d8fa2 0x228636e85070196 0x1f24397871d0f0e) (w 0x1c43ee471d80da 0x1f4429081a50fae 0x1f542d781750b8e 0x1f24037876b025e))) (q (q (w 0x1cba038c71d00da 0x58c0b987871142 0x1f4c4d4838e8e3b 0x1c7423b86191632) (w 0x1c43e587d10b5e 0x4bc3ea806f0ed6 0x29f2037c06d0f92 0x1b43e487a10fb6)) (q (w 0x90c27d8b3080e3 0x16442cb85f711b2 0x33c03882b3055e 0x1b43e4806f0b76) (w 0x16ec06788d680e3 0xe3e03687c900de 0x102415a885d1555 0x17c443b84270b2e)))) (q (q (q (w 0x16ec0678071071e 0x1c603687c900de 0xe3e01384f903b1 0x76415d800303d5) (w 0xc5453f89cf0442 0x4341c784270272 0x261c15a82b3137a 0x1bc06785bb052a)) (q (w 0x4e6038806d0f92 0x165c15983490219 0x7621c7c5bb019e 0xad44c3859909ea) (w 0xd2415744f5852a 0x13d400e80270226 0x21dc1e4849b08ba 0x4e408c838f11b2))) (q (q (w 0x1bc2dd80cf025e 0x1714038806d0f92 0x1b43e4806f0b76 0x1be4c381d880db) (w 0xa6c15e4071856a 0x4e622887d08233 0xfec23a8b3b0999 0x1dac18c8660871f)) (q (w 0x7d452383530f92 0xfac397819b051a 0x1e843ed859f071e 0xdbc449438f8c32) (w 0x11dc05983eb0fae 0x1dac39785210f92 0x64c0cd85c314ce 0x1f0c2d4815d020a))))) (q (q (q (q (w 0x1f444d4838f0fba 0x112c22886190fa6 0xaca1c7c7a10fb6 0xc1c1a5445d8b76) (w 0x1f541c7806c89eb 0x574581438f825e 0xa6c5738353069a 0x1b4426644fb857a)) (q (w 0xfec2e587088e3b 0x224e1fd8b3a8e13 0x5ac3c3854913c9 0x1f543d087db09a2) (w 0x224c1c787cb025e 0x1c242fb85f908ce 0x11442d487d30fa2 0x1c2618c806d0896))) (q (q (w 0x13440b5832f0f0d 0xe3c3e5812f0faa 0x1f442fc84671126 0x112c22885a90fa6) (w 0x1c26036870905ae 0x168c1b78a350829 0x119c2a187d71127 0xfec2d485f70bf2)) (q (w 0x22842c882bc9143 0x112c22887d30fa2 0x26a2384c70900da 0x4bc3ea87090896) (w 0xa9c276470980da 0x182c38448a18836 0x223c42988a08e13 0xcc415e48a18b46)))) (q (q (q (w 0x252e2d1894a9233 0x138c4f2c8a10d7d 0x14843eb884706de 0x1c42506c5c30a2e) (w 0x28d623b81750716 0x28343e483110ed6 0x1f542d4860b1672 0x1c241c787cb025e)) (q (w 0x4e2384c06d0272 0x4e6036870907f6 0x1b409c844b0fa5 0x1adc52084ec8273) (w 0x28361c583388e13 0x144a53fc5210b85 0x28343e84aab8732 0x1b422587d308a2))) (q (q (w 0xe3c3e581390fba 0x2c1a036c12f0faa 0x4be23e876b0c9a 0x1b4c4f787d109a2) (w 0xa540bd87a10fb6 0x1d3416387c90b5e 0x994130413980da 0x1e843ed812e84c3)) (q (w 0xb1c3e485af052a 0x2b3a097c06d0e9a 0x1f240bd88490632 0x4bc036874d058e) (w 0x996202843c825f 0xc00480d9139d 0xacc04c896e871f 0x193418c838f05f6)))))) (q (q (q (q (q (w 0x5ec3d087db1092 0x11d42cf85dd0b5e 0x1f2414a812f0fa2 0x1b43a68335058e) (w 0x1dac05f86a8871f 0x179c16c82eb06ce 0x167c04c84190af2 0xacc17d89ce8d53)) (q (w 0xe3c424864d0d52 0x216c09787d108ea 0x1f6c2ee8139111e 0x16bc19a82950f42) (w 0x1b43a682c70f92 0xa5453e82b2825f 0x4bc3ee87db0b5e 0x1d3416387c90f42))) (q (q (w 0x7ac15f413980da 0x1f2414a864d071f 0x1aa6036874d058e 0x212418c88b712dd) (w 0x5ec26886d110ca 0x1d3416387c90132 0x182c38648b780da 0x150c2fe4af18b5e)) (q (w 0x74c326822905ae 0x2bc657887db0f42 0x16bc15688b708ce 0x1f242088aff1092) (w 0x1d3409787dd058e 0x1aa4004800300da 0x182c53f42ad8272 0x1b442bc8b2e8d53)))) (q (q (q (w 0x1902389c4d50e26 0x1f6c326891b15e2 0x4bc3ee85af0f42 0x1d3416387c91092) (w 0x13cc27248b780da 0x17c42f786410b32 0x108c21085c70b8a 0xab43e88139116e)) (q (w 0xa543ed812f0fba 0x1d3416387c90b5e 0x23b4492412f80da 0xab61f2856a8273) (w 0x204c3e944218a72 0x13ce1b787f489cb 0x167c42384e50fa1 0xa044a444e58aea))) (q (q (w 0x24bc26842f785ee 0x2c022f8c5cb0bdf 0x212c3c3872302ce 0x13ea3fac3190656) (w 0x17343d087db0c32 0x1f2c036874d0fea 0x186427244fb825e 0x215409787cb09f6)) (q (w 0x1aa2272c4d10da2 0x293c49244fb8b52 0x1fd642388510632 0xc640568aed0f91) (w 0x1dac42884170616 0x1f44279894b06de 0x1f6c3fa87d31026 0x183c036874d0f42))))) (q (q (q (q (w 0x1f2c27d87d70b52 0x219427287dd025e 0x1b44447885511da 0xd32272c4d10da6) (w 0x15242ec88b7941e 0xc2c2fd85f90abe 0x11dc3ee876b0b52 0x119c3d087db08ea)) (q (w 0x24be09787cb0c32 0xcfc19488cf0bf5 0x157c1a648cf864a 0x1fd2507c5fb0abf) (w 0x1fd642a88ed10ca 0x13b4576c233146d 0x1b4436f8b0909d2 0x11b423d87f50d2a))) (q (q (w 0x233c507830b0ed6 0x1f343ed85a50f86 0x1f4c27184670f42 0x139449787d11026) (w 0x4bc3e585170c32 0xc14386447b8bba 0x1864233847b0f92 0x1f442d6812f0f96)) (q (w 0x11ee27284e7125e 0x1fd439786d1163d 0x1e843ed893f032e 0x1f2c30c806d0e9a) (w 0x11f43b588cf825e 0x204c3e9847b0fba 0x1f2c30c892f0fa2 0x40a23dc4e5025e)))) (q (q (q (w 0x19fc07482cd014a 0x1cbc0c686690f0e 0x2c7c3e1839b07ce 0x18fc36887dd09aa) (w 0x1dac3fa847d08da 0x1f643e687db119e 0x1f2c036874d0f42 0x1f4c27283bf025e)) (q (w 0x11ec1b787d11026 0x29609787cb0c32 0x170c2e485ad08a9 0x132c0368619059b) (w 0x10c4052812f0f96 0xefe2d485c28737 0x1f4423a898b0fb9 0x2941cd87d31342))) (q (q (w 0x296272812f0f96 0x18641cdc5ab14fd 0x1f2c05287d708db 0x153c15640a5825e) (w 0x76436d8084855b 0x18643e5447b84c6 0xbdc4ea44e5825e 0x1cbc0b7876b09ca)) (q (w 0x2940b3878702f2 0x1f6c3d0806d0e9a 0x2372052c12f0f96 0x138c28c812f86de) (w 0x74c3eb82f78b46 0x36418686410372 0x110422183f90fa2 0x2400189bb087e))))))) (q (q (q (q (q (q (w 0x7ac04c829500da 0x212415f832f0452 0x12c43c38a890c9a 0x1f242d782951352) (w 0x1e843ed87cb058e 0x29424f806d0e9a 0x202c080841e89cb 0xf422089a88203)) (q (w 0x127c15e82c10b2e 0x19fe1958b3c8cd3 0x56c0ac81830245 0x7ac1c8825f0762) (w 0x165c14d829d0882 0x12c43c382bd0582 0x127c33f86691352 0x29aa052c4e5014a))) (q (q (w 0x2943ea8123889a 0x1b4547874c82b7 0x1f5430d89f70fa6 0x1f740ad87d1014a) (w 0xb6418183050ed6 0x29c081415b8b5e 0x664397876b0092 0x1b43a6815d033e)) (q (w 0x2cda12fc0a50faa 0x97c3c3863f096e 0x97e05287d5031e 0x1e1c35980e906aa) (w 0x2594424832b064a 0x1f6c30d89f70fa6 0x2943ea806d0e9a 0x1ad20adc15b0b5e)))) (q (q (q (w 0x17e42fd85d90486 0xc9435944e592ca 0x56e0ad87d08cd3 0x56a334c66912c9) (w 0x56e05287d50246 0x173424182ef10d1 0x8f41aa467f8b4e 0x3a4510825f08ce)) (q (w 0x16a452584470fa6 0x169c3d087db113a 0x186c50487d1015a 0x1e1c19480a50faa) (w 0x1d340ad87c90656 0x29243b5423d80da 0x186c50487d10cfe 0x1f6c18c80a50faa))) (q (q (w 0x97e3d0815b0f92 0x8f612f823d0fb9 0x10ea12fca070c05 0x1f4c22389f70b12) (w 0x186c11e849f096e 0xcac3c380a50faa 0x19fe528841a847b 0x8f4052887f0fa9)) (q (w 0xe7c07f84368d6b 0x228434b86bf01ff 0x1f5c1b784e30716 0x1f4c1fd85170a42) (w 0x186c50487d1088e 0x56c3e480a50faa 0x170a0adc06d0e9a 0x186c11e815b1346))))) (q (q (q (q (w 0x3fa0adc0a50faa 0x1ac435b88550d36 0x1ad207fc3fb0836 0x6e435e415b82b6) (w 0x3fc04c80fb0cf2 0xe2c1fd85a306de 0x8f6186867c81f7 0x1f4407d85210fad)) (q (w 0x16bc4fb87d31412 0x18dc28b80a50faa 0x56c3e582c70f92 0x1f5430b806d0e9a) (w 0x12ec539406d814a 0xa544dd8447087e 0x56e1b78416814b 0x11ac25084011669))) (q (q (w 0x11d42cf86828977 0x29c23b84168d6b 0x1cbe25489968db7 0x21da3b5c0cb06ad) (w 0x17343804787889e 0x1cd23ebc6b10f43 0xc2c2fd47358b72 0x21a618585f88feb)) (q (w 0x21de35888550c41 0xc4e1af83590625 0x290418985211021 0xd641ae84150d6e) (w 0x10f243fc5170b4e 0x29a2467c43b07ba 0x110c21d48dd88a6 0x61c02d8108925f)))) (q (q (q (w 0x10a41e4842a9317 0x26a655e8428932f 0xaca4fbc16b09a1 0x1a6c1cf4a078b5e) (w 0x29262478426941f 0x1702497c405125d 0x1ad22e0c4470c2e 0x2422534c81b10f2)) (q (w 0x1342535c35d06b6 0x16c437f4abd82ce 0x2bc6205843a8dff 0x172257fc0bd06ad) (w 0x2c0e30b8b018a4e 0x181a189c5a50625 0x33457f4b099106 0x16b40648ae095ff))) (q (q (w 0x2cbe25584d09653 0x231606784451189 0xea598c29d057d 0x136408882c1068a) (w 0x9944978037007a 0xd1416287f28077 0xdc01e81110582 0xa541ee87e10722)) (q (w 0x1f34370843d0876 0x1b862908a5889b3 0x2cde21e89bb0229 0x16ac3548a6914d5) (w 0x11444068809100a 0x29a637084530896 0x16b459cc4510b89 0x13a42338aa69677)))))) (q (q (q (q (q (w 0x2cf615086a6954f 0x16a42fa87e10b96 0x206c29c81b90cf2 0x13a427684670132) (w 0x168c341841b0d6a 0xd641ae8b3b100a 0xa4415e468386be 0x212c2e683190d4e)) (q (w 0x1a0c305881b0b3a 0x242435f86c50e46 0xd6c35886df0952 0xd6c493835f06ba) (w 0x26221afc51906ba 0xd7c40846838b52 0x1312493ca6906bf 0xf41c8498988b6))) (q (q (w 0x10f45a2c3dd1687 0xaf42cb8b478876 0x2d2e22582c11693 0x21fc0d284751035) (w 0x171c43fc5270f9a 0x2d3649388090896 0x2cda5a7c9bb0721 0x2d2c15c844b0b12)) (q (w 0x19e259bc9271012 0x79c10182a50ed6 0x544088476b8896 0xd4539843f16a3) (w 0x112c0f586191376 0x1dac5a9c25d0572 0x17142e38b4d0fc2 0x20145a5844b166e)))) (q (q (q (w 0x1dae493880914d2 0xa542e3887f0fc1 0x20143b582bf0b16 0x1dae49388090896) (w 0x334064803b15fd 0x26f4202842b084a 0x202422585ad1026 0x203201dc76b124e)) (q (w 0x106a066c03b13be 0x1f321acc35906ba 0x145c40883130a4e 0x4340ca87708627) (w 0x114c1ac80990166 0x1dae01f839e86b3 0xc4c37388a306b1 0x2034596881b0b3a))) (q (q (w 0x1f8453488110076 0x3342d688050b5e 0xec4068453147a 0x3362cb82bc8077) (w 0xc4e06785bb0569 0xd6600e8025021d 0x21fe01a80370781 0x26f2493c3ab0989)) (q (w 0xb143e689df8a4e 0x33c2dd8a888f9b 0x1eb43f987cd0fc2 0x186459d47cd902a) (w 0x6923e6c7cd14d3 0x1b841c14aff88a2 0x114c3e6803b06b2 0x29ae5358b37901a))))) (q (q (q (q (w 0x206c2d486a906bd 0x2cdc3e688050d6a 0xd7e53586bf111e 0x4440a884db0989) (w 0xaf44dd8035087e 0x13642cb88f3130a 0x16ac52c85c50a4a 0xdfc1c183a70756)) (q (w 0xd7c404844b06b2 0xee3e6803b0f5a 0xd7e14a85b90569 0x3c3564383839e) (w 0xeae413800d000e 0x136605d80cb0d59 0x148435ac44b14b1 0x1f3613888ac8f5b))) (q (q (w 0x24941c581f1073d 0x221e22688869013 0x167c23a85cd10c1 0x29ae188876e915b) (w 0x1434289825503c5 0x11d42e68b0483c7 0x242e0bd890a84ab 0xc2c59bc6130bf5)) (q (w 0x28c05a862a9697 0x2d5623a897c969b 0x1c006800f0e05 0xb4c1144b578ec2) (w 0x1734177890096b3 0x2d6e17685e69203 0x2d761f5816909a9 0x161c2c6830b0bed)))) (q (q (q (w 0x1af61fd86bc8b0f 0x6a430b8a090f5e 0x2494444843896bf 0x1edc2548b618716) (w 0x22da5afc1ab16be 0x1c3410585d90486 0x247c21185f90bf6 0x183c18286371536)) (q (w 0x16bc3df81a714ce 0x11f417589208417 0x2d8e5838766916f 0x1344186847d0ecd) (w 0x1c8c0e386d90c82 0xc64197884b0452 0x3a4424864d0f06 0x5ec25487bf034e))) (q (q (w 0x2d7a186c2cb00da 0x3541c187bb0b3a 0x27bc23e87af0ece 0x1b40bd84a909a2) (w 0x2d8a5afc30d0596 0x240c15d847d03ca 0x1ebc2ba8319066e 0x219442684351096)) (q (w 0x1b4c368885b10aa 0x1efc0d3830d16be 0x1b425485af052a 0x32c0eb430d8596) (w 0x2d8e165874896bf 0x1a1c57c82d71525 0x69c0e381e70452 0xb5e2d782950f7e)))))))) (q (q (q (q (q (q (q (w 0x139426e8adf0f6d 0x2c9c307891f06aa 0x8dc18c814502be 0xac415f82d7157e) (w 0x2ec3a480bf0ece 0x1a1c06187af0b46 0x193448d82b306ce 0x16bc14a81a70f7e)) (q (w 0xcac2fb87830f76 0x1d2416587a70c1e 0x90c3cf86870176 0xacc15f82d7157e) (w 0x193448d82b106ce 0xa542d781a70f7e 0x13940828aea82bf 0x183c48f820b06aa))) (q (q (w 0xacc1b387bf034e 0x1eca105c5af052a 0x694225896f0952 0x1ebc0ba84770b46) (w 0x2d8c59680cf0f6e 0x1e7c04c83190ece 0x2410587a70f76 0xb5c55f823702be)) (q (w 0xacc1b382b1057e 0x69c3df864d1236 0x2d8a272c5af052a 0x82c3d384e5018e) (w 0x2afc11b815f0012 0xd9c15f82d70f3e 0x193448d82b10566 0xa542d781a70f7e)))) (q (q (q (w 0x1e7a0afc5af0d52 0x57c424420b8596 0x111c54787b282bf 0x25dc18687a689cb) (w 0x1efc326815f0f8a 0xe14555430d834e 0x1b6422086db09ae 0x1c5c24f88ed113e)) (q (w 0x240c4b7870f0e2a 0x13943db830d0f66 0x167c24185270b8e 0x6ac06180950f5e) (w 0xb6418c87c5035e 0x2643d3876702da 0x25dc42482fb139e 0x16bc0d3864d0f7e))) (q (q (w 0x852186c29502be 0xc3434380190a4e 0xbec4e782bf03ce 0x57c2d78977052a) (w 0xb4c114823f0472 0x1efc32681a71092 0x69c4bb87a70416 0xb5a186c64d0f7e)) (q (w 0x4d404242d7839e 0xb5c10541358112 0xacc1b382b1057e 0x19342d78295061a) (w 0x18643d3420b9092 0xe4c26a44e58416 0x1bb436c84ed0a26 0x1c7c390872310a6))))) (q (q (q (q (w 0x6a40d584b10c0a 0x48c4f34687835e 0x7ac00486870f6e 0xafc16b831901ea) (w 0xcac3c182b306ce 0x74c3dd859d0b9a 0x19340d383250452 0x57c3e282950562)) (q (w 0xd540ae86370a2e 0x16bc424866909ca 0x82c3d387bf061a 0x6ac1c585128247) (w 0x22fc30141a7835e 0x48c54587488417 0xb5e22888d88563 0xfe41b4836f0f5e))) (q (q (w 0x6b442986a709da 0x2122186c1af0352 0x112c58c83c116a6 0x69c28987b3070a) (w 0x1eec2ce830d0dd6 0x6ac28b85270a42 0x48c3a485af035e 0xc360af87c50b9a)) (q (w 0xe2c30c83390f4d 0x26f422587af0f66 0x16bc18685c70b86 0x48c3a4815f0f8a) (w 0x290a091c2b10f6e 0x25ba0afc1af0352 0x442158c47702c6 0x165c15a430d90fe)))) (q (q (q (w 0x1a1e0c4834e89cb 0x2c62354ca8d0a1d 0x12a430047838b5e 0x11d421747bf8b9a) (w 0xaac1778766885f 0x6a40d680990192 0x236609187a30b42 0x16b422889050851)) (q (w 0x216c09187a30b42 0xfe43d7867511b2 0x48c3d185a10d4e 0x422482c1ad035e) (w 0x114404949e780a6 0xb9c17787a70ece 0x1ebc33a88d9120a 0x170a049c1230f46))) (q (q (w 0x236629387678c32 0x48c3d182c90f3e 0xb1c3d149058b5a 0x24143d34a8d8246) (w 0x24c3a487af151a 0x24160b38b2e8127 0x2a3e09182c50f45 0x2a4e02c81c90429)) (q (w 0x69a049c5cd0125 0x1e9a049c0930dd6 0x1e8a0d3c619058e 0x1e8a555c1230592) (w 0x16b42e18123034e 0x69e04985170f5e 0x145c0d389bd0e91 0x252a049c7af0126)))))) (q (q (q (q (q (w 0x16ac3dd81a78fae 0x16840d781ad0b86 0x11d41fd81230f46 0x23bc0af47d78126) (w 0x6ac29087bb124a 0x1e8c2d0815f8a2e 0x18643eb41ab8246 0x24c0d588b10f6e)) (q (w 0x2afe162879e8357 0x1e8c2e48adf8a4e 0x57c3eb4aeb8246 0x168457584530f6e) (w 0x1e9c04981230f46 0x11d40d347d78356 0x1e8c2d081af035a 0x185c3db41a78246))) (q (q (w 0x1f5c04983fb034e 0x114c50687b6834f 0x1f5e04981ab0f4e 0x16ac3eb8adf0b8d) (w 0x6ac3d381a70f76 0x170a0d3c1230f46 0x1edc29381ab8c36 0xb243d384750f3e)) (q (w 0x16843588a8d0832 0x48c3d180ad07f6 0x6bc0d685ab0f42 0x48c3d183fb0b42) (w 0x1e8604981a70e92 0x290415585e109dd 0x1ac435b86350e02 0x6a40d6841b0d76)))) (q (q (q (w 0x48c3d185a1035e 0xfec3d087bb06de 0x1d2409187a3015a 0x170a049c093034e) (w 0x48c3d185a702be 0x182c04987c50b52 0x170a0afc0930f8a 0x1f140af87af0b66)) (q (w 0x24c3e2860f0126 0x1d2422885c6834f 0x1e8c0d387a7058e 0x57c3d785b30246) (w 0x1eba0d3c0930f8a 0x24c3e2815f15fe 0xb24293879e8127 0x48c3d180930e92))) (q (q (w 0xeec2424093834e 0x1724225874882bf 0x1ecc09187a3058e 0x2a3c3cf41a78126) (w 0x10f20d3c1a70a4e 0x22ec08a44858bda 0x69c2de8a8f0f3e 0x24c3d985890b16)) (q (w 0x69e22585c6822b 0x1ecc2938a8d0e92 0x1e8c55f81150126 0xf9420f41158246) (w 0x14e41aa856f02ba 0x290415584ef05b2 0x56c35d86b70c6a 0x1d2423a836f015a))))) (q (q (q (q (w 0x112c3e287bb0f6e 0x1ebc2cd85ab088e 0x25142e185c90d06 0x6a40d682890a4e) (w 0x1ecc09187a3035e 0x4543d386190126 0x6a654e8b188247 0x2aac3a481ad8896)) (q (w 0x1e9c30c80930f66 0x24e091879f022a 0x2c6208ac5171341 0xf6c2ab41238b52) (w 0xf6e2b3856f035f 0x1d4a2f0c02706fd 0x16b4570403b8076 0x136606784d88bdb))) (q (q (w 0x2ad23a4c5bb1189 0x16e411e47538b76 0x1e7e2dd89f8847b 0x213a3d0c5bb1599) (w 0x2415247a388fe 0x1e9e2d08900854b 0x25f23d7c51f1421 0x168c49947b38b3e)) (q (w 0x1eee2dd8b068f6f 0x201a386c5b50e19 0x16d456a47c582de 0x1c4e25487128faf) (w 0x3ea052ca130149 0x1407040fb8a32 0xec426340db81b6 0x10243d040e18986)))) (q (q (q (w 0x131e2d186bc8987 0x2a6a330c5a10cc1 0x11cc1d246bd838e 0x169427647a188d2) (w 0x2332403c4e3037a 0x125406a831114c2 0x13448b484f8b66 0x233659e841a918b)) (q (w 0xfec1b7892d0829 0x245e29386829203 0xc4430588b50e1a 0x6e438484169267) (w 0x168c46f86410132 0x14843fe894109c6 0x182c31b83110a2e 0x24cc23384950fee))) (q (q (w 0x24a649489248e13 0xe9c1d880470931 0x24ce29387cb0e12 0x29044bec80909d9) (w 0x1ac435b88ed0d36 0x168c27183fb1296 0x2ab4031812c93f3 0x124408b87fb1322)) (q (w 0x1bec502861f0c72 0x28dc2a084570dea 0xf3c1c681bf0376 0x256427684e9077a) (w 0x1adc34d8a410f5e 0x1e0c3a884f3014e 0x119c49989f90ff2 0x1dbc30585dd0fe6))))))) (q (q (q (q (q (q (w 0x149c3e585170e12 0x1fdc2d1894109c6 0x18e04985210ffa 0x93431182930b05) (w 0x1bd42e5891b0c3e 0x15043f185f50bf6 0xe340df81bb0a72 0x13b427483bd079e)) (q (w 0x1a6c52087af12b2 0x1d4427986b71146 0x1ea44fc87f90f06 0x17743f987ff1002) (w 0x24c2d184e30b52 0x4b602387fa822f 0x2504031811708ee 0x1c243b7860b0fee))) (q (q (w 0x1ff429387cb0a2e 0xf2c2fd40638a42 0x1c3421182b2822f 0x1ea414a85c514fa) (w 0x149c03185a91002 0x256a031c60b0a42 0x18c31b41bb8a9e 0x39421b40638c16)) (q (w 0x170a126c38b0806 0x13e41c042938a4e 0x143222bc997004e 0x160e27184918716) (w 0x17ea31cc83f1561 0x10d2187c549061e 0xc06f443581ca 0xe2c21b40df8012)))) (q (q (q (w 0x11fc4b18414886f 0x2da37dc85b111e 0x2de049861f0c76 0x33c2dd806f0625) (w 0x187e23e8ad880df 0x150231dc8810871 0x15d427684e90466 0x3c38542338afa)) (q (w 0x15063a0800d000e 0x2d62384c2e90bcd 0x4f409f8263048a 0x130a09ec15702aa) (w 0x10fa09fc0c30e6a 0xdc21f4155807a 0x12e625c843a82af 0x1cd626a83bb09a1))) (q (q (w 0x77a3e5c09313b9 0x24c00041df8126 0x1f8e04987e28003 0x1892315c0930c55) (w 0x24c31446258126 0x19ae049866a8c53 0x188a336c0930cd9 0x24c10b46238126)) (q (w 0x220604988b8842f 0x2d3204dc0930135 0xf942b740938126 0x24ce1f388809173) (w 0x1d624adc527137d 0x1d8a4b1c44308a2 0x26fe4b181a513be 0x20a420d87ad05e1))))) (q (q (q (q (w 0x256c4eec7631066 0xf9442389bf0ae2 0x26fe135854f09aa 0x284602981e70425) (w 0x1b6434589bf0675 0x19ec33a88551146 0x181c428816b0ce6 0xc7c25886051096)) (q (w 0x207c22587568ce7 0x19ee423881e8ceb 0x19ea4dfc7a112dd 0x20a233dc4510896) (w 0x172447f8a138c16 0x211c4b1875691ff 0x21544df88ff0cf6 0x15443e587350da2))) (q (q (w 0x198c425885102d6 0x19b4163803b0ae2 0x1754303852b04a2 0x149c18f84b10c0a) (w 0x1b433982ab045a 0x15c447a82c7058a 0x8b618f84b10c0a 0xb14339c52700d9)) (q (w 0x1d8c30582928cf7 0xefa4dfc5ad08a2 0x23fc4df88291426 0xb1c425867b11ff) (w 0xc7c25882c500da 0x27741c98620937f 0x2264341841b0822 0x223c3448855058e)))) (q (q (q (w 0x212c428833b0d16 0x26fc29386050ae2 0x5ac162806d045a 0x1b32116c31f0962) (w 0x18aa1c9c15f0d26 0x27c0a5814d0056 0x53204fc0af0256 0x46c015c14b0056)) (q (w 0x57c051812b8126 0x199432586cb013e 0x135439a83d1074a 0x1a24328852b09a2) (w 0x1b204fc68f0db2 0x192c095414d858a 0x3cc0a5412b874a 0x4322863d0236))) (q (q (w 0x4aa079c03b0c4a 0x1b4426a873507a2 0x14ac36388550caa 0x1e82095c0a30166) (w 0x1b4426884d507a2 0x14ac04980f30ca2 0x2d405180b30076 0xdac1e286d281e7)) (q (w 0x8c4117873507d2 0x192c10b86930f42 0x1eb4420414b8c8e 0x13bc4ad87631066) (w 0x13542098a9f07ca 0x194442986d109a2 0x52c08d802b0ca6 0x214442380f30aa2)))))) (q (q (w 0x944135852b0a9e 0xec09580a30166 0x1d8a015c4b10c0e 0x212c01540f38d06) (w 0x18142ea85770ae2 0xc7c258816b0cc6 0x46e4b186748057 0xcec015852711fd)) (w 0xb1c01d814d013e 0x198c425860702d6 0xc7c25886050baa 0xae11682a7045a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(15,125355601207437),(21,14093749357216107241503),(29,548888),(35,1843241),(49,139101107298368),(50,62870636594536924620849285),(54,1376296),(55,68916630846258663591714948),(56,73752887527039391577047172),(70,972863841443676305),(72,10404224882845128286229),(73,15089819494550180372486),(77,168797668150216573936684183442075429158916),(82,8412728725737361965191),(91,163423802254450952530827460612),(102,1728702),(109,954862087519273109),(110,12544240880419607183380),(111,954862087519248519),(112,123160269340830),(120,14462382474972792766470),(121,127553550385176),(125,815207063730429977),(127,287233524395634517416398233620),(128,2353017034871610837689333566406681),(138,14430150761),(139,9445872497405053149372),(140,1556667),(141,119302783664152),(143,8191210155471317229725),(145,140754468659353),(150,105559559241769),(151,287233524912201906522698317844),(154,62870636581021727692275848),(156,227055929843750),(158,38884422116383384638206448489983058068),(159,972894629648474259),(164,37783211921961261162004511),(166,11274821685),(170,999917878961823879),(171,999917878961578119),(173,1531279404817883156),(210,2072792),(211,134155989606553),(212,1153040266292428953),(213,134155989688513),(214,140751918137497),(215,16040730798),(219,124804368744580),(221,1153049059767738449),(226,10773389459995748507652),(235,1031423832416747653),(236,1026915284316102788),(237,1026919682631049348),(239,262463237744544753136515039236),(241,108209708009452894366793734),(244,12752117895),(245,95668787273862),(249,1720443782971269151),(250,9445786914167115235488),(251,1153027619627049120),(252,2535603289261842429467073706270749),(253,9261364533069014925476),(254,130870057112246264401264648),(261,210018667282542),(281,901327947572963502295234478148),(285,102767107247278954608328724),(286,125906229502109),(294,188022327025683),(298,4612181467719021535264),(300,140750441799840),(303,197370525368382),(304,16040476847),(306,118761685950662),(320,8633945523490613641361),(329,17181868201),(331,9003038032051945513128),(338,14497276051),(342,1153051258790994001),(343,103366241058964),(344,287231409033704604446746714132),(347,77380587377131808972079252),(358,1153049062989807768),(363,959382182505652377),(368,14020088509750529450013),(376,1135032458745126981),(377,117268165960611931365933084),(379,454910297111822356),(381,8633927506343123763357),(383,9335106447525364908189),(390,972895727750684807),(391,1153060607593193645),(393,959366238378950809),(395,9003074083391569952837),(400,1720442134173540383),(403,8633945526239057166495),(406,972883633055670408),(412,4612122915425703477313),(427,80273342496835),(428,118760477499525),(431,125906229428372),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,12617949317),(447,116561924366468),(448,125358017388676),(449,125906229469332),(455,97868213190790),(456,13826056326),(457,20605184100368234344513846969725632540),(461,2097381),(466,15053020595190753755202),(468,923326993851793540),(469,981901280825409620),(471,932334193106534532),(474,986377388634980484),(476,129202415255684),(479,17181941992),(480,118761685827750),(481,881448370657337264750505599044),(493,1153051262549622958),(519,981902380739747986),(523,1531274456545656852),(526,20771540461079818391499963723638341652),(527,287231408959917638049996210196),(528,1153052358302605393),(531,990910679573102740),(535,102763306875732796166021140),(538,12617996332616565071891),(539,188022327492630),(555,604185167070210948325298184340),(556,126035018123768025208995866),(558,959370086871089300),(566,1876161),(573,2542568099300901199494519804879232591740412044),(578,1004421478589546630),(580,2941257),(584,1612349146718290007),(599,12986944721041146249247),(604,1013428677844287695),(605,4612122917624860639254),(608,1008928926440472731),(609,1026939476591943827),(611,454911396824776726),(617,14056855885013754445856),(620,815235655193903188),(626,1098994319703179412),(632,59155838735741777242160202555335680068),(633,12544240884268098887705),(634,7121298993149721706653),(637,2072805),(640,1062977070777794724),(643,972864940955304081),(671,1639370194458083372),(672,981897982155816976),(683,16040706222),(687,9445800446957035438268),(688,563003283292282909),(703,1720443782971244575),(705,1612349146718314583),(707,9445872506202622533789),(731,8560320698775009263749),(736,134155989688535),(744,14020088509750529458235),(749,138555311210682),(752,116561924366501),(757,113260906135695),(758,120960709206164),(759,4501442454832206561312),(760,9260702425849270878240),(765,1153060608667254972),(767,12618009843414641926169),(783,37783211944464413677051933),(784,1540284404713824326),(785,1751958533056086060),(786,1787965337157812228),(787,11400650838089163833364),(788,1823994134176776196),(789,1842008532686258180),(790,13826056329),(791,1445724207648047164),(792,15532680978203457241108),(793,1062977070778040516),(794,3547445),(795,17181769909),(796,1026940575633997924),(797,1589822351347335190),(800,12617949348),(801,3547417),(804,3318043),(806,1482927),(807,3547421),(810,3547423),(811,3252517),(812,3350821),(814,3252519),(816,4612122919272450531357),(817,210013231210558),(819,5192923326925279062997258722361504),(820,73753108942018619788140721),(821,1819512527466643500),(822,1842030525603495980),(824,3350833),(825,1908776),(827,35062427851553545898213396),(828,12148048020),(829,15636897845),(830,1099004215777730733),(831,2353026940507877405000005461770260),(832,3252537),(833,2072808),(835,9445602264933595340953),(838,2941249),(840,3547457),(844,3449161),(845,3481929),(846,968391031027835033),(848,14942340130748496445506),(849,80273342496875),(850,14610298737421724516418),(851,15385134060406556999730),(852,4058752124459726389286),(853,1026900988382969956),(854,954843394345042004),(857,1053947328648847525),(858,127558718513305),(860,77379886400860856299815057),(862,1139516820744937641),(864,210562785665106),(866,3514711),(868,864771401797632064),(871,1134987379439861884),(876,3514721),(877,12544222866020157857817),(878,972864940955279495),(880,1876184),(881,3449189),(882,108211478896881772601589798),(884,31435797944143149395132424),(886,3449191),(887,3481959),(893,126035128930346450769559629),(894,963850593599782998),(895,1153060609606852796),(896,15237560107816880586802),(897,684627416702812184),(898,1008886589873487968),(899,810728206269186100),(900,114852565098911131373150253),(901,657604719426961424),(902,77380587534779238151790760),(904,3579082729299630407712),(905,29319661219447289413885974),(909,3137889),(910,1855536379099578448),(918,623995531359193124633513787540),(919,12986944724889839869981),(922,1585320401457225760),(932,990910129817165977),(937,8117535783463230546077),(938,1585320401322639377),(947,16376463553),(948,1098984424098521116),(949,1477256001303920708),(953,810733703222796349),(961,140751918243993),(962,711649014467035166),(963,8302025742199402438809),(967,163),(975,8117540287063797440645),(977,1878069770868924493),(979,1711436584387518493),(981,950352440980553860),(982,15369691289),(983,12101519022650443505689),(985,15385147558010427047996),(987,126034501659974905484714052),(989,70730019575680607756501149),(991,1720443784515035223),(993,1139539361538523296),(994,35062427820024499074736153),(997,4095582550115855319084),(998,8633945523490613698722),(999,126035128867289459990429732),(1003,633901773896631307477961785506),(1009,262468981064678267941168398340),(1018,9445872506202152771741),(1027,13134550210372348321833),(1028,886464203882918355147369553957),(1029,31435650392705808942235656),(1031,1032498818955718821412696924228),(1033,17181630677),(1035,12986944727088862855199),(1036,1724931989905834016),(1038,436899197338763296),(1059,188022797295698),(1060,1556661),(1061,210015110283326),(1062,1540282755446382614),(1063,1153060607123431581),(1064,210013029818430),(1065,3416421),(1066,3383639),(1067,1544791851490902024),(1068,3468379736411123925000),(1069,3416445),(1070,972875386315767943),(1071,13023964333070359560284),(1072,309521886338974382107604516896),(1073,37783433323428041827393568),(1074,3383679),(1075,3137917),(1076,77380587633871626241056925),(1077,37783211921961260960677919),(1078,194071185047614),(1079,1067452076055625780),(1080,9297884160865784561694),(1081,1013428674085724296),(1082,1612349146718314566),(1083,1535780805086453830),(1084,2810197),(1085,28413151353713249686683668),(1086,869283249036984350),(1087,118761685328007),(1088,262470492037476332793191841836),(1089,1724931989905735712),(1090,12654988898856275050516),(1091,140753059455189),(1092,2941271),(1093,107598678058756989319151652),(1094,36876296250370649554993214),(1095,3416405),(1096,2892117),(1097,3726665691837676298322),(1098,12654903335411828523040),(1099,29319919527919614859722784),(1101,210015110414430),(1102,16980386008),(1103,3449173),(1104,1032473428562000832011971362869),(1105,3514709),(1106,210015110414398),(1107,6863004042621361627236),(1108,689132662241525788),(1109,5940558740998611959838),(1110,4612172460519766794272),(1111,12953469087),(1112,127558449897625),(1113,16442687540),(1114,1153060608197492924),(1115,309521886338924840860489351197),(1116,1153051262549622865),(1117,11946762375),(1118,1098981675319402643),(1119,1458239),(1120,9445872513898734166197),(1121,127557846098118),(1122,83572547723273),(1123,12752068743),(1124,720662262310920328),(1125,1556627),(1126,69292905601646413493401385903942180901),(1127,118761685926095),(1128,12953493663),(1129,7969709598505209856136),(1130,2007206),(1131,134153036538004),(1132,16376144041),(1133,2924885),(1134,123708011389076),(1135,139100368904340),(1136,12752117929),(1137,1458215),(1138,9297843613625530097688),(1139,6641553030194527731764),(1140,725165861937872926),(1141,1153060607593250925),(1142,3383655),(1143,2941285),(1144,1585320401255530525),(1145,1728678),(1146,210013029646387),(1147,9445872513899808129203),(1148,1153027620230996128),(1149,9445872482559699689625),(1150,3121509),(1152,287233524912174886024647409672),(1153,1711436585662906428),(1154,12986944727638752878617),(1155,37783433390988083551780924),(1156,1540284404713799750),(1157,711652310518341665),(1158,3449175),(1159,4501397412237050896406),(1160,31435650401719606072344584),(1161,31435650392705809076453384),(1162,31435650401713008331194376),(1163,2072745),(1164,11946811551),(1165,9335106447525834768546),(1166,14020592917858611003452),(1167,16980312257),(1168,309521886338924840862301519904),(1169,309521886338924839761984585760),(1170,196819360079910),(1171,1008928925903593630),(1172,187473511243814),(1173,287231408959926647998969856068),(1174,1535784652907249672),(1175,14899929301),(1176,1585320401255964704),(1177,2150175605558518084890695901233196),(1178,9003065049799741137044),(1179,3121495),(1180,1053940730773733538),(1181,139100368904325),(1182,188022327074841),(1183,9445786914165840150685),(1184,1026926273861558336),(1185,1544788004811014176),(1186,140753059373269),(1187,3514697),(1188,77379886400854259230040221),(1189,1531279404817883218),(1190,810733700538114069),(1191,3121493),(1192,940937193163764738970586939412),(1193,633897239908289932247833346192),(1194,1153052362330144849),(1195,17181769957),(1196,12101519014403300991001),(1198,14020376745076497219676),(1199,117658348167263),(1200,1026919676791791668),(1202,134153036538020),(1203,810727104274112564),(1204,9003029036947587162290),(1205,141299324289076),(1206,210022761488506),(1207,287231409033736142290602426388),(1208,98967321321497),(1209,37783433354950489835978772),(1210,15200680126069894455316),(1211,8633945525140149616802),(1212,1098984424098472084),(1213,9445872510600199241915),(1214,59490174161317613764472260524755157033),(1215,31435650392705809076748320),(1216,287231408701640696420439924756),(1217,2924873),(1218,116009752346758),(1219,1098977826827509908),(1220,1008928926910234782),(1221,761195758468890769),(1222,71333560125763489279221905),(1223,287233524321834030322677874696),(1224,864776896871931929),(1225,12544348966810663755796),(1226,102762974748764479068676164),(1227,9002984002601856114836),(1228,12986944728738600034329),(1229,129205501501465),(1230,1855536379099578400),(1231,1026918033095172228),(1232,15571017941),(1233,2007230),(1234,118761685925983),(1235,29319919505397767626555414),(1236,5111771402567281864138860839272596),(1237,1126034062429560979),(1238,7748434239113395339411),(1239,117108659953811),(1240,954848893111279751),(1241,29319661241974635949989917),(1242,3579060210201176481821),(1243,954868685393788981),(1244,9297861642867715055701),(1245,13356122247),(1246,15571001497),(1248,972864940955279496),(1249,972864941223780500),(1250,37783433305411991298629661),(1251,122060287959253),(1252,1724926491542208543),(1253,1855540226450571332),(1254,15571026101),(1255,623995531359238162279860240532),(1256,2535603292888472296343974051029009),(1257,127558449799321),(1258,77379886400860856299806865),(1259,1720442133703827487),(1260,309521886338902317915691253780),(1261,4612235505416387600413),(1263,14295572633),(1264,77379886400857008009109649),(1265,633896029395843134206034288785),(1266,849258302747764551326900977717),(1267,761196308224704647),(1268,6896653167013176940455133813817412),(1269,1482918),(1270,1607842246274088968),(1271,12987070831177568526368),(1272,102763306875727298473205780),(1273,7084274891259944075280),(1274,17181638837),(1275,12986944728738600329247),(1276,31435797966662248050491433),(1277,15200788170675012681736),(1278,309521886338870791067555569684),(1279,37783211890433314655543316),(1280,4612068869480053448724),(1281,62870636662092569238446216),(1282,981897982156210240),(1283,103366241173652),(1284,17181712597),(1285,15101239489),(1286,563003285574426689),(1287,1914087020935282696),(1288,1044931881915850887),(1289,141301472264276),(1290,13171538285660035973180),(1291,118761685827731),(1292,107606942200102011332231188),(1293,435807185773826451725500874887),(1294,188574633541694),(1295,4612068869479717904409),(1296,35062317171089103640510484),(1297,869298644079460476),(1298,1076455979057537158),(1299,12987070831176964505632),(1300,16376406229),(1301,8633945525139679756445),(1302,66497856833789775383339156),(1303,1711506404651393084),(1304,1153051260939010159),(1305,972869339471618183),(1306,3579060210201981886493),(1308,37480722203628425615786033),(1309,73752444805181622010978437),(1310,15571099864),(1311,15571099801),(1312,3481957),(1313,107598678058756990325923876),(1314,118757994471557),(1315,77379886400854259230048413),(1316,8302007727800557535380),(1317,9335106449725394895010),(1318,103065538357668497993728060),(1319,1556519),(1320,103065206253218178899132484),(1321,73752924623199418436657316),(1322,77379886400860856299815071),(1323,841868142127126952721036771348),(1324,15571132632),(1325,9445602264932722991264),(1326,13134604256868827963428),(1327,14020088509750529499195),(1328,1130537659506532500),(1329,1612345847780139015),(1330,12101532530699741241361),(1331,139101174407316),(1332,14295769241),(1333,9334917296341484306460),(1334,13134604257418583777348),(1335,123708011618457),(1336,1873557925105778726),(1337,1026926280304820382),(1338,9335183033458511675554),(1339,1612349146718314534),(1340,1359935),(1341,4612077878328575647773),(1343,17181868261),(1344,15975173135897138167840),(1345,14130498728526183006240),(1346,122057536045215),(1347,119687567288490562035482690),(1348,9003065055848330182804),(1349,15100977305),(1352,6494006103054195196039),(1353,8560081978854747611269),(1354,16376406231),(1355,12544348966810663952413),(1356,562997787881807901),(1357,139101174407332),(1358,134704671678632),(1360,25636462686),(1361,134702322122836),(1362,1612345847981465607),(1363,484604630923350162772048779752244475830340),(1364,12101532530699875459097),(1366,12101532540045589946385),(1367,1585320401322639391),(1369,76170185763930494244798588),(1371,210019539697758),(1372,118761685827679),(1373,13134604256868827963460),(1374,12986944728738600050713),(1376,269902968788186869195566759980),(1377,981902380337037398),(1378,12544308438262912557124),(1379,12101532542244747280389),(1380,117110941851805),(1381,1153027619290603581),(1383,4612122919274463871008),(1384,1134993975838253151),(1385,1026924081281597608),(1387,37783211944483109401493536),(1388,37783211944482007742152735),(1389,14942340134597927993410),(1390,14610298741271156064322),(1393,194076621119582),(1394,12987070831177568092189),(1395,1053948428160475298),(1396,134153036538019),(1398,37480722203628425615786021),(1399,122060220809287),(1400,122060489294039),(1401,959366236432547868),(1402,1153027620096704657),(1403,1589821251701473300),(1404,1868003),(1405,13023923784178958221332),(1406,287231409033736142291944603668),(1407,16980287641),(1408,17181638825),(1409,15101264041),(1410,4501501003276764282912),(1412,4058720597062372016160),(1413,13134644787616005505101),(1414,1612345847780614223),(1415,7674638256168252850309),(1416,104465551450281),(1417,12544240884268098854917),(1418,114852565098911132446892085),(1419,138555311210687),(1420,140753864679577),(1421,139100368904345),(1422,15571026113),(1423,1585320401456799761),(1424,515044718053547161499015979150),(1425,188024743510103),(1426,972894631594852500),(1428,990910129816969369),(1429,3837359664329566453768),(1430,16980385945),(1432,1360019),(1433,972877036053045401),(1434,29319919527919614859411478),(1435,1139540462862344380),(1436,140753864663193),(1437,17181614233),(1438,1032478869281591418403330236437),(1439,3579091736498885230624),(1440,3579091736498884837393),(1441,13826056359),(1442,14966907047),(1443,118761685926055),(1444,118761685762215),(1445,1139540462862344349),(1447,13826056370),(1448,8228220739408004063368),(1450,126035128903314407644758076),(1451,981897982155882520),(1453,114852565098911131373051949),(1454,1585320401456848913),(1455,1031423832416788613),(1456,454915245249708054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2654837,get4 s2654837 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2654837 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e41681bd0fa5 0x11d41b78a3909d1 0x93c492412b902e 0x1be43ac826f0a7e) (w 0x1a8411889a10ce2 0x11ac2f28757074a 0x3cc2d085cd08ea 0x135439a8b5d07ce)) (q (w 0x216c3af803b0962 0x1b6439086ed0e3e 0x19ec162833b0e46 0xac3928691058e) (w 0x1b64268816b063e 0x12c40b5802b0e46 0x1d0c0c888c88297 0x1b3c23b83eb0f02))) (q (q (w 0x79c4de86831052 0x4aa0afc26b0426 0x169c1f3851909c6 0x74434188291082) (w 0xec429821502be 0x26f438f82c709a2 0x1c8c36c84d50e6a 0x53433d814b0962)) (q (w 0x1c94348833b04d6 0x4ae0b5831f0056 0x1a0c0afc3eb0e85 0x1b6426a812b00b6) (w 0x19ec0a584b10e46 0x4ae0b5802b029a 0x84c04483e30bd5 0x1cdc2b4805b0322)))) (q (q (q (w 0x17943ba853907d6 0x16842e689c508ea 0x134426a83e50256 0x1b6419d826b029a) (w 0x12c438f885b0e46 0x19ec0a589bd028a 0xc7c01587250d22 0x155c2b4402b82d6)) (q (w 0x90c11b85688257 0x85e223889c8297 0x25ba116c52514b1 0x2284375422f8952) (w 0x4be271812e849f 0x3c003800d0e09 0x18ac1d242519072 0x125c2468b56878b))) (q (q (w 0xf9c1c3839c87a3 0x15de0ba8ae489df 0x45a2f5c40d0875 0x6c10741178792) (w 0x164447b43c98426 0x92412381428c7b 0x19164f684e88493 0x2da078c00101e1)) (q (w 0x79449c4647811e 0xf12325c2c1057a 0x11d44fb465186d6 0x199602388388ca7) (w 0xeb427e85e109fd 0x2112338c5350a62 0x14c423384750bf6 0x19ee280883e8ceb))))) (q (q (q (q (w 0x1f6a344c0cf0219 0x16d42fb46658cca 0x1882345c5310a6e 0x9441c584a9143a) (w 0xeb42288453104e 0x211418c83b70766 0x20c41a1833d0d16 0xd0c4fa468b8896)) (q (w 0x8340f5468b8d16 0x162c08882bf006a 0xd0411185c90b8a 0x16a42fb420d8686) (w 0x1a4e3e586028d1f 0xeb4299828d12a5 0x114c365c5310766 0x2402366c20d0686))) (q (q (w 0x18e42d3867507d6 0x209c12888310096 0x1144229844b0a42 0xa3414485410fb6) (w 0xd0c1db83b3075a 0x83434587ef067a 0x1a3a106c6cd0a2e 0x1fba31cc5310a6e)) (q (w 0x139c10f8ad30592 0x8345ab82890fb6 0xcf41d683b3076e 0x19c62268670841b) (w 0x14842b285c907ee 0x83441f85ab051a 0xecc1d685330686 0x19c4365420d8a62)))) (q (q (q (w 0x18642d585210b92 0xf40f54343907e 0x112c06682c1087a 0x1f6c11182c90ec2) (w 0x33442487ee819b 0xedc1d983ad1586 0x288c31c40cd841a 0x2122338c223108a)) (q (w 0x12c0fe4675841a 0xa3449285410de6 0xedc1d983ad04d6 0x3343ed83430a36) (w 0x6f410682c103ba 0xd0c3ed86750fde 0x941bf40cd8512 0x14dc2d485f4804b))) (q (q (w 0x31408441fd8a62 0xd0e023806c841b 0x20e430b83f50ac9 0xda41b7867a8acb) (w 0x2e41b146758a62 0x42e0c8810b018a 0x13fa037c29500dd 0x89c111883f114e)) (q (w 0x10ea33dc5350a62 0x16e433d468b91e6 0x1a0c422468f907e 0x209c418838b0672) (w 0x33440089bd0896 0x1b364f587ee8d97 0x20043658761058e 0x3ec34746f3819a)))))) (q (q (q (q (q (w 0x1d8441882c70fde 0x11342298447104e 0x33440086f31072 0x16bc16387ee8d1f) (w 0x7f60fe88448de7 0x1a3c3d0c8d50b8d 0x205e16387608d1f 0x1b2c44cc2cb0ec1)) (q (w 0x1e8406687db1002 0x14c429985650d1e 0x33410f868f051e 0xdbc403428f8446) (w 0x1a3e1c586e48acb 0x7f6233847503f9 0x1b32365c0b91315 0x1b360668801029a))) (q (q (w 0xb2c3f787830ec1 0x1b32372c7db029a 0x7aa147c28f0a4e 0x992102c035040a) (w 0x1a3a366c1eb007a 0x13fa347c85511da 0x14d4298820703fe 0x245c18a47a1851e)) (q (w 0x166404a83b901a2 0x87c14a86410cf2 0x33429a82270a6e 0x79c14785af03fe) (w 0xa2c3a0489d851e 0x2004229883902fa 0x88c1028111019a 0xcca450c15d051e)))) (q (q (q (w 0x16244d1843b02a2 0x89c22585c70222 0x81c1118205019a 0x1a344924227851e) (w 0x9ac4d183190676 0x89c41888a103ba 0x2114173822d107e 0xa3c10385c70b52)) (q (w 0x334400889d0fde 0x2494271824e8d1b 0x1e8441f851906de 0x20c41fd868d0b7a) (w 0x7744de8827044e 0x22743f7828f040e 0xe2c33a892a844f 0x20c42d381fd07f6))) (q (q (w 0x11442258839104e 0x81c11385c908a6 0x22743f7828f03fe 0x1fbc0668801102e) (w 0x20040a681ff913a 0x14744fc4207819a 0x3343728800844f 0x14dc14a8599081e)) (q (w 0x81c3f785af0a6a 0x88c0ff81eb0012 0x19d620883b7051e 0x158c2e3844b1131) (w 0xa542cc840f0cea 0x104410387ef0b5e 0x200429a83b70a6e 0x7ac00480cd0fb6))))) (q (q (q (q (w 0x81e147822303fe 0x209c2b189bd1131 0x20040ff87db040e 0x110c366428f819a) (w 0x14d659d8760881f 0x81c413828f0596 0x7fc06687db1002 0x14c42998567019b)) (q (w 0x7fa103c61903ff 0x2834413428f8c16 0xa3c4228801137a 0x69e0d38831040e) (w 0x10ec41845638b5e 0xc64302849f0952 0x69c2c485bd1346 0x11d4481870f10ca))) (q (q (w 0x168417389bd104e 0x7fc2e685630fde 0xa3c42282071002 0x69c30b8838834f) (w 0x18a432f41a783fe 0x23b407281ff83c6 0x269c0208045009a 0xe2c28c8b2b0da2)) (q (w 0x12a41f284d509c6 0x20e4418817b0ad2 0x14c4299844d1342 0x81c40080cd102a) (w 0x1a4a2b1c1a70ec2 0x240c3848337103a 0x216c3d1886514be 0xf9426b86d30da2)))) (q (q (q (w 0x14cc0bd84750ad2 0x173406688150a62 0xcde422859d1002 0x20e422380fb1061) (w 0x19ec2b18827066e 0xb2c16387db0fde 0xa3c10388010b8e 0x200437981a70ec2)) (q (w 0x3ee0d38761040e 0x10920d3c535104d 0x21dc4a542078702 0x209c1c581fd07f6) (w 0xa3e58c8b3b1062 0x5bc1aa83030efd 0x24f219bc0cd02ba 0x124229ac721121a))) (q (q (w 0x243437688470afa 0x124625487bf0e42 0x12641648a690ec1 0x18e42fa830b0fde) (w 0x14dc42286710b52 0x186429883b7075a 0x3ec29383430fb6 0x159447e85e68933)) (q (w 0x16bc41387ef03fa 0x1f6c28b828f1676 0xb64290883f0b3a 0x15ac1fb819b06aa) (w 0xeb41d985310a66 0x20e42e68619019a 0x126407d85270686 0x1e6c30f877e851f))))))) (q (q (q (q (q (q (w 0x2b4c19582d90606 0xb243f783371092 0x12642ce828f0ec2 0x1f6c1a1883f1072) (w 0x87c29386190a42 0xdbc07f428f81f6 0x10fc01e898481ff 0xe7219bc68b0876)) (q (w 0x126a1fbc4e91306 0x12662128b250192 0x126e07d85270fb5 0x1a643108aa9034d) (w 0x145c36886d510aa 0x69a29bc49b01f6 0x1354266817b03fa 0xa3c40084a90a6e))) (q (q (w 0x14c4299856b07ca 0x1994418838b019a 0x2004372849b03da 0x33624d81ed051e) (w 0xb641738ad30fdd 0x7b41478801043e 0x211407d85210936 0xe020d3c0cd0c16)) (q (w 0x1dfc064842706b2 0x16fc1d6846708fa 0xb2c3b08339104e 0x20e430588450716) (w 0x126c29080cd0c2e 0x7f607d828f1002 0x5d43bf80c90219 0x1d840fe892102ba)))) (q (q (q (w 0xce441381a70596 0xa3c400838b0952 0x185c41c85bf0936 0x182c422859d0b9a) (w 0x3ec290883f019a 0x126c147899a834f 0x4440bf877e83fb 0x1b641c880370aee)) (q (w 0x13143028723087a 0x103c4978a79093e 0xedc1d98223080a 0x126c0f6828f1002) (w 0x3ec30b88390b7e 0x33430588450b9a 0x7f43b081a71062 0x1b4c40787ee843f))) (q (q (w 0x248426882d905ce 0x2d3a111c4750b3a 0x127c21d843f0b2e 0x29141dc43598766) (w 0x1d043cd86dd054a 0x20040ae817d02d6 0x20e407d85bf051e 0x69c41880cd0c2e)) (q (w 0x88a0fec1fd0ec2 0x145c10f882706de 0x1734290883f1002 0x20c41ac860b108a) (w 0x16fc30b8839034e 0x7f414780fb019a 0x3ee4a7894a819b 0x13a20d3c2310a7d))))) (q (q (q (q (w 0x18020e2c4ed038a 0x2b120fec4ad0aa2 0x1bd210fc36f08de 0xddc27642238c46) (w 0x1341d14231837e 0xd662018624851f 0x39607280eb0c55 0x135a1c0c47d1331)) (q (w 0xc6c33543ad88e6 0xcac1a943b3863a 0xee61fd86fa876f 0x211a207c3f50ad5) (w 0x164106449b90a2 0x94c12b850e841b 0x14c600e837e84a7 0x26b2299c36f1115))) (q (q (w 0x11144e34537853a 0x34405f86aa8ac7 0xdd41e184148b7f 0xf0e29e85e486eb) (w 0x1e522f2c30514d5 0x21022fac1830332 0xee41d2461f94ce 0x18e625984b50b9a)) (q (w 0xf0a332c8651541 0x33453a43c385d2 0x19d655b82bc8ce3 0x6cc114467b8b96) (w 0xaf415f83250652 0x12041e2468d819a 0xe921e2c0b108e2 0x1754190447186d6)))) (q (q (q (w 0x3343de87c28643 0x175416886048903 0x11c623884148bab 0x1d92240c4810ff9) (w 0x2841e246938316 0x8a60668228878b 0x24d2193c0cd064d 0x3344a446cd819a)) (q (w 0xbfe06682fe8dcb 0x25da17dc0cd05f5 0x33451546f3819a 0x1c260668a468deb) (w 0x29523a0c0cd13c5 0x3340fa4761819a 0x1ace06686b283eb 0x292a3bfc0cd13a9))) (q (q (w 0x33448d479b819a 0x1f6e0668a888f43 0x199a003c0cd000d 0x33435c4667819a) (w 0xa0606682808d73 0x3a006c0cd0019 0x3343eb400f819a 0x1eee06687ba8faf)) (q (w 0x2b9a3f7c0cd13c1 0x3343e14801819a 0x2056066893e8f87 0x1f32334c0cd0cd1) (w 0x33409e47cd819a 0x336066864a827b 0x23e01d808f01e1 0x3c60c9819d0ef1)))))) (q (q (q (q (q (w 0x1c1a325c9790ef1 0x188c1794817800e 0x20ec53387e885e7 0x209e57486668c47) (w 0x1ca2418c00f0d9d 0x20e64f9818d0306 0x10da41fc289076d 0x3440b484590f2)) (q (w 0x151427f4817801e 0x3c243bc5230396 0x140243cc8e70166 0x148e29181cb0a8a) (w 0xd541a783250f99 0x222e27184ea8f9b 0x20c244cca6303c5 0x1fa2418c007001a))) (q (q (w 0xad244ec75b015a 0x13b2450c1b50362 0x2cc3a748a789c6 0x1de2464c94d0e8a) (w 0x1c12349c8e90d26 0x8a2062c0b9018a 0x1dba473c27304fe 0x2592479c19d032a)) (q (w 0x8a247bc5b9039e 0x13d247fc331065e 0x2d404744f584f6 0x246e0e389649203) (w 0x1c007800d0021 0x4f608e813c9257 0x1d1405f80d10e05 0x11662e78458926b)))) (q (q (q (w 0x8a21d1c3e50745 0xf3c1d245cf864a 0x1354498873501ca 0xd6c25480f70156) (w 0xd6e29c84ea81ef 0xf3e0f283310581 0x24c63d088ff11c1 0x16d41828a611181)) (q (w 0xf1431584709183 0x812050c0b10142 0xb041a5810903ca 0x9ec19340b18656) (w 0x173a102c68706aa 0xdc4328434b8652 0x235c4c3893086e3 0xa543dc83c58b6a))) (q (q (w 0x1d2c1e2876288e3 0x237c3bd43c5852a 0xf143a345cf9082 0x18ae47f82c0878b) (w 0x214c44784e306e9 0x2cc349810886eb 0x187440a46518132 0x23fc08f82288d0f)) (q (w 0x23e2349c523023f 0x200a47cc32b0c3a 0x10ca308c61d0c22 0x20fa42bc38b10ae) (w 0x132c3ce88710c22 0xa24309834c8c23 0x197632e86a4907f 0x143a1a8c80106a1))))) (q (q (q (q (w 0x297441e487183ba 0x1bd2498c1b9039e 0x1f34384893984e2 0x29324a4c193127f) (w 0x253654b848305de 0x254e0ca84530219 0x1cb20c5c18b0219 0x274c33c8203052a)) (q (w 0x114c0c587890b5e 0x1e920c5c5dd066a 0x62a101c1b10cf2 0x16bc366472d92a6) (w 0x1cb43f4879512b7 0x23fc588472d8406 0x16bc159898705f6 0x23fc4244963852a))) (q (q (w 0x2a1417d82af038e 0x10dc444892492df 0x16ac30b85c292ef 0x25dc3f549798a4a) (w 0x18e434b497792f2 0x3e40728371073e 0xe2c4bb80f981d6 0x1f8425a84b307f6)) (q (w 0xdc60ee80ab013a 0x12dc396874f057e 0x127c0c2896f0952 0x180a31cc0990406) (w 0x1b1435387230a16 0x3e44bb84370d7e 0xfec16083190716 0x1f842e684b50966)))) (q (q (q (w 0xa441b880ab013a 0x6144b7874f0c72 0x12a425b872d0406 0x1f6a07cc099093e) (w 0x80c3c483718b5e 0x3e44ad88c8896b 0x1cb419a8203096a 0x3e604c84a9096e)) (q (w 0x1d6c4b180a70ef1 0x1cb407c87e90f2a 0x12dc25480990406 0x12d648b87f081f3) (w 0x616101818512de 0x142e3c488df0f39 0x1fa4238c4711075 0x256a0c2c50b030a))) (q (q (w 0x2cb43f8450b8132 0x29c1e246399192 0x142c3ce8765165a 0xf1604c82030c72) (w 0xf143f484710f29 0x12a425b80f9030a 0x20ea07cc49f0132 0x1d6a0c2c7810e5e)) (q (w 0xdc21e2c779014e 0xdc619a80990406 0x19ac4bb80eb0c51 0x334160822b03ba) (w 0x1f8418c831d0636 0x3ac360884a81d7 0x254c3a7809d0156 0x3e404c820307f6)))))))) (q (q (q (q (q (q (q (w 0x2761b884b506e2 0x1b6442680f70865 0x12d2075c3fb0d8a 0xdc404e87e9141a) (w 0x18e453d818a813b 0x3de464876d0132 0x1db407b8a350fd1 0x2761fd8371013a)) (q (w 0x3de3b280a70e8d 0xa5415983030fb5 0x261c34687da81f3 0x80c2d7818b852a) (w 0x24e43e643718132 0x17d430d832b06a6 0x12a425b87e90f12 0x9ec30c870888e3))) (q (q (w 0x164383829d0d1a 0x142e0c989e70212 0x17d60cc861b127d 0xb4412b823505e5) (w 0x212c44d85e70bc6 0x247a179c5cd08ea 0xbcc3f8863988aa 0x1fa407587170e46)) (q (w 0x11c4285874f0bea 0x2642188411024e 0x23743f440eb8fbe 0xb644e8450b8952) (w 0x262c0c480b10e62 0x223c22c80a08163 0x1b4c0948031070e 0x13444908897166a)))) (q (q (q (w 0x1734058878902c6 0xfec23b87e10132 0x142c46e87e9096a 0x1f7c075876d1192) (w 0x27404c820306e2 0x23fc17d891a813b 0x11dc57d40a18662 0x27f2058c3fb0e5e)) (q (w 0x8ba075c5cd05d6 0x25a2094c17b08ea 0x34419987ab036e 0x79c0c580a1017e) (w 0x212432682bf0366 0x2862d78335052a 0x3ac1288b2d1061 0xed41d483af0162))) (q (q (w 0xfec06580bb0022 0x94630b8292845f 0x3ac3a281290ef2 0x94441d40eb87f6) (w 0x3ae07587810162 0x2be404a86710b31 0x190447b80d9038e 0x8bc07587a106ce)) (q (w 0xc640d981e70316 0x1044424864d057e 0x2842d78295013a 0xacc3d089ce8143) (w 0x4a60e3834a81d7 0x3e62d7820301f1 0x1b22117c7690f51 0xbec0f386410252))))) (q (q (q (q (w 0x8bc424864d057e 0x16bc07c80bf01a2 0x3e60508295024e 0xc04379834b11c1) (w 0x1e844ff88028253 0x8a2117c3fb05b2 0x71c57c809512d2 0xd9c32088f70d92)) (q (w 0x16bc3b780eb045e 0x79c0d9864d1092 0x190204ac295057e 0x254094868d038e) (w 0x28407c82bf0366 0x279a04ac09d052a 0x9443f440a182fe 0x2354075c38b0672))) (q (q (w 0x12dc36040f9812a 0x27240f9422f83e6 0x245c07c87f08667 0x24a452b40f9812a) (w 0x3aa1b8c5ab0fd6 0x2741b884b5012a 0x3ae04a80f903ba 0x228c432871705e5)) (q (w 0x12d423a84190d62 0x49c2fa84710fd2 0x3e63ef87a507f6 0x149c1a6896d0acd) (w 0x25ac2f382d90512 0x25cc43287170a72 0x264c2e686b11146 0x23643ef88b30906)))) (q (q (q (w 0x3e43b687df07f6 0x25604e809501d6 0x16fa04ec3830b9d 0x6cc0f382fb11ee) (w 0x49c04e864d057e 0x9440c2409d852a 0x1bc436c85270d06 0xafc0ee838b0a26)) (q (w 0xa542b9859b013a 0x210204ec59f0b46 0x1e8440140eb922e 0x6cc07588f70252) (w 0xa5404e864d057e 0x167c25a859f0b46 0x5f43aa4095812a 0x3ae2aa856a813b))) (q (q (w 0x3e61fd88451295 0x8a20c2c0511435 0x3ec2f342f38a96 0x16402986ce81f7) (w 0x31c17d82ae86e3 0x13c446d89e88707 0x168c33f43878b46 0x13c6444858288e3)) (q (w 0x160c1ce854f12a9 0x9f40c2450b8716 0x9f60b38b34830b 0x9f22aaca510829) (w 0x2a9c20a427d8956 0xc2c3ef45738b46 0x114c2e245bf8eda 0x19c62298b028b9f)))))) (q (q (q (q (q (w 0x138c28585390aa9 0x1a6c35888ed06de 0x15561fd894b0d6e 0x131c35f888f1199) (w 0xdbc2d383fb086e 0xa8427644c789c6 0x223c42986a70836 0x24c09742a18b4e)) (q (w 0x77410883a50372 0x2494531803f161a 0x1a5c375839f073a 0x138c263838b0542) (w 0xdbc04a85a707f6 0x19fe23f846f0127 0x3941d246a781f6 0x1cb616387628d83))) (q (q (w 0x47a397c2c70129 0x33208fc27304fe 0x24dc426427391fe 0x1da623a84a91206) (w 0x1da441a85cd098d 0x19fa3e6c5a705ce 0x173407d80f50076 0xb9c2d383fb106a)) (q (w 0x2404318467f812a 0xac48180310e2a 0xb9c2d383fb0672 0x1f3433f863188ea) (w 0x19fe29380f5012a 0x19fa318c6310ed1 0x12ac4fb467f8c2e 0x185c397875a8ed3)))) (q (q (q (w 0x169c318467f8cfe 0x1cbe163863185ce 0x211a33fc67f012a 0x138c1fd836f13ca) (w 0x211a3e6c4a91082 0x26ec1b144f189e2 0x224e1fd88929113 0x185c41d87cd0129)) (q (w 0x2214423467f8cfe 0x1c12442c3fb06de 0x23a4050813d041a 0x1ee424f84b70f2a) (w 0x1c8c0f986508143 0x10cc42b86c5007e 0xfec23384130142 0x1a4a09ec0990716))) (q (q (w 0x105424f8369150a 0x23a442a889f0866 0x52438787150f2a 0x5263dc83fb1206) (w 0x23a4062811f1421 0x127c25b80a10f2a 0x148c06640a18f72 0x106c30283690632)) (q (w 0x1afc362888f0e46 0x119c09e80a10866 0x276c1c587790292 0x149417385a707f6) (w 0x104422a85cd0f72 0x16ac29285c70862 0x1cbc30b867f012a 0xfc42b40a1812a))))) (q (q (q (q (w 0x148c0e58369042a 0xb8c3e540c584fe 0x5ac01583210e6a 0xc643ce86630c0e) (w 0x1c8c06280cd04e6 0x242442a86c50da2 0x1f1c41d85250952 0x2541fd838b1036)) (q (w 0x28605086170cfe 0x28430b86190ff5 0x47e1778a1e818b 0x4f619584f504e5) (w 0x95c0a4c2230a7d 0x1efc425836f05be 0x10542f385e316b6 0x223c42d83b90e46))) (q (q (w 0xfec42686bf0d8a 0x12a42e684750b4e 0x21541f5871c8447 0x262c01887330c42) (w 0x1d4425480991202 0xe2c33b43b9828a 0xee623a85a70772 0x104e56c814710d5)) (q (w 0x1b4c425814709a1 0x1064358888f10ca 0x154c3358629016a 0x104c16f82ed0922) (w 0xee43c580ed01de 0x1fcc04a85a707f6 0x25411184a908ea 0xf9413f8568816b)))) (q (q (q (w 0x1efc26682730a9e 0x3a443286d30f16 0x2884358888f0a72 0x2d4056841912e6) (w 0xfec29385cd0952 0x11d43d480950b4e 0x186406280a11006 0x2d60c1813c8143)) (q (w 0x131c07c85df09d1 0x214c2d384e306de 0x3161fd84370d7e 0x108209ec189076d) (w 0x1efc2f184cd0a9e 0x1a9a0a3c5cd0952 0x1d7417382238b9a 0x169c1fd803b0ea2))) (q (q (w 0x24c3fe43b9812a 0xee404a82c70fe6 0xa4c2d58b0308a6 0x11fc2e685270142) (w 0x15543fe409388de 0xb1c14985ab0a4e 0xee404a85a70126 0xa4c2d58b0308a6)) (q (w 0x11c2049c5270142 0xa4e271850b0a72 0x200c04a86710e59 0x14944ab40938126) (w 0x104e10482be8773 0xec2d383fb0445 0x88e293809505ce 0x25411186311069))))))) (q (q (q (q (q (q (w 0x1972111c0a10772 0x129c25088991616 0x224c4768a410843 0x1adc06284e30716) (w 0x1ff423a894b0d62 0xfec01d82230ff6 0xee4049809503da 0x149c16642238142)) (q (w 0x28411180f50862 0x1f3441d42238126 0x25405083b90126 0x162c20940938446) (w 0x114c0ce85c50222 0x149c2aa42239162 0x17d43a284138906 0x88e2d382230e96))) (q (q (w 0x1ee4078893f0ef1 0x169c111875b0826 0x104e49c86e48447 0x44404c803f131d) (w 0x676229819d11ba 0x24c05082230129 0x51e14481468447 0x10ce0c986f506a9)) (q (w 0x224a238c5391171 0x138c1c580c50842 0x1ac4476809503da 0xfec4a586b71482) (w 0x316111803b08ea 0x88e0d881b3041d 0x1ac447685270525 0xdbc20d86b70d36)))) (q (q (q (w 0x28405685a707f6 0x155a062c095018a 0x159c2b7826107de 0x20d4338875c8527) (w 0x25243bd43ef8772 0x211c35f888f152e 0x1d7409e87970956 0x149c11183fb0772)) (q (w 0x28404a83ef0512 0x1dea09ec0c50126 0x1ef41fd85f5023e 0x24c05083b9106a) (w 0x31604a813d018a 0x1b4c3588865028d 0x10644518717111e 0x169c1fd80ad08ea))) (q (q (w 0x28404a813d018a 0xe2c0ce40c58126 0xfec458852505e2 0x26d44a48780823f) (w 0x47c41d87c70716 0x28404a85a70ec6 0x184208fc0c50126 0x1ac442a8335127a)) (q (w 0x106c1dc82f0827b 0x2842d383fb027a 0x47c05680c50126 0x11545804093812a) (w 0x3d404984310822 0xe7a049c0a1023e 0x211420d4015802a 0x3161a5834c8143))))) (q (q (q (q (w 0x24a08fc2c70eb5 0x245c049413d8c16 0x51e22984de8127 0x214c15085cb0ae5) (w 0x1dac084419d911e 0x138c1b7819d0d2e 0x672111c38b07f6 0x11520cec4e306de)) (q (w 0x10c448f8411008e 0x169c0de812e8543 0xfbe023875a825f 0x2992150c2a10e99) (w 0x164433d442187d6 0x211c0ce86be88ff 0x1202263c5a907f6 0x170c290877b0326))) (q (q (w 0x16a425484c70903 0x131e05989170542 0x12dc2c3831710ad 0x1acc3ca854b0096) (w 0xc94195834b0e76 0x23ec41a834f0d72 0x1f543bc82230616 0x131c43c8b2d0f72)) (q (w 0x16a41fd80990166 0x88e48b82a1053e 0xe2c44289b50901 0xa842d385a90952) (w 0x20d218bc223122e 0x1f542e1812f0a42 0xa841118317165a 0x4be48b85a907f6)))) (q (q (q (w 0x1afc0ce85210ff9 0x12a42d483fb108e 0x1d4459687fb0b86 0x1152097c5a9025e) (w 0xadc460891f09ba 0xe1a0cec74b0e9e 0x1bbc4be422386de 0x1afc36188530d36)) (q (w 0x258448485a309c6 0xfec3e487e90fd6 0x88c30f42a18716 0x2cb42ee83fb0542) (w 0x13ec150422389f6 0x2cb411182b7860a 0x6762188411033a 0xc1433384dd0e19))) (q (q (w 0x10c448f845509f6 0xa82111c74f0e96 0xadc27d85a9104e 0x88c48f8b2d020a) (w 0x4bc48b8411033a 0x88e03187de833b 0x26b2097c12f033a 0x4ba0cec5950b26)) (q (w 0xb24036412f8c16 0x4bc18bc917056f 0xd4c17c8280870f 0x1206195818d0d72) (w 0x10c420883430c71 0x4be09780f5122e 0x4be09783870445 0x182c0978517077d)))))) (q (q (q (q (q (w 0xd342a48326825f 0x7b415b43878bee 0x9660c48258898f 0xd4226ec6bd0695) (w 0x15241144351864e 0x13d613c8a0289bf 0x222a285c2c5025d 0x5b43bc453f8a36)) (q (w 0x175c24685fc82db 0x180418d87ca891b 0x219455b431b8c0a 0x145c28582a08aab) (w 0x132c30585a90b86 0x142c1a187e88543 0x45c2f042a18542 0x1bfc2c6863309fe))) (q (q (w 0x14842a1860b0b52 0x16a453f82a0822f 0xbca150c06d0c16 0xbfc2fc85fb0bb2) (w 0x8a42a685fa85e7 0x46411442ff85fe 0x118c092411991fe 0x142e14a8b5e88c7)) (q (w 0x1f8a2a6c51b100d 0xcf4334455786ba 0x15ce2d08b5a867b 0x159205bc03b016d) (w 0xec32345658a3e 0x8c62d182308b27 0x1a1a10fc5a3043d 0x168458a45d78332)))) (q (q (q (w 0x17d605689008bc3 0x1b32179c5b105e5 0x5ac38946019142 0x187e2cf8b548c23) (w 0x2532314c59f0df5 0x62410246318b42 0x18ce45087da840b 0x2822323c5191011)) (q (w 0x14642c1460d8c1a 0x6160c081848b07 0x9f2113c36f044d 0xdbc06e427d81d2) (w 0x1ac40f8813881bb 0x168c06e82f7131e 0x864004838e8273 0xd9c1598ad301b2))) (q (q (w 0x26cc3bd41f1852a 0x4e21c7c3fb106a 0x2c6c1c5838f06de 0x69431b84550a2e) (w 0x182c09783fb0862 0x1b41a1841109f6 0x176426f41398542 0x4e21c7c5f90bf6)) (q (w 0x5ec3a24139922e 0x26431944df82ea 0xa8409783350b52 0xbf414b412f8272) (w 0x3a448741398b6a 0x1fb428c8094852f 0xbf628c80928543 0x4bc1dfc527077d))))) (q (q (q (q (w 0x165415e412f8c16 0x1e844bd82288cbb 0x65406f46698b6a 0x1f2428f87ea832b) (w 0x1b4165874e8cd7 0x5cc3a2467b829a 0x12041a787270616 0x19fe0ae874b0656)) (q (w 0x1d14393830b0d71 0x19fc3a3816302d2 0x1fd233fc74b02ba 0x65c3844687892a) (w 0x1a9e01184268d27 0x1dc0ac83d90111 0xf2412181da80ef 0x96c1144089841e))) (q (q (w 0x306060870683b7 0x1cd426a88f1150d 0x1ce039808284b7 0x17ec2ec854906a1) (w 0xcfc0f440838bf2 0xd1c07541e98f36 0x1f0a075c79b0be6 0x13040ac43478312)) (q (w 0x1d603a807702a6 0x2ce203bc55f0bed 0xfc407541538b66 0x3ae245849316ae) (w 0xfc42b5854f1119 0x122c24985cb16ae 0xd2c2a485fb0bee 0x9a20acc34d0632)))) (q (q (q (w 0x1b7c03c868f03ba 0x151c2ac853f16ae 0x145c31e84650a72 0x48407585970b22) (w 0x1e6c19f82bd053a 0x1f0c0d0828d05f2 0xa340ac84cb0e96 0x6f4271838b0342)) (q (w 0x1d7428b87c30b4a 0x16cc15b85c30e96 0x132c21880e112be 0xd2c15e407980da) (w 0x15242c882b70e96 0x12541858b4b0bf2 0x54c27d85b300f2 0x784057808e80f3))) (q (q (w 0x215434782ab0872 0xb6434f86950c6a 0x16441f580770742 0xaf439388c50522) (w 0x6f419584810716 0x1d7428b84a90b4a 0xadc079874b0e8a 0x5142d985dd00da)) (q (w 0xc2c3c7808280ef 0x16cc03b84950306 0x1de27d815300f2 0x1e615b814d0ea1) (w 0x20e2d9849510d1 0x15242ae847b0341 0x7c2fb83870fae 0xd3450382af0b22))))))))) (q (q (q (q (q (q (q (q (w 0x1c3431b88010846 0x2cec42786670272 0x16cc1828ae9123e 0x13b2031c06309f6) (w 0xe3a047c1bf06e6 0x238c49240af8f36 0x11442e440e191da 0x486187866881d7)) (q (w 0x1f0a0a9c28b0425 0x151c59041598336 0x24140b1874484d3 0xc1438642f989a2) (w 0xe1e13c822886a3 0xe3e3a281730e4d 0x1e921d0c5e50b7d 0x33c366446595d2))) (q (q (w 0x1d613c807488f7 0x126a13cc15d06a5 0x160a245c85510ca 0x137441f44938a56) (w 0x12dc591449b860a 0x1306432885513ae 0x10d226ec045158d 0x9340ff44038806)) (q (w 0x88409041ff8716 0x1dc3ad4435844a 0x1b430582c900f2 0x23c404d407795fe) (w 0x7841b9810305f2 0x2d8442c86430da2 0x17fc07486c710aa 0x120434987890eda)))) (q (q (q (w 0xfa41f58731051a 0x574254891507ce 0xe2c28e804d0f86 0x1fb43d287e10fbe) (w 0x1dc3f5874f0fd2 0x2bfc2ee860b00da 0x7fa03bcaff0cf6 0x1b4403cc85511da)) (q (w 0x245426a8041008a 0xd0c03b409b8716 0x119c326812080ef 0xa5407086d109a2) (w 0x1d2c3a281750952 0x2cec031875b0eba 0x1b20f0c077109e 0x78403181ff8596))) (q (q (w 0x18e1a1860b00ee 0x1de0ba817d0e51 0xb020f0c44b1185 0x35c0eb42f99686) (w 0x120646d8a6c83af 0x11f44128b290ef9 0x1a8a29fc46708ea 0x291408880b910fe)) (q (w 0xbbc3be88f3021a 0x112429785290bc2 0xc6424f86068893 0x6922a3c2c10d16) (w 0x112c5a445598896 0x14b428b86a88abb 0x18643ff455f8a56 0x157c4e687ed0bc2))))) (q (q (q (q (w 0x14a4303871f10b6 0x774225852b0a5e 0x1564421855d0632 0x145c12f85108abf) (w 0x10ec1c285890b8e 0x14bc2af849f087e 0x774225852d0a56 0x2d1a12fc55d0632)) (q (w 0x112c12f8b190b12 0x112429f883684bf 0x1c7c42d8a2f0bc6 0xa543f685a10a8e) (w 0x1564421825f057e 0x14ac29785290896 0x11261b78aba84bf 0x14462238b030685))) (q (q (w 0x23dc41e453f905e 0x11d4165815b0fb2 0x182c30c88430ffe 0xa542d782b30132) (w 0x145c4d085c3104a 0x1a343ff45478b5e 0x1f6441e82cb03a6 0x214c2a3893114ba)) (q (w 0xc64301871f111e 0x14bc32081b91092 0x1c3a0e9c2950a56 0x1e6451784b10cca) (w 0x157616c88d1060a 0x28ba2afc4771049 0xb6438f885b122e 0x1ffc16587d90416)))) (q (q (q (w 0x14ac29781d30aba 0x143a0e9c82f052a 0x1c8444786ed0a8e 0xc640ee86030e3e) (w 0x14ac2978849057e 0x17a2105c2950a5a 0x12c423e889b10ce 0xc143cc877d1086)) (q (w 0x14bc29488d10606 0x2092287c2d90a56 0x149c42189a10b3e 0x1ffc16587d9122e) (w 0x20bc0e9820b0a1e 0x1fb20e9c8370ebe 0x157c582420b856e 0x110421e849f0886))) (q (q (w 0x22bc3be859702de 0x1f0416387ff016a 0x1ffa05ac52b0a5e 0x16a42e1860f058e) (w 0x268441288ad1086 0x1e640b384b10a4e 0x1fb4294820b016a 0xb040ee8514816b)) (q (w 0x25d43ff88ed0656 0x14ac29482c708ea 0x82e05683850a5a 0x210c287c3170fd9) (w 0x1e6449788250416 0x82e3f6849f0962 0x1c8437681150a19 0x210c45688251542)))))) (q (q (q (q (q (w 0x14b429585290a1e 0x2c3a08ac20b070a 0x1a8c14083df07ae 0xa7414d803d1686) (w 0x1ffc19588af0582 0x5e40bd87990e7e 0x2d408a815d02ce 0x14fc41b81d30f82)) (q (w 0x2d6417825f0ebe 0x1a9408180a90c49 0x13541e9802d00fe 0x1b640a785ff0806) (w 0x1cdc3218655121a 0x1d0439287210e46 0x218c3ba86050976 0x3a40b385610b9a))) (q (q (w 0xca4192879112be 0x209415e88af0632 0xb640f87b1100a 0x11f403fc2ef1241) (w 0x185c41d40a982de 0x79c4f580de822b 0x20843d3882881bf 0x53e3878671122e)) (q (w 0x11f438b86d90ea9 0x208448b88290f4e 0x122a0e9c82102ea 0x82e07a811b0952) (w 0x13643f2848b029d 0x43c0bf80df0eea 0x13520a7c4a90222 0x22bc36887f702fa)))) (q (q (q (w 0x1cdc14e83eb0916 0x16402d80530d5a 0x1ab20a7c4a9029e 0x97e02c8053054a) (w 0x10ec21e84bf0721 0x1dd40e987e487a7 0x37c26c87f70e6e 0x43c196818702fe)) (q (w 0x53c40f825f0222 0x149c2e3414f9042 0x74a1ebc58b04bf 0x1cdc19687f710e6) (w 0x13643f28775030e 0x4440bf810f01be 0xc64338814e81bf 0x14c356829d057a))) (q (q (w 0x200206fc0df00b2 0x97452d414f85ea 0xbd6338834283a7 0xcb60bb81650e55) (w 0xc262a483090bf5 0xf7e3f2812f0fcd 0xefe1a18615077d 0xeaa201c36f14d9)) (q (w 0x265a1d5cac3025e 0x25a25dc58b0b2e 0x4204bc40d053a 0x11d423e86ad0ea6) (w 0xb143f244bf88ce 0x51419a8a728a1b 0x5443d68a728a1f 0x79c519834502a3))))) (q (q (q (q (w 0x16bc58c84d902aa 0x62c14a82bf1092 0x3d43d8881f0236 0x1ec40c541558b5e) (w 0x1a3c4ce45158b5e 0x145c2548a1308fa 0xafc0ee8a3302ba 0x273428a88a909b2)) (q (w 0x208414a829f13ea 0x62a26cc1551516 0x18640fa4515820a 0x15dc454818a8a57) (w 0x12a414f84c10da2 0x13ec48b850e8983 0x14ac3fb84c11052 0x14540aa8a8b1042))) (q (q (w 0x13063d885af09b2 0x119c4148a130241 0x5d436884d10aee 0x180418c88a90916) (w 0x1fdc3c882bd1232 0xa5414f852b0982 0x55454588210952 0x1ec42d784d90a2a)) (q (w 0x1306172802a82ab 0x205226cc619136d 0xb9c015450f8c32 0x225a295c7f70a2b) (w 0x21441f383e90726 0xc7c0f986110cc6 0x10e4362872302d6 0x64c28741f38956)))) (q (q (q (w 0x14b614d88008a1f 0x1cdc02583eb1229 0x1f0c0ac815d12be 0xe2c4db87b1068e) (w 0x1f4434185170236 0x2cb441081a501ea 0x5543f28a130246 0x14320acc829122e)) (q (w 0xa0c1a9434782aa 0x9640c4832b0232 0x1ec41a387f70c32 0x143c2b0877484b3) (w 0x5640aa87e50f62 0x1e4429582590f22 0x5543f2815904b2 0x9fc54986ac84b3))) (q (q (w 0x231c15e80cd053a 0x1ab2066c5270f62 0xae44738a110792 0xae63d8829d0536) (w 0xc6426a820b0da1 0x2964411420b819a 0x149c48a820b0a32 0x2140c38a248417)) (q (w 0x8540a582410116 0xf941f5873700b6 0x8540e588228297 0x82c368803f01c2) (w 0x52c254838b09aa 0xae415f81e703ca 0x9643e88527019a 0x1e4436587368297))))))) (q (q (q (q (q (q (w 0x5d40b5817d0eea 0x9cc01587908417 0xd1e0aa87e50f62 0x82c3ba820d0d59) (w 0x52a105c15d02ea 0xb9c1a3820b04fe 0x79c0ac81550fca 0x149c06682b9057e)) (q (w 0x1e420a5c2590fa2 0x143c45787750ac2 0x33415c814b0fee 0x1ec412c87d10a4e) (w 0x3360ac81550fca 0x7ac42e81951465 0x162c15e82bf04ba 0x114c30b86710b8a))) (q (q (w 0x52c06688208297 0x136458c40cd82aa 0x207c0aa87e5153a 0x65607a80cd0236) (w 0x37c58e852b0f21 0x33408d81950a4e 0x3d40ac814b1042 0xd3a066c1550fca)) (q (w 0x171206fc1990dea 0xb2c3fb414b8c32 0x115412f87d10296 0x3343ab84310996) (w 0x334163875682ab 0x1fdc30c802c82b3 0x16bc41487e502b2 0x208c0aa858b0b52)))) (q (q (q (w 0xb606687570862 0x55620084b3108d 0x56601680471041 0xb441085af04a1) (w 0x1fda0cac1590fa2 0x23e2105c289058e 0x2242b3418f831e 0x82e0ee854f0416)) (q (w 0x1fdc49e818f0f21 0x208437882c70d8a 0x24941058582831f 0x1f9430b8527031e) (w 0x20840ac87d1032a 0x208c0668757005a 0x5662238b02805b 0x63e1d383c70255))) (q (q (w 0x25843e4866b051d 0x12142b141958fca 0xe72105c445080a 0x2202106cb0d0712) (w 0x16d4232425987aa 0x133215cc7a5060a 0xec42ed434795ee 0xae614f82b8873b)) (q (w 0x119415a80d50629 0x8940d881b50436 0x23ac27441b58f4a 0xb0a10dc57d08ce) (w 0x112c21e42258656 0xb0e3c7836506c6 0x281a18ac4431649 0x1c0a1e3c2950de6))))) (q (q (q (q (w 0xb1c36443c98592 0x11f4579842c87ab 0x28b2232c5bb08ce 0x9261248505047e) (w 0x1262242c23714a5 0x1bf224cc5ad08a2 0x1172259c0bb0196 0x16044ec445d819e)) (q (w 0x167c31382ab0af6 0x214c29984148557 0x1e226cc5a3111e 0x135a022c0450082) (w 0xf6a03cc3e908f2 0xf6e10c82370486 0x1a9a215c4570855 0x9d437a4457804e))) (q (q (w 0xd4c11f832684eb 0x8fe0c6877f050e 0x101401380230629 0xc5622f8124804f) (w 0x43222fc44b1399 0x12a456b44e988a2 0x11f445484288a0b 0x19d2286c41108ce)) (q (w 0xde4524452b8b9a 0x1ee133807a86f3 0x99e04a82270f91 0x1b9a297c391142d) (w 0x247c3ef45338db2 0x151e27d87f08a7f 0x151c2aec91700c5 0x151e3f8843107be)))) (q (q (q (w 0x168c28c848109e5 0x14e42a1886f12c2 0xa3451844818fe2 0xf940f7873114ee) (w 0x168c2718a43155a 0x1f7c3f58961032a 0x1a6c52082cb09f6 0x104435886b711da)) (q (w 0x1f2428e87f10c16 0x13ec4b04195896a 0x1fc424081950db6 0x14fa0cac76d08ee) (w 0x6543f284430596 0x1f242a387e70fe2 0x15643a74195896a 0x151c3f387f1032a))) (q (q (w 0x6541858116832b 0x13dc34341178fe2 0x101424a8425128a 0x1fc430781170886) (w 0x6542a387e71166 0x109645985c4822f 0x12d4212844b0cf5 0x45c3ef85470fce)) (q (w 0x2bd208bc7f10c16 0x12c43c44481832e 0x119c40084cf0dca 0x14e42fb85fb0bb2) (w 0x1a6c42986d70806 0x5e41f584210d2e 0x1f7c1d084810e62 0x65409388b30f4a)))))) (q (q (q (q (q (w 0x182c25a87c90a3a 0x2584225874f0fe2 0x1f9c22187e50b46 0x19ec08b87eb0a8e) (w 0x12d42a387e70896 0x144c2448958822f 0x6920cac4e30a3a 0x1fc208bc7f1022e)) (q (w 0xe8608b87e9042e 0x1fc41d0860d07bd 0x13ca08bc1170fd2 0xa843f243a1929e) (w 0xd0c2d587eb0b5a 0xd0a150c5110fce 0xa840d543df8a4e 0x1c7c30141ab87be))) (q (q (w 0xd4c16c83190f66 0x1f12150c5cd06aa 0x14e420143df92ce 0x1adc1f28a410ade) (w 0x1d3c36d816f0202 0xdbc04a87e70896 0x16b43f587e50a32 0x17243f6859b0b56)) (q (w 0x170c08b847d0a4e 0x149c14481ab0fd2 0x6ec12a44898c32 0x112c3a781670202) (w 0x172428c88930fce 0x45c23a836f0962 0x16ac2d687eb0fca 0x1b943c485c30b36)))) (q (q (q (w 0x149c14484890eda 0x6ac3f487a50c32 0x1edc0ee8a708377 0x15bc2a785390112) (w 0x22627185190ada 0xa84303815d1031 0xd2c3c482830962 0x11d43d283190656)) (q (w 0x58c40a876c8507 0x1e94258825502ba 0xdbc14182bc8543 0x16ac2d687eb0fca) (w 0x6ac3f481170b16 0xf7c3a744898a9e 0x1b940c4818d0eda 0xa842ad878906a6))) (q (q (w 0x153c3d289610506 0x1f9a141c59d09ce 0xa0c3f284430922 0x153c08b81ab0fd2) (w 0xe6c3f542838a2e 0x12242e185c50506 0x1cc4146856a8507 0x22b41f283eb0a72)) (q (w 0x11d425881671222 0x127c49042a18fca 0xe1416c815d0882 0x20040ca834d06a6) (w 0xb042cb829b03ba 0xa843c4832b115e 0x25840d6874f009a 0xa0c2e687a50fd6))))) (q (q (q (q (w 0x167c0d587e908ea 0x147408b88130fca 0x224a0d6c39b0f92 0x3f44ce428388ea) (w 0xeda07ecb610d1e 0x1cc43c4815d051a 0xa8658f890509a2 0x14f412685d503bd)) (q (w 0x2154432808f0bce 0x1b44429885b0f9e 0x3f40f782a10da6 0x12a42e687ed0fc2) (w 0x23e271859d0a3a 0x5740cb89671229 0x23c23e876d102a 0x1f9459d874f009a))) (q (q (w 0x1e9423687eb0506 0x1f9c1c584a9022e 0x6ac3f4851d035a 0x23e0dd86190f92) (w 0x11d42cf83fb15f9 0x6ae296834c81fb 0x6b6430857915f9 0x1bd20ddc6191601)) (q (w 0x60c0efc76104ee 0x9d435c41ef8dca 0x2a0c425424d8e12 0x1ee1f1807a84eb) (w 0x2bc2018c0310b25 0xb2c3ef42838896 0xa0c3a742a1811e 0x12f43c4428382f6)))) (q (q (q (w 0xf7e1d38926876f 0x290c201837515d9 0xdac4ca437590a6 0x12b41f384cc87c7) (w 0x19602b80648913 0x2ae05585570829 0x9f212dc62504b5 0x103a13ec47507f6)) (q (w 0x1a92207c28d0c3a 0x12a42a8884706b2 0x125601b826486b3 0x220225ac20b088a) (w 0x22a446944a5894a 0x262421444bd8eda 0x12f620888a9097a 0x240c38785550581))) (q (q (w 0x14845a187eb0b3a 0x45c2e685ad0b8e 0x1fa428684bd05d6 0x1f7c21e88cf093e) (w 0x45c2d6892f05ea 0x101422284b5011e 0x16b412f867a896b 0x12d604787df096a)) (q (w 0x2af2060c0d30181 0xba419140d38962 0x226c12b85d51102 0x1a8434285cd0c0a) (w 0xde01b80728647 0xe7a25ac4430969 0xf9c25744bd95de 0x11f42d0807e895f)))))))) (q (q (q (q (q (q (w 0xf341bf407f8b9a 0x8e40ed40218042 0xb440f41db85a6 0x233c316843c805b) (w 0xf360ba88b68473 0xdcc2008aa506b1 0x2c2c27688470872 0x1c84429890d0dda)) (q (w 0x138c2ce84a90e3e 0x13de28c84910716 0x10041ac83730029 0x160c21c8b0b005e) (w 0x13dc28c8925108e 0x1c7c42984a90716 0x1c843768699121a 0xec249801589c6))) (q (q (w 0x54a249c7210dda 0x39c312415380b6 0xbac3ba40e381c6 0x1bcc33e40e78fee) (w 0x1d6227bc5b90696 0x1162286c757025e 0x1aca22cc3fd08de 0x16ec23d446f8536)) (q (w 0x1354235893288f7 0x14ba289c73509a2 0x2ac20b452d9176 0x212c12b889a8157) (w 0x48e30781228a5f 0x126a060c0d50181 0x168c22442b98572 0x54e29381528893)))) (q (q (q (w 0xbfa24dc32909ed 0x184c05742ff892e 0x100e2d18402815f 0x8fa27bc5a31485) (w 0x22840c5423f8362 0x2e00581e88317 0x13620c7c3cb031d 0xeec1c941e986de)) (q (w 0x2a62d080a88727 0x1120f8c5af03e1 0x2a841914045809a 0x1d8c05687f08647) (w 0xe9e1d3849c8777 0x149c1e5c6190c6d 0x13662c588ae893b 0x17021d6c3e90759))) (q (q (w 0x21dc114453f8a42 0x155632e88e10a8f 0x151e2ca829b0a8d 0x155615e829b0aa9) (w 0x1722050c3fb0141 0x149c2658447022a 0x210c17e45578fba 0x16b441485ab1082)) (q (w 0xbf62ab88330fba 0xbf426581150b85 0x2c0a08ac7dd0a4e 0x13642e742fd889a) (w 0x116c1d384c889b3 0x51e229814709c2 0x286208ac0470229 0x21021d3c88f10a6))))) (q (q (q (q (w 0x138623684c98a32 0x155e06580bb0d9d 0x17ba2adc51d0fb9 0x1e0405881750ae2) (w 0x45441d8099018e 0x15b606389b90abf 0x143c3c08477044d 0x1f7408a883b0f8e)) (q (w 0x15c6401846d1082 0x15c42bbc2c90ec5 0x1154212457b8fba 0x200c30c85710af6) (w 0x109608a84110862 0x1afc2a8846906e9 0x211c27882270b46 0x206c290884109c6))) (q (q (w 0x12a42ad87dd07f6 0x18ca278c1151076 0x20ec23b8781018e 0x156e2128335022a) (w 0x22fc2ad855f0c65 0x10c427885c708aa 0x22cc21283350822 0x20ec2548117052a)) (q (w 0x1f7421282c5022a 0x2e40588780884b 0x42408a883b0132 0x1322058c7630b4e) (w 0x854421813d03a2 0x149c3b1805b0516 0x79c36744c9884a 0x16c0a980b10992)))) (q (q (q (w 0x18644018763084a 0x12a41fd8b408163 0xfec0af8b3e8993 0x12a405881151076) (w 0xdd2058c1151076 0x11a434a86bf09de 0x224c07088470a32 0x2104178858b09c6)) (q (w 0xfec40d83b90b86 0x109429381151076 0x18841cb84ce86eb 0x1ac444788550da6) (w 0x225431043978952 0xe5c20a83950732 0xdd21cac4a907f6 0x169c08a883b0952))) (q (q (w 0x4f41ba40b18162 0x12a421285a71086 0x1d0a09ec1151076 0x11dc3c081910992) (w 0x169c08a883b072a 0x2c63b180b1027a 0x8fa09ec5270849 0xa1c09e82150c32)) (q (w 0x200c3ce874300b6 0x2c40ba816302e6 0x45441d84250ec6 0x8162098204847f) (w 0x146442081cb04e5 0x210c21280930f8e 0x20ec058816b0f3a 0x16c1458215022a)))))) (q (q (q (q (q (w 0x10943b1817d0e86 0x24e05881151076 0x74c0b481530e85 0xa2410284330f3a) (w 0x1f1c04988030c32 0x10943b181151076 0x8fc3c080b102ba 0xb1c049c4250a4e)) (q (w 0x186422a85c88163 0x4540588803027a 0x24c07a84110862 0x24c27080948127) (w 0x18ca058c843084a 0x3d422a413d820e 0x171c08a84110862 0x22cc42180950a2e))) (q (q (w 0x62a0a9c4250126 0x54c3b188bf0ada 0x12a40588803052a 0x20ec04988b3022e) (w 0x277c4144093822a 0x10ac4de40b18126 0xd2422e82af0b2e 0x20a42288b3b021a)) (q (w 0x25920a9c0931546 0x121c3c341d39446 0x2c40384205880e 0x1d24213883306f6) (w 0x33c24784bb06f2 0x20ea11fc44f0b76 0x12e441942878686 0x2c441984050162)))) (q (q (q (w 0x81411f8831050e 0x55a058c83b089e 0x744d4805f08b6 0x20cc3a4869d080a) (w 0x16ec0cd819302a6 0x43c34480b10996 0xdc4087401d819e 0x18ca02fc0cf027e)) (q (w 0x16ec067805f003a 0x2ec444401d88a2 0x139202fc2950196 0x149c22f40b18b12) (w 0x7441480931066 0xd1c29082f0827f 0x55c0af8477093e 0x31c2ab804f0f02))) (q (q (w 0x20ec08681110132 0x20cc22f844b022a 0x54e00e88290126 0x17c4248151087d) (w 0x1e0c22586190c66 0x24c41987c70b5e 0x54c09f801d1052 0x4fe4af84d0803b)) (q (w 0x104407a834308a9 0x18644fa415183da 0x1f9c0a882cb0ff2 0x147c4054151898e) (w 0x20b41f5836f0096 0x12d43f2415382fa 0x816254852e82af 0x55a11fc17b144d))))) (q (q (q (q (w 0xa843a7415788ea 0x14643f542878f92 0xbf43f280950772 0xe1a157c6170fda) (w 0xabc1a142fd850a 0x1dcc46489fe855f 0x23c3ef81170eda 0xabc28887e6868f)) (q (w 0xd262d5853e855f 0xa0e141816b076d 0x17ba032c18100c9 0x45a0c0c16b0962) (w 0x55e15787e902ae 0xf4a0c0c31f0301 0x6043c443718b12 0x1fa42e385cd06e2))) (q (q (w 0x55c04787df055e 0xdc60018527022e 0x285c2f583dd0a59 0xdc41eb88bb0e0e) (w 0x28cc0c088aa86e3 0xaf412e81eb10ba 0x1fa41e0843d0b2e 0x55c04787df055e)) (q (w 0x19ec08b85cd06e2 0xabc3f483cd0eda 0x127c1b8808f0fbe 0x12d43f2859f0b9a) (w 0xdc41434375822e 0x11640488afc86f3 0xecc3e5864907fa 0x95436982dd05d2)))) (q (q (q (w 0x134449083cd0bde 0x2da048c59f0b9a 0x6fc1cf83ff0086 0x7a434c894b02b6) (w 0xf3436986d5111e 0x1fa44b0851f09a2 0x55c04787df055e 0x1f2427381170b3e)) (q (w 0xdd41c2849f06e2 0x45c25a87e50b9a 0x4ea021c37901ea 0x47405c87b305b2) (w 0x1541cf87070d2e 0x45c3d2810b007e 0x258428f8037070a 0x1cc43b683f300d2))) (q (w 0x5f40ba8817098a 0x139c021815d0506 0xabc3f4808f0fbe 0xf741b887c902ae) (w 0xde425a87e506ea 0x6f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,1139516821281710215),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,115759259391556263214768194),(14,138550613057660),(15,125355601207437),(16,14228693133),(18,116561924366485),(19,118211795525765),(21,436884902009806879),(22,125358688600148),(24,21460351885657318893985796),(27,8228220752603552456756),(29,548888),(34,124825428239378390542655497),(35,1843241),(47,896315842521931925),(49,1139536064345866327),(50,62870636635070421584191621),(54,1376296),(55,8412674663849263308932),(56,73752887527039391577047172),(57,62870046294216368882516103),(58,554661822141750711731675603080),(59,702640713217089569),(60,1585335794821341216),(61,131402243891334),(63,4612122919271846379549),(65,9445872513898264404125),(68,348487695963823176243889281005337268887620),(70,972863841443676305),(71,12953485364),(72,170158797699039873957031101712858798620702),(73,138546787311701),(74,6235476935654773530676),(75,118207835963539),(77,17281951861533844799669548812526157849),(78,1585320401322909713),(79,8412679160296561352741),(80,4280036485002004971540),(82,8412728725737361965191),(84,37783433305411991298613273),(85,56494542842844044950830547780260536326),(87,9335151500565344010402),(88,116010624778388),(90,876630),(96,959353042293014580),(98,9445602263833278513314),(102,14228332628),(105,1585320401322631193),(109,954862087519273109),(110,1531279404348096532),(111,77379554359468629844836509),(112,227061097341015),(113,14647012049144898576388),(114,15089828501747556081668),(115,7822284264151601283133),(117,140753059356825),(120,869283249036984348),(121,127553550385176),(123,5829873772402676318229),(124,454914145738465302),(125,309521886338942854160829792316),(126,37782510954693660795731988),(127,287233524912152366925991845908),(128,2353017034871610837689333566406681),(138,16913277052),(139,12080611380),(140,95669055668383),(141,119302783664152),(143,1008889885857685557),(144,9445872497403442348194),(145,139102650900633),(148,869298644079419554),(149,8707908152267493474478),(150,105559559241769),(151,16979255381),(154,62870636581021727692275848),(156,1139536062601142440),(158,9002988494654664810633),(159,12987471685079710531616),(163,42540407589475131185995490948625432729),(164,32947139744644019507281964),(165,16376332481),(166,11274821685),(167,869298644079485090),(168,963817604961869849),(169,4624919257289240713338251722956817),(170,22951977047),(171,118209580343348),(172,15101255849),(173,1531279404817883156),(175,1134986279256858705),(182,8264843959344669401113),(192,549492487027695647),(194,6383334645262242160775),(197,16376045716),(199,1044947826713690286),(202,3726557592249392480281),(206,1022404537124814995),(210,2072792),(211,1639370194458083377),(212,1153040266292428953),(213,9445602264933595504802),(214,2535588435190149232551418589872148),(215,16040730798),(218,9298258008569567010868),(219,124804368744580),(221,14497095849),(226,59156568563266547544185103954687098884),(233,9002880402215824294012),(235,1031441424804364421),(236,1026915284316102788),(237,105016045478050),(239,77378373695774924293267613),(240,127557778849945),(241,108209708009452894366793734),(244,15385052987366524493860),(245,95668787273862),(247,1153027618351866013),(248,68916593984297362831671448),(249,17614238553308646388716085108157939734),(250,1153027619626959008),(251,1153027619627049120),(252,2535603289261842429467073706270749),(253,9261364533069014925476),(254,210014908981327),(255,11274821657),(257,10939957300),(258,1720443783642538031),(259,604183656060523895077528502404),(261,118211795427462),(262,13209345994634998440004),(267,16980386007),(269,59155838735741774843885306342414114884),(271,1531292599561445461),(273,139101106339892),(274,106114818818207),(275,454914145738465321),(276,102266259734690),(278,15369699497),(279,562997787680579615),(280,107598235323386772274356229),(281,901327947572963502295234478148),(284,118761685926025),(285,102767107247278954608328724),(286,125906229502109),(287,106390084249001693230407705),(292,4949474988141426546028659145416852),(294,9445602249538553487505),(295,888872384004896720123672952885),(296,16376406185),(297,1612345847780466735),(298,4612181467719021535264),(300,2150170653798176453410861072367660),(301,58488181990143065298071515038870454276),(303,16376332457),(304,16040476847),(306,118761685950662),(307,445690454514334368114139635764),(308,5132036476173130536090726915252366),(313,94569342714015),(314,37782400143611083771740192),(316,1153027620231053345),(318,4612122915425703157785),(320,869296994543485073),(323,98967322034228),(327,12101532530699741241369),(329,9445795942809799639216),(331,4501397412237050896409),(336,98959536496665),(338,14497276051),(341,37782326446705681499455508),(342,1153051258790994001),(343,15100969012),(344,287231409033704604446746714132),(347,11274723353),(348,139101174407337),(353,968358042323173508),(358,1153049062989807768),(363,959382182505652377),(368,14020088509750529450013),(376,1135032458745126981),(377,77380587539282836839481501),(378,1843353),(379,454910297111822356),(380,13826056382),(381,851279847053607069),(382,102266460979345),(383,77380587431177754084917405),(388,1153060607593291949),(390,972895727750684807),(391,1153060607593193645),(393,959366238378950809),(394,995397782834733202),(395,16978976793),(397,945823065719922027822490066988),(400,210013029621791),(401,7748189982017836973216184903639070),(403,869299742987010207),(406,711647910324084761),(409,4612077876679644028959),(411,999917878961832098),(412,4612122915425703477313),(414,1098984424769757361),(417,1843368),(419,54407417951420230981533748),(420,15369773271),(421,106115691282594),(424,77380587534779238487335080),(427,80273342496835),(428,56826748429743767002486871229150052356),(429,107603142224867673034735652),(431,125906229428372),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,12617949317),(440,972895729092993076),(447,116561924366468),(448,12987070831177568067609),(449,6678505071188846551193),(455,5756068777312087449624),(456,13826056326),(457,2515281262251981731508037960089628),(461,2097381),(462,138555311120570),(464,14056873898312282120217),(465,1477295583722504200),(466,15053020595190753755202),(467,15385052987366054330388),(468,923326993851793540),(469,9335034403677772824780),(470,1585320400853245984),(471,932334193106534532),(473,1819512527936544812),(474,986377388634980484),(477,9297969744653746610197),(479,16980385985),(481,114852565098911131977130029),(482,8264843990133075779605),(483,869294245563089044),(484,5608467797629437648937),(485,15570837685),(486,37783433390982036237852701),(487,11745435807),(488,9335047910074916995096),(489,972895731106177158),(490,7084207323526201778201),(493,140753059029157),(495,123160269267102),(497,12544308441011288948813),(503,83569326497816),(507,287234733948715503539704086596),(513,1603340847951945813),(519,1071986468787331217),(523,1531274456545656852),(526,20771540461079818391499963723638341652),(527,287231408959917638049996210196),(528,12101532540045590077457),(531,990910679573102740),(533,73753072152125359902728340),(535,102763306875732796166021140),(538,1153060607593242805),(539,188022327492630),(548,1603340298196131925),(555,990910679572848773),(561,1004404982089474194),(562,527425932573040667241065750621),(566,1876161),(567,105015374389413),(568,1153049059767722065),(573,959366237305168025),(575,25637642334),(576,1153027620096680081),(578,9003042556542897758381),(580,193520556802127),(581,227055460081726),(582,9335151509363181977757),(584,563010433540956247),(585,14130768965946785325080),(586,972895731307323527),(588,623989487689469876103349305497),(589,1031430430359199906),(590,12953493673),(594,17614238573113873849913672600012554271),(599,1585320400450224159),(601,7896021699202881994838),(602,118211795648564),(606,99140108531157694952275976),(607,4361203391989789400602839052197981),(608,436884901539864605),(609,1026939476591943827),(611,3557105689),(617,14056855885013754445856),(620,1153045212618285209),(622,12101532542244747419653),(623,702645111263600673),(626,1098994319703179412),(628,117108727029908),(633,12544240884268098887705),(634,7674633752569565028488),(635,13134550210374361849892),(637,2072805),(640,1062977070777794724),(642,37783211944482009554321440),(643,972864940955304081),(645,125906229338245),(646,1139528367697231896),(647,106113745002649),(648,1843415),(649,58488567378209363114481932416573603872),(650,563003284097769503),(657,125907236135081),(661,210018667307102),(664,116561924366473),(665,2924897),(666,210562315444249),(667,945843343459516563),(672,981897982155816976),(675,9003042530702898045090),(678,1603336997244936233),(682,1099004215911850146),(684,16980304025),(686,139103523479639),(688,563003283292282909),(689,122060220833945),(690,1603336998385786921),(697,14020088513049064284205),(699,1134990677303009321),(703,1720443782971244575),(707,9445872506202622533789),(731,8560320698775009263749),(736,134155989688535),(743,140753864761497),(744,14020088509750529458235),(746,210013029638203),(747,123708011462813),(749,138555311210682),(758,120960709206164),(759,4501442454832206561312),(760,9260702425849270878240),(762,3136185199805092503558),(765,1153060608667254972),(768,134152566595732),(774,16980386005),(783,15385147560759206117436),(784,1540284404713824326),(785,8265010621122144370740),(788,15385147574503101579341),(789,94569141387423),(791,1445724207648047164),(792,37783433354946641343717405),(793,134153304973460),(795,17181769909),(796,9335061425275536941208),(797,1589822351347335190),(800,12617949348),(801,3547417),(802,287234733948715503539032981512),(803,108210962374533060286029861),(805,73752740007131645353918492),(806,1482927),(807,3547421),(808,46246430547039911959314453),(809,106390084249006641368277023),(811,3252517),(812,3350821),(814,1859774),(816,4612122919272450531357),(822,1842030525603495980),(825,1908776),(827,35062427851553545898213396),(828,12148048020),(829,98967322034241),(831,77380587377115861690359832),(832,3252537),(833,2072808),(835,9445872506201683009693),(838,12953469100),(839,1860043827017605158),(840,3547457),(841,9445602257235269099665),(844,3449161),(845,3481929),(848,14942340130748496445506),(849,80273342496875),(853,1026900988382969956),(854,954843394345042004),(857,105015844151461),(858,127558718513305),(864,2150158273491163044391430960373764),(866,3514711),(868,864771401797632064),(871,1134987379439861884),(876,3514721),(877,12544222866020157857817),(878,972864940955279495),(880,1876184),(881,3449189),(882,9445602257235269116061),(884,31435797944143149395132424),(886,3449191),(887,3481959),(889,869298644079460514),(894,963850593599782998),(895,1153060609606852796),(896,15237560107816880586802),(897,684627416702812184),(898,1008886589873487968),(899,810728206269186100),(900,9445602257235269124253),(901,657604719426961424),(902,77380587534779238151790760),(904,3579082729299630407712),(909,3137889),(947,16376463553),(948,12986944727638753157151),(961,140751918243993),(962,711649014467035166),(967,163),(973,1139516821281816738),(975,8117540287063797440645),(976,1139514621721690274),(977,1878069770868924493),(979,1711436584387518493),(981,950352440980553860),(982,15369691289),(983,12101519022650443505689),(985,15385147558010427047996),(989,7859128224801036189853),(991,1720443784515035223),(993,139101174251680),(997,4095582550115855319084),(1015,9445602259984048185489),(1024,106115355779234),(1029,31435650392705808942235656),(1031,1032498818955718821412696924228),(1033,17181630677),(1034,1153027618351874205),(1038,436899197338763296),(1048,1135026966690889852),(1052,725166955476254736),(1059,188022797295698),(1060,1556661),(1061,210015110283326),(1062,1540282755446382614),(1063,1153060607123431581),(1064,210013029818430),(1065,3416421),(1066,3383639),(1069,3416445),(1070,972875386315767943),(1071,13023964333070359560284),(1073,37783433323428041827393568),(1074,3383679),(1078,194071185047614),(1080,1612380483202383970),(1082,1612349146718314566),(1085,28413151353713249686683668),(1086,869283249036984350),(1088,262470492037476332793191841836),(1089,1724931989905735712),(1091,140753059455189),(1092,896314193254432900),(1095,3416405),(1096,2892117),(1097,454915245585653845),(1099,29319919527919614859722784),(1100,108209708009452894366793751),(1101,210015110414430),(1102,8264952076524132671509),(1103,3449173),(1105,3514709),(1106,210015110414398),(1107,13134604255219358924836),(1108,689132662241525788),(1110,4612172460519766794272),(1111,12953469087),(1112,127558449897625),(1114,1153060608197492924),(1117,11946762375),(1118,1098981675319402643),(1119,1458239),(1124,810733705034899477),(1125,1556627),(1127,118761685926095),(1128,12953493663),(1131,134153036538004),(1132,16376144041),(1135,139100368904340),(1137,1458215),(1138,9297843613625530097688),(1142,3383655),(1143,2941285),(1144,1585320401255530525),(1145,1013398437112578076),(1146,210013029646387),(1147,125906699329705),(1150,3121509),(1151,105014904504479),(1153,1711436585662906428),(1155,37783433390988083551780924),(1157,711652310518341665),(1158,3449175),(1161,31435650392705809076453384),(1162,31435650401713008331194376),(1163,2072745),(1164,11946811551),(1166,14020592917858611003452),(1167,16980312257),(1168,309521886338924840862301519904),(1169,309521886338924839761984585760),(1170,196819360079910),(1173,981897982155915292),(1174,1535784652907249672),(1175,14899929301),(1178,6678405983748827086872),(1179,3121495),(1181,139100368904325),(1182,188022327074841),(1184,1026926273861558336),(1185,1544788004811014176),(1186,140753059373269),(1187,3514697),(1192,940937193163764738970586939412),(1196,12101519014403300991001),(1198,14020376745076497219676),(1199,117658348167263),(1200,1026919676791791668),(1202,134153036538020),(1208,98967321321497),(1215,31435650392705809076748320),(1216,287231408701640696420439924756),(1217,2924873),(1220,1008928926910234782),(1221,761195758468890769),(1222,71333560125763489279221905),(1224,864776896871931929),(1231,1026918033095172228),(1232,15571017941),(1234,118761685925983),(1235,29319919505397767626555414),(1237,1126034062429560979),(1239,117108659953811),(1240,954848893111279751),(1246,15571001497),(1248,972864940955279496),(1249,972864941223780500),(1250,37783433305411991298629661),(1253,1855540226450571332),(1254,15571026101),(1255,623995531359238162279860240532),(1259,1720442133703827487),(1261,4612235505416387600413),(1263,14295572633),(1268,6896653167013176940455133813817412),(1269,1482918),(1271,12987070831177568526368),(1272,102763306875727298473205780),(1274,17181638837),(1277,15200788170675012681736),(1280,4612068869480053448724),(1282,981897982156210240),(1283,103366241173652),(1285,15101239489),(1286,563003285574426689),(1287,1914087020935282696),(1289,141301472264276),(1290,13171538285660035973180),(1299,12987070831176964505632),(1300,16376406229),(1309,73752444805181622010978437),(1310,15571099864),(1311,15571099801),(1312,3481957),(1314,118757994471557),(1319,1556519),(1331,139101174407316),(1332,14295769241),(1334,13134604257418583777348),(1335,123708011618457),(1337,1026926280304820382),(1344,15975173135897138167840),(1349,15100977305),(1352,6494006103054195196039),(1354,16376406231),(1356,562997787881807901),(1357,139101174407332),(1364,12101532530699875459097),(1366,12101532540045589946385),(1367,1585320401322639391),(1369,76170185763930494244798588),(1372,118761685827679),(1376,269902968788186869195566759980),(1380,117110941851805),(1381,1153027619290603581),(1383,4612122919274463871008),(1384,1134993975838253151),(1388,37783211944482007742152735),(1389,14942340134597927993410),(1390,14610298741271156064322),(1393,194076621119582),(1398,37480722203628425615786021),(1402,1153027620096704657),(1404,1868003),(1406,287231409033736142291944603668),(1407,16980287641),(1410,4501501003276764282912),(1412,4058720597062372016160),(1413,13134644787616005505101),(1417,12544240884268098854917),(1419,138555311210687),(1421,139100368904345),(1422,15571026113),(1423,1585320401456799761),(1428,990910129816969369),(1432,1360019),(1433,972877036053045401),(1435,1139540462862344380),(1437,17181614233),(1438,1032478869281591418403330236437),(1441,13826056359),(1442,14966907047),(1445,1139540462862344349),(1448,8228220739408004063368),(1456,454915245249708054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2654837 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde01b86e10fd5 0xdc1b887a5066d 0x16ac4b087e4806f 0xa843e4825f0b5a) (w 0x105444889ee8087 0x1f9423a83fb0952 0x1fac2ce825f0b5a 0x1f7c0bd8117045a)) (q (w 0x1f9c15787e9011e 0x1f7c4b88043006e 0xddc0184043811e 0x243420a8419109a) (w 0x11d41fd8339111e 0x14ac3f2871f0e42 0x23c3ef858b0b5a 0xabc3f484a90086))) (q (q (w 0x45c2ce80370fce 0x1e240bf84e88063 0x1fb42e6801513ae 0x23c3ef81170fc2) (w 0x1fa401b87e70eda 0x1d3c45487e5055e 0x145c13340438086 0x1fb402184750b8e)) (q (w 0x1fa401b87e7022e 0x1fac01887eb055e 0x1f7c19c81168063 0xe2c15787e9011e) (w 0xc637080308087 0x1a6255863b0ed1 0x1fac05bc59d0a09 0xdc3f385c70a42)))) (q (q (q (w 0x23c3ef82eb02ea 0x1fa408b803108fa 0x166c282410b855e 0x1f7c17581750216) (w 0x45c018847d011e 0xabc3f480370fce 0x114402187e48063 0xde018844b0fce)) (q (w 0x1eaa021c6d30759 0xfe4206834700ca 0xec41c840658f4a 0x1942cc84410bb6) (w 0x9fc04487310b7a 0x149c1f283eb043a 0x19ec08088bb04e6 0x167457c85dd0f4a))) (q (q (w 0x104422a89610a32 0x1fac01b874f02f6 0xc423a81810f12 0xabc3f481170b9a) (w 0x10a032c08f0fbe 0x127c03240438f46 0x11d40c080430122 0x1d3c0bd87e10fda)) (q (w 0x1f7c15787e9006e 0x45c2e687eb011e 0x12a400a852a80cb 0x1943f284b50fce) (w 0xabc3f487e10fda 0x25fa032c7eb022e 0xfda044c3e70712 0x2462ce83e90a76))))) (q (q (q (q (w 0x4062508401112d 0x134448980450da1 0x146427184a707ce 0x10444780aa8217) (w 0x5ec11f880b0da6 0xe7c4c181c4823b 0xe94020838d0cb2 0x1fb4589821f0156)) (q (w 0x10c271859d0fc2 0x45c0bd85190112 0xabc3f4808f0fbe 0x153c438820e8083) (w 0x13b429c81b90ad2 0x1adc4768a4114da 0x149c14580410d62 0xfac39882cb0f92))) (q (q (w 0x10c044811d07ca 0x110c0ab87e512c2 0x1d3c0bd80310fda 0x1f7c15787e9006e) (w 0x138c08b859d011e 0xc8a020c7eb0a32 0x604044c4a9002a 0x42c08085cd0a0a)) (q (w 0x1f7c0bd87e10fda 0x1464048859d011e 0x45c15787e909c6 0xf0c47e8a6c823b) (w 0x12a400a831b0a7a 0x11ac28c859d0b9a 0x1f843f68091023a 0x1fa401b874f022e)))) (q (q (q (w 0x138c04787df055e 0x1f9c1c587eb0a32 0x24dc1e140918082 0x54248831b06b2) (w 0x30401485cd0952 0x11ac23e842d0eda 0x1fa43f087ed08ce 0x45c2ce808f0fbe)) (q (w 0x1942cb858b0a32 0xabc02084550fce 0xdb41b480370062 0x563f5809106e6) (w 0x16740bd80890a09 0x4041d280e500d2 0x1f843f680150216 0xdc3a7817b022e))) (q (q (w 0x23c3ef82af0fd2 0xdb402087e70716 0x563f5809106e6 0x11f438389af0ed9) (w 0xafc1be85ef03ce 0x15542a385230632 0x1fa43d283cf04e6 0x45c2e685ab055e)) (q (w 0x10615787e90952 0x3a40c0847d03e5 0x173414380410f12 0x10c41c584550822) (w 0xc408b87e10fda 0x1fa401b874f02f6 0x5404787df055e 0x63c29882148083)))))) (q (q (q (q (q (w 0x9cc0e5852304fe 0x6043c48525079e 0xabc3f487a50b9a 0x55c00a808f0fbe) (w 0xc402087e70886 0x1f7c01b867b022e 0xef42f14015811e 0xa3a018c479099a)) (q (w 0xd4a01bc3e906d6 0x10630c834f029e 0x52032c8b50e19 0xc1400a40698de6) (w 0x23e0a8881e8113 0x20a2048c0c31565 0x162431940c188ee 0x42e14a831281cb))) (q (q (w 0x7d42d781050315 0x77c37241178c32 0x53e249884a823b 0x5464fa83451091) (w 0x55e41980931051 0x3f20dfc5cd120d 0x6ac15e40fd8952 0x77e0fa80148357)) (q (w 0x520f9c0350581 0xc1403241f59592 0x1d8a032c6130572 0x11f43ba421f803a) (w 0x21943df423f88ea 0x55a12fc42f0d62 0x99e2e389bd0896 0x176a139c0cd0ead)))) (q (q (q (w 0x99c3b1428388c2 0xa1e08a883a84cf 0x1342147c12f1055 0x250c21c42a190da) (w 0xae6174866c855f 0x1d62174ca730029 0xb2c3ad42b7856e 0x4ee18a813a860b)) (q (w 0x1d42189c4c70e89 0x16744114315898e 0x18dc00a431b8b3e 0x2b412f87f8866f) (w 0xb2c3ac425f858e 0x3ee2cf80fa868f 0x1a5a147c28f1041 0xd421acc42103d2))) (q (q (w 0x281c00a43518c1e 0xdb62e6818086d3 0x187a1b8c44b1665 0xdce23a880f05b2) (w 0x26021b8c3710029 0x115c272437582ea 0x1dda1bbc79f01ae 0x1fe21bcc7f905d6)) (q (w 0x4721bdc7fb088e 0x24a08ec1830c32 0x520c1c12f13e2 0xb542ed43038606) (w 0xdf62bc8b0485ab 0x521c2c4650029 0x11ac08040d581aa 0x31e06380148203))))) (q (q (q (q (w 0x521c3c8490029 0x13e403842998532 0x109c1bb80b10b8e 0x1c62d684290b2e) (w 0x52058c88f07c5 0x16140fd436786ce 0xc26309830883f7 0x24ac41882eb1409)) (q (w 0x1aec38c895086ef 0x193c09843898b3e 0x52098c4830712 0xad400a41c7838e) (w 0xace1598014856b 0x52180c3010029 0x34400a40cf819e 0x2fe05f801481a3))) (q (q (w 0x5205dc0bb0029 0x32c00a40c38186 0x35e06b80148197 0x521c8c5af0029) (w 0x16ec00a43958b6a 0xe662dc8014872f 0x520e6c1cd0029 0x73c00a4295852a)) (q (w 0xc461888014839f 0x521cfc8df0029 0x190400a43ad92ca 0xede30080148763) (w 0x521dcc93b0029 0x19e400a42fb85f6 0xf064e68014877b 0x520fbc1f70029)))) (q (q (q (w 0x273c00a43c393d2 0xf5e3d08014879f 0x521eec6330029 0x28ec00a43e38c9a) (w 0xffe407801487ef 0x52203ca670029 0x235c00a440d9536 0x105626180148827)) (q (w 0x52212c8d10029 0x1fbc00a44278f76 0x29605280148853 0x5211ec23d0029) (w 0x1e0c00a433d867a 0xd7e1af8014885b 0x52187c30f0029 0xa7c06d442f909e))) (q (q (w 0x1be037801481b7 0x52219c50b0029 0x62c00a443d9636 0x10fe14f889c8317) (w 0x2322094c1290029 0x24d400a444f853e 0x116647b801488af 0x5222dc64b0029)) (q (w 0x22f400a43838706 0x7c60f8801488bb 0x5209cc1390029 0x48400a4435886a) (w 0x117e25f80148243 0x52230ca8b0029 0xf1c00a42d785ae 0x119624d8014878f))))))) (q (q (q (q (q (q (w 0x5214fc29f0775 0x127400a43bb88f6 0x75e0eb801488d3 0x5223dca6f0029) (w 0x7400a448793d6 0x74e0e98014803b 0x5209ec13d0029 0x42c00a405f80be)) (q (w 0x5460a880148217 0x5210fc21f0029 0x10400a43cb8796 0x123e25980148083) (w 0x52072c0e50029 0x19400a40918122 0x45e08b801480cb 0x521a8c3510029))) (q (q (w 0x1c400a437386e6 0x1c604c898a802b 0x1e9a15cc2dd0571 0x107216ec47d09a6) (w 0x15e41e6441d8b3a 0x4bc049449b8aea 0x127604c82b48127 0x2aba250c465070d)) (q (w 0x4ec0a144a782c6 0xcea09dc21d060e 0x1c439c44ab8c5e 0x1b4c44f809d02b6) (w 0x179c3c987b30e2a 0x173428a847506de 0x20b42d289df103e 0xb9c17a882b045a)))) (q (q (q (w 0x245c41940718ff2 0xaaa038c0710967 0x20cc10a84b58372 0x2cc48b85270516) (w 0x422172c47705ca 0x11d40dc82ab0132 0xa2c419821505ce 0x1ddc0c889170a4e)) (q (w 0x3d408d805b05ca 0xbd441587f900e2 0x46c23a84b285cb 0x1c417a882b01ea) (w 0xb9c2e689228967 0x169c25989171066 0x5f407a80710236 0xb9439c83eb0ff2))) (q (q (w 0x123a038c2f51056 0xf74172c2951176 0x104a038c0710722 0x1ed41c8812905ca) (w 0xb9646c80708253 0x1dda259ca41114d 0x257c18c86610a1e 0xbd441587b5057a)) (q (w 0x1c42c588af0252 0x1c617285a91066 0x6443fc84c10eed 0x251c21087390336) (w 0xdbc0c585650dce 0x46c0828517105a 0x3d40d2868309f6 0x1c43e982f51056))))) (q (q (q (q (w 0xb72082c8330b52 0x66c3bb873907d6 0x1c40a687f90326 0x5144af810502ba) (w 0x542094c2f51056 0x194c08d4117822e 0xf0429082e882a3 0x212c39186d902a2)) (q (w 0x1ed408b87f9063e 0x5144af807101ea 0x4a408282f51056 0xc642cf84aa820b) (w 0x5341dd8387103e 0x1ce4136815d0f6a 0xde403887d3030e 0x1ddc23e81890ff2))) (q (q (w 0x1e4c17a882b02fe 0x11dc0a94117820a 0x3d40d281298236 0x5fc3bb82f51056) (w 0x45c41981890ff2 0x4143c981870e72 0x20cc27d80710fa6 0x1c40a64105822e)) (q (w 0x5360d28832822f 0x56c0a8c1b90939 0xeb20a9c88f03d2 0x22c27a801f07ae) (w 0x135c26883e512be 0xa5409e81530da6 0x11dc094873905fa 0xcd408287b502ea)))) (q (q (q (w 0x147459d881f0722 0x1c409c882d0fa6 0x3d427d82f51056 0x10f2094c60b022e) (w 0x4a43bb4139822e 0x4a6419814d0272 0x22a440f811b0029 0x3d4233847d08ea)) (q (w 0x5603882f51056 0x1ed41b4891905f5 0x541b68793018e 0xa5417a882b022e) (w 0xa5209cc129022e 0x54427b413d822e 0xfdc037414d82b6 0x1b8c0a6881f0236))) (q (q (w 0x16744818715113e 0x41407a882d09c6 0x147408b80150722 0x1ce2037c0710fa6) (w 0x2a04135826d0102 0xe24098803900c2 0x264083848f0236 0xc641e783c1057e)) (q (w 0x3d403783870a42 0xe4408280710fa6 0xde408b80150bba 0x1ddc0ba8129066a) (w 0x4f417a882b0272 0xd3c19e8354802b 0x543fc8391020a 0x18600a87f90c32)))))) (q (q (q (q (q (w 0x102037c3910825 0x1ed403481050652 0x18600a87f900c2 0x16b407a811b0295) (w 0x20600a87f9103e 0xbbc155846d013d 0x20ca04fc0b308ee 0x184040809f0f86)) (q (w 0x1c417a882b0f6a 0x18600a87f9020a 0x543fc87b50a1d 0xad200ac0610eee) (w 0x12c419040618186 0x206224883c80e3 0xdbc1ff821b0785 0x1ada04fc853111e))) (q (q (w 0x56c1b785190966 0x1e6c59b40b38b46 0x17c437f41058e96 0x58c08284670c26) (w 0x1d6c258874b0f36 0x840a14105877e 0x17f41a2858d0492 0x862a585b10bf6)) (q (w 0x904035837f03f5 0xf641f0856a80d7 0x92c0ea88890882 0x25c035813b0682) (w 0x143401083d1092e 0x17dc2c8858f0656 0x16c41a5854b0c1e 0x1ae194874b0f36)))) (q (q (q (w 0x141aa837f0909 0x161c03581250266 0x123401084970c1e 0xcac194879b064a) (w 0x1d2c1a5854b0b62 0x1d1422782b08043 0xc643ab85a70042 0x1d1c1df875b0962)) (q (w 0x863a584650656 0x4143a2860f0d0d 0x1d1c19483190042 0x1d2c1a5854b0656) (w 0xd5401284848043 0x161c17982ff026e 0x1e6c192860f0d0e 0xd2c2a585b10652))) (q (q (w 0x247a012c0210e96 0x36c2a585fb0846 0x119401080250c1e 0xca43a5879b0696) (w 0x214c2a6809e8043 0x1822012c36f0b46 0x1b4c38f84cf055a 0x17dc03685cb004a)) (q (w 0xc242a4891708ce 0x16a42e185171002 0x12c43a587570cfe 0x963ae83bf0eb6) (w 0x104448f855d0235 0x1e6c010860f004a 0xd2c19283290632 0x8619587470e96))))) (q (q (q (q (w 0x1d643ad84930afd 0x1d1c18c88131416 0x1d7401087630656 0x21ea012c46d0c32) (w 0x5643ac84b70716 0x120c1b7844f0686 0x11a40f8406b8e8a 0x1d2c2eb806b00d2)) (q (w 0x1d12034c75d0eae 0x17bc0ae8163102a 0x11d4258874b0c32 0x1d5c23680690eb6) (w 0x843b185cd004a 0xc64194832b0e8e 0x9622c806c8043 0x1a628984af0949))) (q (q (w 0x1e02035c5190805 0x1c2204bc23f0182 0x76411b81f1026e 0x224203840d0046) (w 0xd0a011c3510c1e 0x541a3409f922e 0x36e48b806c8183 0x182c06241058182)) (q (w 0x1ed405782770612 0x2be08287f90b52 0x1fe405783170111 0x2be00a8759020a) (w 0x101a062c015056d 0x31448f84550846 0x5404f81050ff2 0xd4a04fc917015e)))) (q (q (q (w 0x2bf2057c281031a 0x85403640c586fa 0x45e0e7806c820b 0x49628f836f06b1) (w 0x4a600a86190859 0x62a098c22d00d9 0xd2c1c34133872e 0x1be101806f0602)) (q (w 0x4e603780cf0199 0x24c2cf823f0ced 0x1040fb83268277 0x211c25b879510fa) (w 0x1de40c186b110aa 0x33c06380990276 0x167c1fd878f00de 0xe2c23d81390126))) (q (q (w 0x4ea020c6190252 0x14c036406f8716 0xdbc07089ca80a7 0x162c2d583e50ef6) (w 0xe2c26c85cf028e 0x22c428b84310822 0x3862ee878f0a1e 0x3c4070850f0ef1)) (q (w 0x1e3c28740e18f1e 0x224c236877a81e3 0x38423a80f10952 0x3860208a990c32) (w 0x6a2078c1bd0249 0x5422586190376 0xa92070c0e1024b 0x24c09241298896)))))))) (q (q (q (q (q (q (q (w 0x38653480cd01c2 0x1b2092c88904c9 0xd2c0d541398422 0x5bc491413b8612) (w 0x5943ad413d88fa 0x420a1c90b0f2a 0x1d920a3c70502ea 0x1d6a0a6c17502d6)) (q (w 0xafa0a8c4df02da 0x28020acc295006a 0x5c43bc416587f6 0xf8c1c180770e76) (w 0x32c08480550036 0x6e230878f02ba 0x3940ac85370e09 0x62a065c0c70212))) (q (q (w 0x59400e40e58722 0x426410828f1056 0x2ec0a386dd0896 0x1cec0728099019e) (w 0x1e54065877902e2 0x6c230833502ba 0x112c03787768197 0x53403b81470dba)) (q (w 0x31c06780bb1152 0x5d400d84610132 0x39200dc0cb01ca 0x5840b58779018e) (w 0x1ca00dc4610036 0x5ec39d406f806a 0x5f43ad40738e4e 0x1acc548407782ee)))) (q (q (q (w 0xbec03387050762 0x23fc19780d1017e 0xe1c07282bf07c6 0xec205dc2950f72) (w 0x19c0c28a91133e 0x34422b82fb047a 0x39415f83e311fe 0x2ec0bd878f070e)) (q (w 0x50c093815d052a 0x2ee00d807700e6 0x29439c83fb05ed 0xec439e81e70372) (w 0xbec11e87370e16 0x26406880d5017e 0x1e3c15f83e311fe 0x5dc196838701ca))) (q (q (w 0xd0a052c0bb052a 0xafc22b80cb83ce 0x6c14a80a501ca 0x1ba052c0bb024e) (w 0xe6c0f582e9003e 0xec41fa861704a2 0x1e3c15f83e305f6 0x57419a82950722)) (q (w 0xafa00fc0a50176 0x7c14a81510196 0x9440f5406f8036 0xe4414a82bf07c6) (w 0x6c00f806f02a2 0x1e7448b81fe8037 0x1be3c78360803f 0x18a052c5ad1451))))) (q (q (q (q (w 0x18e367891709f6 0x1bf4367860b1025 0x15641d5406380c6 0xea436783b500c6) (w 0x1c0a05dc78f075e 0x1c0a05dc0bb058e 0x2ec3648123062e 0x1b3c1da80630756)) (q (w 0x2ee3c783af0752 0x1c0c16580230d91 0x245c036860b085a 0xea41da80630756) (w 0x1b3c05d878f075e 0x18e03b80728047 0x6d2039c3390125 0x3f40494077872e))) (q (q (w 0x3964ed80928197 0x24a07ec1970499 0x11f4253412384fa 0x51e29481488287) (w 0x2b020a4c06f08bd 0x168412f41518a52 0x1ac2ef8b3c82b3 0x1b404a84e301f2)) (q (w 0x1b0c377869b0c8e 0x229c05084e70102 0xfec21b86bf10a6 0xdbc049859f0a32) (w 0x25613d806c8103 0x1b2050c27f00d9 0x71c03640f98392 0x5b6138806c82c3)))) (q (q (q (w 0x1b20b8c28900d9 0xa2c03641778a4a 0x16e02d806c8307 0x1b202cc05900d9) (w 0x144036405780ae 0x6160e6806c80a3 0x1b20c4c20900d9 0x72c036418d83ca)) (q (w 0x65e0e8806c8327 0x1b20cdc20100d9 0x83c03641a983ce 0x1b6109806c8357) (w 0x7620dac1ed03d5 0x148427e41bb83da 0x1bc0db80230a86 0x8e36780bb072a))) (q (q (w 0x2ee1cc81170a05 0x11b436482c70596 0x1bc0db86b50e06 0x23bc27b41c78a42) (w 0x170a0e4c4e3124a 0x2da0e5c6730b5a 0x109c1c286ab06ee 0x17740378117052a)) (q (w 0xed41d483650046 0x63416381b1075e 0x186438286c902f6 0x268437e81cb0c2e) (w 0x5dc05d40b78ce6 0x187c154815a8177 0xdbc23a888f03d2 0x72e3398a3e8363)))))) (q (q (q (q (q (w 0x44c08280990969 0x15040c1805b030e 0x240c38b86d9013a 0xf0423a859f05ce) (w 0x384364836d0f0a 0x1ab423a8673075e 0x1bc1b283a90932 0x1c143c783b50bba)) (q (w 0x1ca02dc0230396 0x112c37e80738716 0x1c1424c86ad00b6 0x8c2ee806f0396) (w 0xea41b280e10d92 0x1ab202dc78f076a 0x114437e870500e6 0x384364844b08a6))) (q (q (w 0x38416286c880e7 0x1ce03983c100b6 0x89c23084750e09 0xb5c35682c30dfa) (w 0x1e3c1b2806f0046 0x1cc29086ab00b6 0x384364805b058a 0x4aa039c3c900b7)) (q (w 0xfc29c83af0746 0x107434d81b3031a 0xa8c35b81ab020a 0x11d4059815b0372) (w 0x111c28c836f0e0a 0xb1c3648b1d02e2 0x16c38180ad0046 0x1cc33981c70d56)))) (q (q (q (w 0x27633989a080e7 0x16c38181138592 0x1d9a039c0730d5a 0xb2436486730b5a) (w 0x4ae02d8703058e 0x11b4355851901fd 0x1ab405680230b42 0xe2c02d87030256)) (q (w 0x1c0c1ea80730dfa 0x238c0ca407380b6 0xa541cd86ab06de 0x185c02d870300e6) (w 0x19cc19b40ff8716 0x3fe039861701fe 0x115403986730781 0x3fc208843100b6))) (q (q (w 0x1aac29083c08257 0x16c22a812b044e 0x11d4208843100e6 0x3fe01180ff0e0a) (w 0x19ca095c6730b91 0x1c0c03983370596 0xb443e5418780b6 0x14140808863159e)) (q (w 0x16741c584a90922 0x11f42cc85cb03f2 0x1e3c008836502de 0x138c0c386c903ea) (w 0xe6c28b86730d56 0x6dc0118357066e 0x29438282950722 0x1c0c07f86ad00e6))))) (q (q (q (q (w 0x6d405b401180b6 0xb5415d82210762 0xed42cc8b170bb6 0x4430c807706ca) (w 0x6dc07f86ad052a 0x16c38180230bba 0xd8a008c0730722 0x27bc24f84410f1e)) (q (w 0x14641b783730da6 0x1bc0db80bb0d56 0x5ec01189a10d5a 0x170438283cb0d92) (w 0x1bf403983910ce6 0x1be02d87030022 0x1bc03bc78f06c9 0x440e386fc80df))) (q (q (w 0xeb418180d8814b 0x290427b81b9056a 0xfa41c680ab0d6e 0x1a5c3d7895907ce) (w 0x1ab42cf836f02a6 0x1aac271851b0d46 0x1b240118149052a 0x1bf454a87050596)) (q (w 0x1cc02d87030722 0x204c052806f0022 0x1c0c16586c90c32 0x1bc00886fd00b6) (w 0x26ac011c1a90023 0x16e2d6865d0582 0x14c0c48b310021 0xdbc20e406f80b2)))) (q (q (q (w 0xcc04340a58906 0x7cc00840338116 0x2e4008408b8222 0x2ae0868a45061a) (w 0x101413288cf05f1 0x102442e8010816f 0x65c2db40b98b2e 0xafc5a281e08177)) (q (w 0x2e421540ff8876 0xf041c880cf0216 0x35c01383bc8173 0x101424a83d2804f) (w 0xaf412e81b48217 0x2e20a4c29d1662 0x1ba441040b98866 0x1bc15f89bd03ba))) (q (q (w 0x14c02c8705053a 0xfe28c838b007e 0x24940ee86730271 0x3740dc86b111da) (w 0xfec087809905ee 0x1be0988835007e 0x1bc41086731379 0x31c084877880df)) (q (w 0x11bc03640dd8132 0x8a2084c2c1057e 0x196c44c410f831a 0x19cc050810482a7) (w 0x1fec1998794830f 0xfec049838b01c2 0x62603784511042 0x65633980a10355))))))) (q (q (q (q (q (q (w 0x15143bc819d09fd 0xef441a80e50b56 0x19cc0c38107007e 0x17340ca81a90e0a) (w 0x1bc22888210126 0x63408c403f8312 0x1ee40c4803f01cb 0x6243dc803f0c56)) (q (w 0x2042fa82f6807f 0x64c00888350052 0xafc47f8295053a 0x5141fd87b90582) (w 0xbdc41a41078372 0x3940b081930ca2 0xfc0dc81070336 0xfec3dc8189028a))) (q (q (w 0xfe03784511042 0xbc00088ed02a5 0x13dc0e480a30dbe 0x138c28c808105ee) (w 0x6e40c28197106a 0x20841fd838b101a 0xfc009806f08a2 0xfec11780928003)) (q (w 0x61c0728138805f 0x1ee401787950ce6 0x114441080e10ff6 0x401f805900de) (w 0xbe06781328003 0x10c401780dd07b9 0xb141c880e10ff6 0x607087fb0002)))) (q (q (q (w 0x275a01fc11706bd 0x43ad85cd0a6a 0x58447f838680df 0x59441040a38f72) (w 0xbec00887790186 0x1ee415f83e30352 0xef404c83b1052a 0xb2c03787950146)) (q (w 0x33e000875b058e 0x34441081650ef1 0xef404c80cf01ae 0xb2c03787950146) (w 0x1be000875b058e 0xb2c03780db1075 0x6aa037c0010eb6 0x2292051c2bb03b6))) (q (q (w 0x962067c31d0aa6 0x180c43a889b04a6 0x3762e684e30f96 0x168429e81c109d5) (w 0x1684176853d142a 0x229c1068aec81cb 0x2d2a083c4e300d6 0xefc3fb41338a72)) (q (w 0x340038010828b 0x1640394007801e 0x3e4011400d80a6 0x6a4243400f8212) (w 0x6000882a8047 0x14e3ce81670ec5 0x6641a9816d01bd 0x1ff40d8880280b3))))) (q (q (q (q (w 0x6000875a80e7 0x2632045ca450115 0xb7c2e840df85b2 0x2de22280b681f3) (w 0x5343b781630f15 0x1e743d387648213 0x54e2638726829b 0xb04115829b021d)) (q (w 0x34088410f857a 0x58e094817f001b 0x12b41f385511611 0x2de5a880b682cb) (w 0x5b62d581770b85 0x1e3c18c810f0765 0x1d5c08d8162821f 0x27404b8791058e))) (q (q (w 0x11d406d84310a2a 0x4663c7811882c7 0x171c2c4858b01fd 0xb1c3b180ff8896) (w 0xb1406d81630ce6 0x2ae22580aa82c7 0x47a004c0090291 0x19cc07f411f82c6)) (q (w 0x47e08f82c50293 0x111c0b1c6731479 0x3208fc11f058a 0x17b459d80bd09b6) (w 0x42006c44b125e 0x131c3ad40bd80a2 0x44e089875082ff 0x44c0c2c6191025)))) (q (q (q (w 0x2c7416486728227 0x47c08987f70eae 0x1fec23a88028227 0x4ae30c812a830f) (w 0x6262bb847502fd 0x69408981870256 0xc5406d4113823e 0x65e164811a832b)) (q (w 0x4ee3c7830b0275 0x4ec0cb84770625 0x5fc23384310c16 0x44c08f819501b6) (w 0x6560c387f68277 0x15da0cdc431032d 0x4ec0bf819b08ea 0x118c0a0417f8226))) (q (q (w 0x17400c8017000a 0xc1c1ed81a9020a 0x3f434682bf043a 0x119c04b811d000b) (w 0x19cc2e1858b02e2 0x1200bc78f0c32 0x1de408e878f02e2 0x5c41082870906)) (q (w 0x5fc33985c30b16 0x110c09d81950c32 0x1e3c08f84670226 0x5e0c48196800b) (w 0x23b4432807101b9 0x3f439b8b1f0da2 0x39408e87910962 0x25c23c846b09c6)))))) (q (q (q (q (q (w 0x208441185cd0a32 0x46c4148825100a 0x65423686190862 0x8ca00cc78f023e) (w 0x106c0e180e30dee 0x223c42983a70206 0x2ab434f86970c86 0x146407e87430092)) (q (w 0x210417880530f3a 0x47414f87631036 0x186404b847308ea 0x1a5c25e405d8f1e) (w 0x15bc0c681ae81cb 0x6e429c81ab0ace 0x214c1d3814180d6 0x3f439d804901ca))) (q (q (w 0x19cc2e1858902e2 0x20d41b785190c32 0x120c3bc878f08da 0x1743ad8287087e) (w 0x170c236859b0032 0x65430c80170ce6 0x1449781130276 0xb02002c11f0862)) (q (w 0x23fc08c8017831a 0x1d5a00cc78f0f16 0x220c0fe405d91ca 0x1e3c0f740e587ce) (w 0x1c2404a834a8227 0x144400240958f1e 0x11f42ac8802800b 0x38408f87fb0ede)))) (q (q (q (w 0x6940ca413b800a 0x112c233813b1652 0x4ee08f800501c2 0x120c3b788f30155) (w 0x3410b87f7022a 0x4ec02380e108ce 0x542002c11f000a 0x105c2f183fd06d6)) (q (w 0x36447885b0832 0x77a055c78f0451 0x1e3c213411f8f1e 0x5463c788008277) (w 0xd2a0bfc78f0f85 0x1e3c47f41898f1e 0x66e3c78692832f 0x3f2090c78f0241))) (q (q (w 0x1e3c1e340fd8f1e 0x6be3c781da833b 0xbf20d9c78f1111 0x1e3c02f41b78f1e) (w 0x4763c7811c80bf 0x12820e0c78f0851 0x1e3c05741c38f1e 0x1663c78058815f)) (q (w 0x28a092c78f0249 0x1ec20740a38f1e 0x9141238033010e 0x2bd41a9832b0312) (w 0xce30e83f5033e 0x1ee14888bf11e9 0x21e0fe871b0911 0x1b4c2a980b11101))))) (q (q (q (q (w 0xb8c16d81650af2 0x60440e84d10542 0x5ac258802b063e 0x59c062402b8b4e) (w 0xbb400640b18962 0x107c49186d306de 0x105a006c5a7144e 0x10fc0ad40c5925a)) (q (w 0x25402c41659042 0x63c29840598332 0x15140c981050a02 0x51a04ac2190142) (w 0xb7c176855307d2 0x2c400688ad0143 0x640b38ad90962 0x17340568087012a))) (q (q (w 0x268440187f70b42 0x1fcc273867301b6 0x11b43a887fb08da 0x11c4267416b8692) (w 0x223c52086d300d6 0x56c0298ad10d6e 0x20a42c580ad115e 0x3cc4d085c31082)) (q (w 0x19cc0b8861901b6 0x14c06d880280a7 0x2b6405081ac80a7 0x12c40588087001a) (w 0x1e5c2e680ad02ce 0x16843ae88111046 0x2b645658ace801b 0x532043c1670962)))) (q (q (q (w 0x2ab438b872b0336 0x6c40ad86971146 0x21c3c880ad06de 0x1342050c5a10bba) (w 0x12c401086d304f2 0x28408d87470362 0x162c457800d0a32 0x4ac30c89a10b86)) (q (w 0x36339843102e2 0x60c29c80df0edd 0x6403587a70bce 0x34c52087170e66) (w 0x1adc45181b9155a 0x56c05986970da6 0x1fdc056894100e6 0x1ff42e685191342))) (q (q (w 0x17742d0800d0ea2 0x140b5867300a6 0x29040a088a6801b 0x59428c836f0d6e) (w 0x268422388351042 0x19cc0b8812b0c32 0xdec51e87fa8033 0x36c14385a10032)) (q (w 0x14218816b001a 0xb243ae400d8ce6 0x54c07e844e8033 0xb243ab80f10166) (w 0x61400cc019037a 0x186400680050a42 0x2514236801880a7 0x1864006800500a6))))))))) (q (q (q (q (q (q (q (q (w 0x6416483ee8033 0x360068315001a 0x5a00cc5211341 0x1d1c04a8119032e) (w 0x1d6c00c87570056 0xd24163803b0ebe 0x229a00bc2c50a42 0x227c3718417054e)) (q (w 0x1d8c17389030e2a 0x2743ab836f01b6 0xb1c3ae85190b4a 0x3400282c5002e) (w 0x24bc08580b6801b 0x26428340178896 0x6f407880b30e66 0x5c3fb87ad0ffa))) (q (q (w 0x5e0a480e10896 0xc1ef8989040d 0x16b41058563119e 0x1dba001c44b080a) (w 0x1ccc4e28099011a 0x33407885cd0166 0x1ff440181bd0006 0x1e2c25887ad034a)) (q (w 0x3842258149002e 0xe0a482c50996 0xc16280e10259 0xe002800d0292) (w 0x1da002c3fb0c61 0x2452006c04f00aa 0xfac00bc38b0a3a 0x147434740198096)))) (q (q (q (w 0xfac0b480168057 0xcc403a404b8096 0x14e0be8018809f 0x5d423e849b112d) (w 0x1ce03787fa80ab 0x1d63af80e10ffd 0x1de3b180e11005 0x2363ae80e10ff9)) (q (w 0x1d6204ec60d0289 0x27c41940a1802a 0x24c31c8828813f 0x270a058c0e1013e) (w 0xfa448940b78192 0x12c39340cd88f2 0x1d1a025c75101fa 0x16206fc78b01c2))) (q (q (w 0x1d9c3fc40f18c36 0x3f633985ad0006 0x3f2085c4ad01c9 0xb24001881f058e) (w 0x12423880c481fb 0x146417780a50906 0x20b43bb873906de 0x115423680f10066)) (q (w 0x1fe430c812b02e2 0x1044001809f01ea 0xb1c33980fd015a 0x186440140a58592) (w 0x19cc16680f18c16 0x45207ec00301ea 0xb3204ec0fd013a 0x3f633980f50006))))) (q (q (q (q (w 0x414027800f0231 0x15c05e400f8306 0x1ccc41c800f801e 0x2ea027c76f135e) (w 0x1ff418c805b0cba 0x1464432848b08fe 0xfac58f89150da2 0xe2c254804902f2)) (q (w 0x15a4176891c80af 0x814038854f00d2 0x216c36887230f7e 0x215436283e507d2) (w 0x59c49e89a70d7e 0x13c0c1878b01d2 0xc1c580570e66 0x1ffc3f985a10ce6))) (q (q (w 0x29425485cd0152 0x3f430c87f70ff6 0x11b4016404f813a 0xb6001812b089a) (w 0x185c01688870fed 0x1912016c673009e 0x138c1b785190092 0x143bd87290716)) (q (w 0x170c2c582930a72 0x173402c846d0066 0x29404985a70ce6 0x3d4095845502e2) (w 0x283a002c0030822 0x1ac435b838b008a 0x250411d84e30a32 0x143f9816d0ffa)))) (q (q (q (w 0x29401680ad07f6 0x219403d8700800b 0x12a40ac86b10a12 0x1fec2e684190cee) (w 0x1430b8619030e 0x4bc04983fb015a 0x294001802d0b4e 0x1a002c2c9058e)) (q (w 0x44c3bd400787e6 0xb630c846d0f2e 0x16b4339800504cd 0x3c03140338c16) (w 0x3ac166400f82ba 0x1d1c28a8762808b 0x1d4430c80448093 0xc00286730996))) (q (q (w 0x19cc0028273137a 0x9d424981a6809f 0x1be4087884b037e 0x141408584790d42) (w 0x1d144d7800f0202 0xb9c2d0803b0ebe 0xcc25480550b9a 0xe2c2658673008a)) (q (w 0x26f400180050142 0x1402782730ce6 0x3c4de8048801f 0x13c13980450c16) (w 0x132c00280030ce6 0xce05b876e801f 0x2bc1c780190e4d 0x44c01082bd0536)))))) (q (q (q (q (q (w 0x28425487510c32 0x22a022c003000a 0x1fc18c815d1196 0x69440180330cc2) (w 0x12a402280e108a2 0xce00180050142 0x5740c880190e65 0x293c5b04045821a)) (q (w 0x4c368825a8093 0x2c0ee80110056 0x12407780ed0582 0x164401d80830e8a) (w 0xd3425482bd053a 0x2e010835302ba 0x1dc2b0804b0e89 0xaf414d81510016))) (q (q (w 0x1864010846d011a 0x28425480750ea2 0x2e00280df0006 0x15843b780c90089) (w 0x38422881a51006 0x12a401980df0016 0xc00280a104e6 0xb14007400b801e)) (q (w 0x11340b1400b8016 0x11c00180050002 0xc002800b0002 0x1417a8756801f) (w 0x140058001001e 0x8140a3400b8006 0x1c8c07c85730bc6 0x1afc362885b0c52)))) (q (q (q (w 0xfec2d386210b9a 0x14050809308ea 0x224a007c00b0006 0x11d41c5800f0952) (w 0xc00280a10126 0x185c0b6400f8016 0xc002800f0002 0x77412789248027)) (q (w 0x14642e1858b057e 0x4c3ae836f09c6 0x2c1fd81cb0ce6 0x3c00086170142) (w 0x1d42005c003000a 0x11c005401388da 0xc002800f0002 0x1602380008007))) (q (q (w 0x2e2005c003005d 0x492007c00308a2 0x6a4048402b8012 0xa54012803f0146) (w 0xbe0018177022e 0xbc16581c31005 0x13ec001800f0ec6 0xc14c8060805f)) (q (w 0x4e40d781f28067 0xc8a01fc1a90356 0x1b44074892110ca 0x3341c082af0aea) (w 0x12a4388810b0202 0x11f40b7838b0b9a 0xcc01f8010808b 0x75c1cc8117004a))))) (q (q (q (q (w 0x4c2019c003052a 0x104408d80a10056 0xfe001829503ae 0xaa019c1770065) (w 0xae00182950886 0x1d14024c0d507b9 0xcd41cc84a900aa 0xac02380010716)) (q (w 0x3c017829503ae 0xc01982cb007e 0xfc0078012807f 0xac0e187f8801f) (w 0xfc019829503ae 0x1243b740138006 0x1fcc28e804d008a 0xcc017839908da))) (q (q (w 0xc0078013007e 0x3c0e187fa801f 0xc0198047007e 0x4440068238801f) (w 0x1043b781730e66 0x4a41b8800302ba 0x4e001815d0896 0x1e72015c093013d)) (q (w 0xbe00187430382 0xaca019c003070d 0xc06a403f8006 0x12600180c28083) (w 0xb3a025c00301ad 0xc1c8404f8006 0x166001839680af 0xa5202dc0030731)))) (q (q (q (w 0xc04440618006 0x1a6001831080c7 0xeb2038c003073d 0xc1d840758006) (w 0x1ee00183b680ef 0xef203fc0030771 0xc1b340838006 0x22e00183368113)) (q (w 0xf3a046c003023d 0xc1f140918006 0x28600183fe813b 0x104a052c003080d) (w 0xc20a40a98006 0x2be001813a815b 0xcf205bc0030479 0xc21640b98006))) (q (q (w 0x2f6001830e8177 0x88a061c003085d 0xc0c540c98006 0x3560018622819b) (w 0x117206bc00308b5 0xc21a40df8006 0x3be001812081db 0xf7207cc0030339)) (q (w 0xc0e240fd8006 0x42e0018486820b 0x74a00ec0030039 0xc02f410d8006) (w 0x44600183c080bf 0xf2a089c003043d 0xc03241158006 0x46600181f480cb))))))) (q (q (q (q (q (q (w 0xdca05fc003017d 0xc212411f8006 0x31e00180c68243 0x342095c0030605) (w 0xc08b40d18006 0x6e001801a822f 0x92096c00302c1 0xc01140258006)) (q (w 0xe00180268047 0x2142013c0d10021 0xca068c3f9134a 0x63404a80ab05a6) (w 0x18400781770146 0xca012c025022e 0x9ca04acacf0632 0x28e00780250596))) (q (q (w 0x1a055c0c701f9 0xdb2003c08507e2 0x28c3d6875b08ea 0x65a042c4fb0226) (w 0x3c3a389b1016e 0x42c04e81b50f5a 0x16c042803301fa 0x26c2042c335004a)) (q (w 0x2740cb81b5016e 0x16c03d80330216 0x21205bc025001e 0x92042c0250596) (w 0xfa042c085008e 0x9201fc09905b2 0x2482060c0850182 0x12a40658475007e)))) (q (q (q (w 0x24c2e6806100b6 0x3f6049859f007f 0x3f401280850009 0xb2c00d80c10146) (w 0xdc0a34005804a 0x1a642ea823504ae 0x95445685ef10ca 0x12c436886d515b2)) (q (w 0x167c2e680d302ce 0x200c0ca87fb0ea2 0x139c06483490f5a 0x9428e800f0fee) (w 0xde00287f9000a 0xdc3c587ad016d 0x42201bc0050ff2 0x48c01f87510156))) (q (q (w 0x16c1cd86170ff6 0x1fdc01b80930b3e 0xfe002878b001e 0x1ec1c580990ced) (w 0xfc049859f00b6 0xdc09781950ff6 0x11c002800f0fee 0x42002c46d004a)) (q (w 0x282007c0490096 0x102c220401185b2 0x18401082bc804b 0xfe04c80cc806f) (w 0x1e2013c0bf004d 0x1e2024cb0b0a66 0x12e2ce853b10be 0x19202dc519020d))))) (q (q (q (q (w 0x1e6052817f026e 0x15c01180270199 0x9e02080cc8047 0x65c019404180ae) (w 0x16a042c077025a 0x1a6c52086d311e2 0x1adc44783e911da 0x1b6c2d183750d62)) (q (w 0x206c3c08991014e 0x284c07882f11082 0x13a02dc0050226 0x10c1e68add0d02) (w 0xec08d875d0e8a 0x1400d85cd016a 0xb4c1ce8b428077 0x11042cc80330216))) (q (q (w 0x127c3cb83f9010a 0x1841e6836d1402 0x15c411877b014e 0xc6c2e6809715f2) (w 0x146408f404f800a 0x13443ba86d306de 0x216002831b079a 0xcec067822b04dd)) (q (w 0x19bc3488865032e 0x1c643878033021e 0x4f44818adb07d6 0x1dd407387910096) (w 0x12c418d80b5100a 0x12e00285cd010a 0x227c3718b130209 0x195c15c89030e2a)))) (q (q (q (w 0x12b42518add074a 0x1dc417580fa8127 0x1c7c06740a386ba 0x138c28c811f0126) (w 0xe84481409386de 0x10c05180928157 0xec02780850096 0x173405a80970036)) (q (w 0x1da01dc0050636 0x228c0dc871712ba 0x1dbc05384f30166 0xec3fe87f70ea2) (w 0x25c02d85cd0636 0x268407f85c30b8e 0x14011867300ae 0xafc0d4800e8077))) (q (q (w 0x207a021c06100f6 0x1b6409f804309e6 0x240c38a8717113e 0x137c1bc859d08fa) (w 0x5441687590eee 0x8c01d87f9013e 0x1eca01dc00500ae 0x120c05540118022)) (q (w 0x1d6c011877905d6 0x19cc4d080ff1042 0x1441588350b3a 0x36c01d87fb050e) (w 0xee33981148047 0xc09240238046 0x110c056844300c2 0x31c0664003800a)))))) (q (q (q (q (q (w 0x94003404380ae 0xe439381b700ce 0x65c0da8035007a 0x42c04e8421065e) (w 0x1d1c34b849f0066 0x44c1b68011012a 0x1d741b7851b00ba 0x2f2003c0050eae)) (q (w 0x6e40dd80b308ce 0x1c403f80750132 0x6c00380690c16 0x15c16587570eba) (w 0x1400180430046 0xe41428134800f 0x2740cb81b5006a 0x1e2c019810b019a))) (q (q (w 0x2ab406983e50e66 0x47c34b86d30f5e 0xdbc06481871006 0x1ff43a887f70a36) (w 0x8c02b8043000e 0x2b3a003c0050006 0x33418c805f1572 0x3d4089801b0066)) (q (w 0x1c7c18c80d0804b 0xdbc00880fb0066 0x112c02b80248023 0x9605d860b012e) (w 0x127c4e0800d0875 0x50c26887330f16 0x47c34b86d30842 0x4c3fb876f06de)))) (q (q (q (w 0x44c04b80250ffa 0x2ec09485170c16 0x1407a844b01fe 0x2744d881b4801b) (w 0x1c006810b019a 0x1e001802300ae 0x1ac233813300b9 0x108434b88530142)) (q (w 0x120428d836f0e4e 0x3843ab875d0c32 0x2c7a006c0050256 0x20a4258803315c6) (w 0x47403c87370f22 0x4e09586190902 0x1d404382370375 0x11d430c802d0112))) (q (q (w 0x1402b88410636 0x16641418440804b 0x26417b821d07f2 0xb60d981b90376) (w 0x18404480750152 0x37c0938af9004a 0x3400980570256 0x44a006c079000a)) (q (w 0xd3416c806315b2 0x1d1c0d0815d051a 0x11dc0908021011a 0x1d743a286190b46) (w 0x1c00680e10eae 0x4e00280230006 0x25c414831b010d 0x22406c4021800a))))) (q (q (q (q (w 0x840318025814a 0x2343c881a1051a 0x38430c81210012 0x4c0018007001a) (w 0xa3404340218046 0x2340d087970067 0x384420831b0242 0x43201ac005012e)) (q (w 0x29c05981b9013a 0x1c5c17040398f02 0x56c0fc80dd1146 0x1e3407b876511e2) (w 0x21c36986eb0e3e 0xe42e6811f0092 0x2340d0815d051a 0x138c1b785a30242))) (q (q (w 0x38402b8619006a 0x25c011851d016a 0x1c0098003001a 0x92009c0210046) (w 0x2603180e10012 0xc003800d0026 0x10c18240038046 0x1e00187fb0046)) (q (w 0x2c41084830021 0x156400e85cd05d6 0x8c41a851b0896 0xc00387790ff6) (w 0x8c3fd8305000a 0xb403a40078006 0x35c03080790112 0x15c093812b01be)))) (q (q (q (w 0x2084011883515f2 0xc00386191026 0x1abc1f6400d800a 0x8341188b0b01c6) (w 0x23b434d8a410206 0x1aec35886b70c86 0x120c03e84f3018a 0x1e54143815d0342)) (q (w 0xf140908009011a 0x20841b7800d0ef2 0x18643ad8813009a 0x138c28d800701c2) (w 0x8c0018835101a 0x38401b4003800a 0x1e4c01981a0800f 0x1864046882d0b3a))) (q (q (w 0x23c08c877708fa 0x543ac82cb0ff2 0xc04f882b0046 0xb2c3fc8121000a) (w 0xc01180150eb2 0x2618c814e8007 0x19cc30580eb01e5 0x7a006c2730226)) (q (w 0xcc420085d3052e 0x18409380af0726 0x6a4028806c8023 0x13440088091001e) (w 0xf9c24581830da2 0xaf404d831902be 0x5ec03084e30a32 0x200c42088431036)))))))) (q (q (q (q (q (w 0x10c401580570952 0xc06d80050ce6 0xc218802b001a 0x3406d8156801b) (w 0xaf2006c0030862 0x263ae80610012 0x19cc4de80050952 0x1dec1c580548023)) (q (w 0x1bb40f14013800a 0x3c32f87210052 0xc6404886a11096 0xaf407284e30202) (w 0x1dc43be85190716 0x4c2ce8863079a 0x12a40bd804100c2 0x442e685dd00ae))) (q (q (w 0x10e40aa86c0801f 0x1b44486803109ba 0x122c390870f0d2a 0x124418c85511096) (w 0x18428c838b057a 0x1ff43f987ff0b3a 0xc2548011001e 0x3e00680050b9a)) (q (w 0x1ff2008ca0d04e5 0x9cc23a80111126 0x32a008c0050952 0x11540884013807e) (w 0x10c4339801101ea 0x36006800f0006 0x98c0d182690ad5 0x3bc0cb81b704c2)))) (q (q (q (w 0x119c1f280bd01da 0x122c36884d109aa 0x1c9c03082bd0632 0x182c02980c30036) (w 0xc254811315fe 0x3e00682cb001a 0x3e00780c91005 0xc254800b0011)) (q (w 0x341658005001e 0x114013876e8013 0x146c0058751009a 0x3c00487fd0fe6) (w 0x1402b800d0006 0x9cc00d80128013 0x15c00680030596 0x654449400b8012))) (q (q (w 0x2c3fe80c90fee 0x1400184a90012 0x19421180a48013 0x2a407489fa8017) (w 0xc6419f802f0916 0x13425482bd0032 0x234005815d00c2 0xec30c80570296)) (q (w 0x2421880b1000e 0x1143bd400b8006 0x134408851d0232 0x90c2b5400d800a) (w 0xcfc0c483e500ee 0xaf400b854f0172 0x147c02b84a90922 0x1864046815d00c2))))) (q (q (q (w 0x1c01d800d009a 0x115402b814a800f 0x2c003843101c2 0xa003c0030012) (w 0x192004c00700de 0x1fec06a814b0846 0x1c41d80590012 0xc00380728013)) (q (w 0x1e540ee82248017 0x2154476893d124a 0x10c40038001106a 0x3600280610006) (w 0x407488af0f29 0x15aa007c0610862 0x9dc13081b906b6 0x40c04c80f90106))) (q (q (w 0x1b7c55483e5001e 0x134006863f0d2a 0x184046803b02ba 0x1864271838b0a32) (w 0xc21880010016 0x1c41a80090b3a 0x3c0404001800a 0x208441a80030016)) (w 0x600280070002 0x185c02386730115 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2654837 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,(R u57 Z2076 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z400,Z1222,Z2347,Z3583⟩,⟨(R u28 Z579 28),Z1537,Z2590,Z3833⟩,⟨Z805,(R Z1761 u100 100),(R u57 Z2928 57),Z3959⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),Z2150,Z3318⟩,⟨Z466,Z1296,Z2383,Z3661⟩,⟨(R Z665 u69 69),(R u63 Z1569 63),(R u124 (R u120 Z2684 120) 124),Z3883⟩,⟨Z825,(R (R u36 Z1843 36) u44 44),(R u57 Z2953 57),Z3982⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4146,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1108 85),(R (R Z2222 u75 75) u123 123),Z3433⟩,⟨Z492,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R Z2429 u127 127),Z3719⟩,⟨Z722,Z1640,(R Z2777 u56 56),Z3913⟩,⟨Z901,(R u37 Z1911 37),(R u124 (R Z3099 u123 123) 124),Z4007⟩⟩,⟨⟨Z247,(R u85 Z1168 85),(R u101 Z2316 101),Z3512⟩,⟨Z511,Z1510,Z2487,Z3776⟩,⟨Z780,(R u101 (R u65 Z1692 65) 101),(R u120 Z2902 120),Z3935⟩,⟨(R u51 Z946 51),(R u101 Z1998 101),Z3167,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u121 Z2100 121),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z404,(R u120 Z1226 120),Z2359,Z3614⟩,⟨(R (R Z612 u75 75) u92 92),Z1541,(R u51 Z2606 51),Z3861⟩,⟨Z809,(R u51 (R u36 Z1771 36) 51),(R u121 Z2933 121),Z3964⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),Z2166,Z3325⟩,⟨Z473,Z1305,(R u63 Z2388 63),Z3668⟩,⟨Z677,(R u91 Z1584 91),(R u37 (R u21 Z2710 21) 37),Z3896⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),(R u124 (R u121 Z2973 121) 124),Z3988⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1112 85),Z2256,Z3447⟩,⟨Z498,(R u28 Z1408 28),(R Z2434 u127 127),Z3735⟩,⟨Z737,Z1648,(R u120 Z2794 120),Z3920⟩,⟨Z921,(R u101 Z1936 101),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4017⟩⟩,⟨⟨Z288,Z1180,Z2330,Z3522⟩,⟨Z519,Z1515,Z2562,Z3784⟩,⟨Z786,Z1712,(R u120 Z2908 120),Z3942⟩,⟨(R u91 Z979 91),(R u36 Z2022 36),(R Z3182 u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),Z2117,(R u120 Z3304 120)⟩,⟨(R u1 Z411 1),Z1235,Z2369,Z3619⟩,⟨(R (R Z616 u75 75) u92 92),Z1545,(R u51 Z2617 51),Z3874⟩,⟨Z814,(R (R Z1814 u100 100) u115 115),(R u121 Z2941 121),Z3970⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),Z2170,Z3333⟩,⟨Z477,(R Z1336 u92 92),(R u63 Z2392 63),Z3707⟩,⟨Z697,(R u91 Z1596 91),(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R u121 Z2977 121),Z3996⟩⟩,⟨⟨Z173,(R u21 Z1133 21),(R u124 Z2265 124),Z3460⟩,⟨Z502,(R u21 Z1449 21),(R (R Z2458 u44 44) u64 64),Z3758⟩,⟨Z760,Z1656,(R u63 (R u51 Z2823 51) 63),Z3925⟩,⟨Z925,(R u37 Z1961 37),(R u57 Z3112 57),Z4023⟩⟩,⟨⟨Z309,Z1213,Z2336,Z3551⟩,⟨(R Z533 u27 27),Z1520,Z2567,Z3791⟩,⟨Z791,(R u36 Z1727 36),(R u57 Z2915 57),Z3947⟩,⟨Z992,(R u120 Z2047 120),Z3200,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R Z2140 u44 44),(R u124 (R u120 Z3308 120) 124)⟩,⟨Z459,(R u121 Z1271 121),Z2377,Z3654⟩,⟨(R Z639 u5 5),Z1553,(R u51 (R u36 Z2650 36) 51),Z3879⟩,⟨Z819,(R u36 Z1830 36),(R (R u121 Z2945 121) u123 123),Z3975⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3380⟩,⟨Z486,(R u91 Z1378 91),Z2413,Z3713⟩,⟨Z713,Z1609,Z2753,Z3908⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R u121 Z2981 121),Z4000⟩⟩,⟨⟨Z181,(R u85 Z1156 85),Z2299,Z3496⟩,⟨Z507,Z1500,Z2464,Z3762⟩,⟨(R Z775 u75 75),(R u37 (R u1 Z1666 1) 37),(R u120 Z2886 120),Z3930⟩,⟨Z932,(R u101 Z1986 101),(R u121 Z3138 121),Z4028⟩⟩,⟨⟨Z336,(R u120 Z1218 120),Z2343,Z3568⟩,⟨Z567,Z1530,Z2583,Z3816⟩,⟨Z795,Z1755,(R u57 Z2924 57),Z3952⟩,⟨(R u28 Z1003 28),Z2064,Z3207,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,(R u57 Z2080 57),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z401,(R u120 Z1223 120),Z2348,Z3598⟩,⟨(R Z587 u44 44),Z1538,Z2591,Z3835⟩,⟨Z806,(R Z1762 u100 100),(R (R u57 Z2929 57) u59 59),Z3961⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),Z2156,Z3319⟩,⟨Z469,(R u28 Z1299 28),(R u63 Z2385 63),Z3663⟩,⟨(R Z669 u69 69),(R Z1574 u27 27),(R u120 Z2686 120),Z3885⟩,⟨Z826,(R (R u36 Z1844 36) u44 44),(R u57 Z2954 57),Z3983⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4158,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1109 85),(R u124 Z2252 124),Z3439⟩,⟨Z495,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z2431 u127 127),Z3721⟩,⟨Z723,Z1641,(R u120 Z2790 120),Z3916⟩,⟨Z903,(R u37 Z1913 37),(R u124 (R (R Z3100 u92 92) u123 123) 124),Z4008⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1169 85),(R u101 Z2317 101),Z3515⟩,⟨Z513,Z1511,(R u57 (R u51 Z2490 51) 57),Z3778⟩,⟨Z781,(R u101 (R u65 Z1698 65) 101),(R u120 Z2903 120),Z3938⟩,⟨(R Z957 u27 27),(R u101 Z2000 101),(R Z3179 u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u121 Z2102 121),(R u124 (R u120 Z3301 120) 124)⟩,⟨Z405,(R u120 Z1227 120),Z2361,Z3615⟩,⟨(R Z613 u75 75),Z1542,(R u51 Z2607 51),Z3866⟩,⟨Z810,(R u51 (R u36 Z1773 36) 51),(R u121 Z2934 121),Z3966⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4124,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,Z2167,Z3327⟩,⟨Z474,Z1313,Z2389,Z3670⟩,⟨Z678,(R u91 Z1585 91),(R u37 (R u21 Z2716 21) 37),Z3897⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),(R u124 (R u121 Z2974 121) 124),Z3990⟩⟩,⟨⟨(R u36 Z160 36),Z1128,(R u124 Z2259 124),Z3449⟩,⟨Z499,(R u28 Z1411 28),Z2435,Z3742⟩,⟨Z747,(R Z1653 u92 92),Z2797,Z3921⟩,⟨Z922,(R u101 Z1937 101),Z3105,Z4019⟩⟩,⟨⟨Z290,Z1182,Z2332,Z3524⟩,⟨Z521,Z1516,Z2563,Z3786⟩,⟨Z787,(R u36 Z1723 36),(R u120 Z2909 120),Z3943⟩,⟨(R Z985 u115 115),(R u36 Z2029 36),Z3183,Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R Z1040 u92 92),Z2135,(R u120 Z3305 120)⟩,⟨(R u65 Z440 65),(R u57 Z1254 57),Z2372,Z3620⟩,⟨(R Z617 u92 92),Z1546,(R (R u51 Z2618 51) u59 59),Z3875⟩,⟨Z815,(R u36 Z1819 36),(R u121 Z2942 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3337⟩,⟨Z478,(R Z1337 u92 92),(R u63 Z2394 63),Z3708⟩,⟨Z701,(R Z1603 u127 127),(R u101 (R u85 Z2742 85) 101),Z3903⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),(R u121 Z2978 121),Z3997⟩⟩,⟨⟨Z175,(R u21 Z1140 21),(R u124 Z2268 124),Z3462⟩,⟨Z503,(R u85 Z1475 85),(R Z2459 u64 64),Z3759⟩,⟨(R Z771 u75 75),(R Z1657 u92 92),(R u63 (R u51 Z2824 51) 63),Z3926⟩,⟨Z927,(R u37 Z1962 37),(R u63 (R u57 Z3117 57) 63),Z4024⟩⟩,⟨⟨Z331,(R u120 Z1215 120),Z2340,Z3563⟩,⟨(R Z536 u27 27),Z1521,Z2571,Z3792⟩,⟨Z792,(R u36 Z1728 36),(R u57 Z2916 57),Z3948⟩,⟨(R u28 Z994 28),(R u120 Z2053 120),Z3204,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1061 85),(R Z2141 u44 44),(R u124 Z3309 124)⟩,⟨Z460,(R u121 (R u91 Z1274 91) 121),Z2379,Z3656⟩,⟨(R Z643 u5 5),(R u63 Z1557 63),(R u51 Z2651 51),Z3880⟩,⟨Z820,(R u36 Z1831 36),Z2946,Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),(R (R Z2219 u75 75) u123 123),Z3412⟩,⟨Z488,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2415,Z3715⟩,⟨Z718,(R Z1630 u64 64),Z2770,Z3909⟩,⟨Z896,(R u37 Z1907 37),(R u121 Z2982 121),Z4001⟩⟩,⟨⟨Z184,(R u85 Z1157 85),(R u101 Z2304 101),Z3500⟩,⟨Z508,Z1501,Z2471,Z3763⟩,⟨(R Z776 u75 75),(R u37 (R u1 Z1672 1) 37),(R u120 Z2892 120),Z3931⟩,⟨Z934,(R u101 Z1987 101),(R Z3155 u127 127),Z4029⟩⟩,⟨⟨(R Z352 u69 69),Z1219,Z2344,Z3569⟩,⟨(R u28 Z568 28),Z1532,Z2586,Z3817⟩,⟨Z796,Z1756,(R u57 Z2925 57),Z3953⟩,⟨(R u28 Z1006 28),(R u57 Z2067 57),Z3208,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4081,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R u121 Z2093 121),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z402,(R u120 Z1224 120),Z2354,Z3611⟩,⟨Z604,Z1539,Z2592,Z3840⟩,⟨Z807,Z1765,(R u121 Z2931 121),Z3962⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1069 85),Z2164,Z3321⟩,⟨Z471,(R u28 Z1300 28),Z2386,Z3665⟩,⟨(R Z670 u69 69),(R u91 Z1580 91),(R u124 Z2688 124),Z3886⟩,⟨Z827,(R u37 (R Z1888 u5 5) 37),(R u57 Z2955 57),Z3984⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4159,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1110 85),Z2253,Z3445⟩,⟨Z496,(R u28 Z1405 28),(R Z2432 u127 127),Z3722⟩,⟨Z724,Z1642,(R u120 Z2792 120),Z3918⟩,⟨Z904,Z1931,(R u124 (R (R Z3101 u92 92) u123 123) 124),Z4013⟩⟩,⟨⟨Z284,(R u85 Z1170 85),Z2325,Z3517⟩,⟨Z516,Z1512,(R Z2537 u115 115),Z3780⟩,⟨Z783,(R u101 (R u65 Z1703 65) 101),(R u120 Z2906 120),Z3940⟩,⟨(R u91 Z967 91),Z2011,(R Z3180 u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4085,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R u121 Z2106 121),(R u124 Z3302 124)⟩,⟨Z406,(R u120 Z1228 120),Z2365,Z3616⟩,⟨(R (R Z614 u75 75) u92 92),Z1543,(R (R u51 Z2615 51) u59 59),Z3868⟩,⟨Z811,(R u51 (R u36 Z1775 36) 51),(R u121 Z2939 121),Z3967⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4125,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1077 21),Z2168,Z3328⟩,⟨Z475,Z1331,(R u63 Z2390 63),Z3672⟩,⟨Z693,Z1587,(R u37 (R u21 Z2719 21) 37),Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),(R u124 (R u121 Z2975 121) 124),Z3991⟩⟩,⟨⟨(R u36 Z161 36),Z1129,(R u124 Z2261 124),Z3454⟩,⟨Z500,(R (R u28 (R Z1416 u27 27) 28) u60 60),(R (R Z2456 u44 44) u64 64),Z3746⟩,⟨Z748,(R Z1654 u92 92),Z2799,Z3922⟩,⟨Z923,(R u101 Z1938 101),(R u63 (R u57 Z3106 57) 63),Z4020⟩⟩,⟨⟨(R Z298 u69 69),Z1199,Z2333,Z3525⟩,⟨Z525,Z1518,Z2565,Z3787⟩,⟨Z789,(R u36 Z1724 36),(R u120 Z2910 120),Z3944⟩,⟨Z989,(R Z2035 u56 56),(R Z3184 u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1041 u92 92),(R Z2138 u44 44),Z3306⟩,⟨(R u65 Z441 65),(R u121 (R u91 Z1265 91) 121),Z2374,Z3652⟩,⟨Z618,Z1550,(R (R u51 Z2620 51) u59 59),Z3876⟩,⟨Z816,(R u36 Z1821 36),(R u121 Z2943 121),Z3972⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨Z479,(R Z1338 u92 92),(R u63 Z2399 63),Z3710⟩,⟨Z708,Z1606,(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u121 Z2979 121),Z3998⟩⟩,⟨⟨Z178,(R u21 Z1142 21),(R Z2271 u100 100),Z3467⟩,⟨Z504,(R u85 Z1482 85),(R (R Z2460 u44 44) u64 64),Z3760⟩,⟨(R Z772 u75 75),(R Z1658 u92 92),(R u120 Z2842 120),Z3927⟩,⟨Z928,(R u37 Z1969 37),(R u63 (R u57 Z3118 57) 63),Z4025⟩⟩,⟨⟨Z334,Z1216,Z2341,Z3564⟩,⟨Z565,Z1527,Z2577,Z3810⟩,⟨Z793,Z1729,(R u57 Z2917 57),Z3950⟩,⟨(R u28 Z997 28),(R u120 Z2057 120),Z3205,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),Z2142,(R u120 Z3310 120)⟩,⟨Z463,(R u121 (R u91 Z1277 91) 121),Z2380,Z3658⟩,⟨Z645,(R u63 Z1562 63),(R u51 (R u36 Z2657 36) 51),Z3881⟩,⟨Z822,(R (R u36 Z1839 36) u44 44),(R u57 Z2951 57),Z3979⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R (R Z2220 u75 75) u123 123),Z3424⟩,⟨Z489,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2421,Z3716⟩,⟨Z719,Z1634,Z2771,Z3910⟩,⟨Z898,(R u37 Z1908 37),(R u124 Z3090 124),Z4002⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1166 85),(R u101 Z2310 101),Z3501⟩,⟨Z509,Z1504,Z2474,Z3764⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u120 Z2897 120),Z3932⟩,⟨Z936,(R u101 Z1995 101),Z3158,Z4032⟩⟩,⟨⟨Z353,Z1220,Z2345,Z3570⟩,⟨(R u28 Z571 28),Z1533,Z2588,Z3823⟩,⟨Z797,Z1758,(R u57 Z2926 57),Z3955⟩,⟨Z1012,(R u57 Z2070 57),Z3209,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u121 Z2096 121),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z403,Z1225,Z2356,Z3613⟩,⟨Z606,Z1540,Z2593,Z3854⟩,⟨Z808,(R u36 Z1770 36),(R u121 Z2932 121),Z3963⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),Z2165,Z3322⟩,⟨Z472,(R u28 Z1302 28),Z2387,Z3666⟩,⟨Z671,Z1582,(R u124 (R u120 Z2691 120) 124),Z3895⟩,⟨Z830,(R u101 Z1889 101),(R u57 Z2956 57),Z3987⟩⟩,⟨⟨Z158,(R u85 Z1111 85),(R u124 Z2255 124),Z3446⟩,⟨Z497,(R u28 Z1406 28),(R Z2433 u127 127),Z3724⟩,⟨Z730,Z1646,(R u120 Z2793 120),Z3919⟩,⟨Z920,(R u101 Z1932 101),(R u124 (R (R Z3102 u92 92) u123 123) 124),Z4014⟩⟩,⟨⟨Z287,(R u85 Z1171 85),Z2329,Z3521⟩,⟨Z517,Z1513,Z2541,Z3782⟩,⟨Z784,(R u101 (R u65 Z1704 65) 101),(R u120 Z2907 120),Z3941⟩,⟨(R u91 Z970 91),(R u36 Z2016 36),(R Z3181 u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u92 92),Z2112,(R u124 Z3303 124)⟩,⟨(R u1 Z408 1),Z1229,Z2366,Z3618⟩,⟨(R (R Z615 u75 75) u92 92),Z1544,(R (R u51 Z2616 51) u59 59),Z3873⟩,⟨Z813,Z1809,(R u121 Z2940 121),Z3968⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1079 21),Z2169,Z3331⟩,⟨Z476,(R Z1335 u92 92),Z2391,Z3691⟩,⟨Z694,(R u91 Z1591 91),(R u37 (R u21 Z2720 21) 37),Z3900⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R u124 (R u121 Z2976 121) 124),Z3995⟩⟩,⟨⟨Z172,(R u21 Z1130 21),Z2262,Z3458⟩,⟨Z501,(R (R u28 (R Z1418 u27 27) 28) u60 60),(R Z2457 u44 44),Z3756⟩,⟨Z749,(R Z1655 u92 92),Z2806,Z3923⟩,⟨Z924,(R u37 Z1959 37),(R u57 Z3111 57),Z4021⟩⟩,⟨⟨Z308,(R Z1205 u56 56),Z2335,Z3550⟩,⟨Z530,Z1519,Z2566,Z3789⟩,⟨Z790,(R u36 Z1726 36),(R u120 Z2911 120),Z3946⟩,⟨(R u28 Z991 28),(R u120 Z2045 120),Z3187,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4093,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2139 u44 44),(R u124 (R u120 Z3307 120) 124)⟩,⟨(R Z455 u75 75),(R u121 Z1268 121),Z2375,Z3653⟩,⟨Z625,Z1551,Z2647,Z3878⟩,⟨Z817,(R u36 Z1824 36),(R u121 Z2944 121),Z3973⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨Z480,(R Z1340 u92 92),(R u63 Z2401 63),Z3712⟩,⟨Z710,(R u28 Z1607 28),(R u101 (R u85 Z2746 85) 101),Z3907⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1901 101),(R u121 Z2980 121),Z3999⟩⟩,⟨⟨Z179,(R u21 Z1144 21),Z2276,Z3491⟩,⟨Z505,(R u85 Z1488 85),(R (R Z2461 u44 44) u64 64),Z3761⟩,⟨(R Z773 u75 75),Z1659,(R (R Z2858 u115 115) u127 127),Z3929⟩,⟨Z929,(R u101 Z1985 101),(R u121 Z3137 121),Z4026⟩⟩,⟨⟨Z335,(R u120 Z1217 120),Z2342,Z3566⟩,⟨Z566,Z1529,Z2579,Z3813⟩,⟨Z794,Z1732,(R u57 Z2923 57),Z3951⟩,⟨(R u28 Z1000 28),(R Z2059 u100 100),Z3206,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),(R Z2143 u44 44),Z3317⟩,⟨Z465,Z1288,Z2382,Z3660⟩,⟨Z647,(R u63 Z1563 63),(R u36 Z2663 36),Z3882⟩,⟨Z823,(R (R u36 Z1842 36) u44 44),(R u57 Z2952 57),Z3981⟩⟩,⟨⟨⟨Z141,Z4143,Z141,Z141⟩,(R u85 Z1107 85),(R (R Z2221 u75 75) u123 123),Z3432⟩,⟨Z491,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2426,Z3718⟩,⟨Z720,Z1635,(R Z2776 u56 56),Z3912⟩,⟨Z899,(R u37 Z1910 37),(R u124 Z3095 124),Z4006⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1167 85),(R u101 Z2311 101),Z3505⟩,⟨Z510,Z1507,Z2486,Z3775⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),(R u120 Z2898 120),Z3934⟩,⟨(R u51 Z943 51),(R u101 Z1997 101),Z3166,Z4035⟩⟩,⟨⟨Z360,(R u120 Z1221 120),Z2346,Z3582⟩,⟨(R u28 Z573 28),Z1536,Z2589,Z3830⟩,⟨Z804,(R Z1760 u100 100),(R u57 Z2927 57),Z3956⟩,⟨Z1016,(R u57 Z2074 57),Z3210,Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
