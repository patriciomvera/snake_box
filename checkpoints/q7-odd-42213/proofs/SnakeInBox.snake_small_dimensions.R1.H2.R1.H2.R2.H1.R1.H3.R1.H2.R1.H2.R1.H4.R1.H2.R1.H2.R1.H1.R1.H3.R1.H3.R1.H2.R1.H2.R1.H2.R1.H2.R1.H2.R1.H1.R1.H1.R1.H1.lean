import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2607348 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953460905) (lf 972894631594852500) (lf 3309867)) (node (lf 6493974569610265067656) (lf 1548349) (lf 123709890928797) (lf 3244399)) (node (lf 122606352326807) (lf 1459208065542299652) (lf 57731273269289) (lf 1474612)) (node (lf 819750800968704134) (lf 15906480325) (lf 16577781943) (lf 819750800968704134))) (node (node (lf 11074183301) (lf 1482805) (lf 8191327264458147414166) (lf 3277119)) (node (lf 117110136283269) (lf 139100906021021) (lf 12913148743045081579550) (lf 3416479)) (node (lf 4362346525) (lf 56629748359175) (lf 16040911023) (lf 138551351017536)) (node (lf 483373) (lf 13893165199) (lf 139105000063196) (lf 483373))) (node (node (lf 13355901063) (lf 11437512780695877238806) (lf 1117012018962530504) (lf 3244363)) (node (lf 100615985488019) (lf 1564735) (lf 123709890961617) (lf 98966515908636)) (node (lf 123708011454609) (lf 40136939708425) (lf 1007699) (lf 126458870415456)) (node (lf 11611185293) (lf 14027432081) (lf 3293443) (lf 11611185293))) (node (node (lf 9887797121270329483268) (lf 16711688361) (lf 68725718605909) (lf 3342685)) (node (lf 102815008792731) (lf 4362592305) (lf 129757540286628) (lf 1294366)) (node (lf 25841275035655) (lf 972891882211819656) (lf 8121131093) (lf 25841275035655)) (node (lf 16040452263) (lf 14430134419) (lf 3522841) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 1466419) (lf 52232641372183) (lf 3309875)) (node (lf 7674638256168252833928) (lf 35738221977645) (lf 139103053717709) (lf 3359091)) (node (lf 8191210140627843104910) (lf 14295834821) (lf 2072813) (lf 117659958689846)) (node (lf 57727112241161) (lf 1695823) (lf 16712122584) (lf 57727112241161))) (node (node (lf 2617319431) (lf 1387172460461703204) (lf 9076798001593970114710) (lf 3178821)) (node (lf 3691175955) (lf 106115557073053) (lf 123710025162911) (lf 3309953)) (node (lf 6509830161) (lf 127007486189767) (lf 16040960177) (lf 126457259802696)) (node (lf 1532079) (lf 8781650092566125265038) (lf 139104060407996) (lf 1532079))) (node (node (lf 4899020807) (lf 12819292311) (lf 8255152219) (lf 3375445)) (node (lf 118208171532423) (lf 34638576148511) (lf 1013431976714764448) (lf 116558702215196)) (node (lf 29139809902597) (lf 12101424440460528091144) (lf 679987) (lf 136354877866086)) (node (lf 8707709976289488437388) (lf 15101206673) (lf 3482023) (lf 8707709976289488437388))) (node (node (lf 112710479093893) (lf 136352328220840) (lf 53332555767837) (lf 3342687)) (node (lf 120409073901723) (lf 11806208975238779502624) (lf 108203214782563847118798886) (lf 116559507521576)) (node (lf 56627600613383) (lf 181425459019852) (lf 7852433461) (lf 56627600613383)) (node (lf 1450033) (lf 12544308438262509879364) (lf 3227941) (lf 1450033)))) (node (node (node (lf 4630814725) (lf 3959873587) (lf 12618104419007622332438) (lf 3506485)) (node (lf 14161240211) (lf 68723570810925) (lf 8265136760400524181660) (lf 3408249)) (node (lf 2214846493) (lf 13758931077) (lf 16980484269) (lf 138550679928886)) (node (lf 10920940888539839889416) (lf 6375989319) (lf 16846119099) (lf 10920940888539839889416))) (node (node (lf 4765048839) (lf 12685058213) (lf 123709622509769) (lf 3293511)) (node (lf 5838725143) (lf 139100905971885) (lf 1843297) (lf 98965710602256)) (node (lf 106113677910173) (lf 127007083520135) (lf 130857723101360) (lf 123159530176596)) (node (lf 7315267629) (lf 14027448521) (lf 8120967233) (lf 7315267629))) (node (node (lf 4899086345) (lf 12282405033) (lf 16846135515) (lf 3539285)) (node (lf 963857191810515078) (lf 106115691372719) (lf 1859683) (lf 98966650126366)) (node (lf 12148088997) (lf 114912455614661) (lf 2023635) (lf 2031736)) (node (lf 7449485359) (lf 6107603027) (lf 3178765) (lf 7449485359))) (node (node (lf 113810124972175) (lf 12685107355) (lf 123709890978005) (lf 3539297)) (node (lf 6936696433977169445004) (lf 12953559217) (lf 1108016365720846534) (lf 138549740404776)) (node (lf 10847144907794660253702) (lf 14631420108) (lf 8121147447) (lf 10847144907794660253702)) (node (lf 11879702697) (lf 1531287651155091524) (lf 3326247) (lf 11879702697)))) (node (node (node (lf 13221568645) (lf 12550840499) (lf 119311441649815) (lf 3473719)) (node (lf 117110136283283) (lf 106115557187741) (lf 53332690034775) (lf 3539321)) (node (lf 6509830175) (lf 47834058006599) (lf 139104127393965) (lf 117660629778496)) (node (lf 97318121808009) (lf 16040730831) (lf 8389369917) (lf 97318121808009))) (node (node (lf 10134610055) (lf 1499191) (lf 136904298930389) (lf 3490121)) (node (lf 47832446984211) (lf 9298023808194401697964) (lf 6510321697) (lf 136349106503696)) (node (lf 123708011454623) (lf 1035941177416278150) (lf 958547) (lf 123159664394326)) (node (lf 11879686309) (lf 123709085556937) (lf 3195139) (lf 11879686309))) (node (node (lf 110512261111943) (lf 16711606441) (lf 16846119067) (lf 3490135)) (node (lf 153933775552520) (lf 105015642808479) (lf 15906414757) (lf 116558836432926)) (node (lf 12148056197) (lf 972891882211819716) (lf 1859795) (lf 12148056197)) (node (lf 11879702695) (lf 14430150867) (lf 3375385) (lf 11879702695))) (node (node (lf 927837191354310790) (lf 16845889723) (lf 121510733455517) (lf 3408231)) (node (lf 8117414157133615890572) (lf 1613893) (lf 1108016365720617126) (lf 109963242962996)) (node (lf 127004935774343) (lf 14027432133) (lf 16712130791) (lf 127004935774343)) (node (lf 11879686313) (lf 119311307415701) (lf 3162411) (lf 11879686313))))) (node (node (node (node (lf 141838207991812) (lf 11879653521) (lf 990909030104334484) (lf 3326251)) (node (lf 7674566190327676371080) (lf 35738222026805) (lf 139103322218701) (lf 3285391)) (node (lf 122606218076311) (lf 1459212463857246212) (lf 66527500509225) (lf 105565330604086)) (node (lf 1035923583082487942) (lf 13758931085) (lf 16577650871) (lf 1035923583082487942))) (node (node (lf 13221666949) (lf 1387141674136125476) (lf 9076798002144061571222) (lf 3350935)) (node (lf 810733704834072708) (lf 106115557138605) (lf 123710025195735) (lf 3441021)) (node (lf 6509830173) (lf 56630687948871) (lf 16040714415) (lf 1572928)) (node (lf 163831125229612) (lf 16040845519) (lf 139105000063164) (lf 163831125229612))) (node (node (lf 13356032135) (lf 11437512784544503480342) (lf 1117015867454554312) (lf 3260747)) (node (lf 118208171532435) (lf 35738356244535) (lf 123709890961569) (lf 100066027552796)) (node (lf 864779649745649808) (lf 57729259986953) (lf 1007667) (lf 136354475212896)) (node (lf 15906218149) (lf 15101206729) (lf 3326211) (lf 15906218149))) (node (node (lf 9887797121271134789636) (lf 105565331554472) (lf 51133398294557) (lf 3211615)) (node (lf 120407194837147) (lf 4362592289) (lf 15839297700) (lf 98967321215016)) (node (lf 56628003282983) (lf 972891882211803272) (lf 8121131061) (lf 56628003282983)) (node (lf 16040583343) (lf 14698569875) (lf 3244315) (lf 16040583343)))) (node (node (node (lf 9798992004) (lf 3691421747) (lf 12618104422856248672326) (lf 3375413)) (node (lf 5570224147) (lf 35738221977629) (lf 121510330736797) (lf 3506547)) (node (lf 8191210140627843072142) (lf 117111478853765) (lf 1941709) (lf 123157516910646)) (node (lf 57727112224777) (lf 5436465223) (lf 2056315) (lf 57727112224777))) (node (node (lf 4764803079) (lf 1387172460931489828) (lf 123709622509781) (lf 3293509)) (node (lf 5838659603) (lf 139101174472877) (lf 123710025097375) (lf 85771570872336)) (node (lf 6510092321) (lf 113812943986823) (lf 15973843152) (lf 136352864600136)) (node (lf 12483674284) (lf 1712209) (lf 8389599329) (lf 12483674284))) (node (node (lf 2751537157) (lf 12282290327) (lf 6376087635) (lf 3391829)) (node (lf 118209782210711) (lf 11732417495893935505438) (lf 1013431976714698912) (lf 136349911810076)) (node (lf 1315075283132653572) (lf 12101532526851584983048) (lf 111830139851395718072385586) (lf 138553901154406)) (node (lf 1433647) (lf 8265082710607389065360) (lf 3514795) (lf 1433647))) (node (node (lf 918828891648401540) (lf 4228358203) (lf 68725718556749) (lf 3408225)) (node (lf 51131384602653) (lf 12953575613) (lf 108203214755541699262988326) (lf 123156577386536)) (node (lf 56628540203047) (lf 1695949) (lf 2023543) (lf 56628540203047)) (node (lf 26941189333009) (lf 1531274456545771588) (lf 3309861) (lf 26941189333009)))) (node (node (node (lf 9463472261) (lf 3691405331) (lf 12618104422856248573974) (lf 3522869)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 9298167940976811278492) (lf 3449251)) (node (lf 53328528793629) (lf 14295801989) (lf 15906480301) (lf 1490998)) (node (lf 10920940892388331929608) (lf 7449862223) (lf 138555311210682) (lf 10920940892388331929608))) (node (node (lf 10134560903) (lf 12148056213) (lf 136904298930391) (lf 3342663)) (node (lf 3691175943) (lf 139100905971869) (lf 53332690051105) (lf 100065222246416)) (node (lf 123705863954589) (lf 127008023109831) (lf 15973613744) (lf 126458065109076)) (node (lf 4094009381) (lf 15101206735) (lf 1729450434685042752) (lf 4094009381))) (node (node (lf 40134926016521) (lf 16711606453) (lf 14832853147) (lf 3359063)) (node (lf 153933775552520) (lf 106115691372703) (lf 23757373539) (lf 100066161770526)) (node (lf 11342749829) (lf 119311039013063) (lf 2056419) (lf 2064508)) (node (lf 4228243495) (lf 5704933395) (lf 3244301) (lf 4228243495))) (node (node (lf 96217938911367) (lf 16845873339) (lf 139103322218715) (lf 3309923)) (node (lf 8117288054694580748428) (lf 12953559201) (lf 1108016365720846502) (lf 1376296)) (node (lf 10847144912193109417990) (lf 5436448837) (lf 7986798679) (lf 10847144912193109417990)) (node (lf 106114751783057) (lf 119311307530437) (lf 3408169) (lf 106114751783057)))) (node (node (node (lf 10000375941) (lf 12148170899) (lf 135804250415255) (lf 3506487)) (node (lf 99516339626117) (lf 139101174472891) (lf 53332690001999) (lf 3187075)) (node (lf 35736342749201) (lf 56630151028807) (lf 1957999) (lf 123158187999296)) (node (lf 11342749833) (lf 14027448463) (lf 114852565098911132447113276) (lf 11342749833))) (node (node (lf 11208351879) (lf 11437260579116744491030) (lf 136903762026697) (lf 3539273)) (node (lf 47832447049751) (lf 9298023808194401697948) (lf 12986944728738600452128) (lf 1179664)) (node (lf 106113677893777) (lf 1035945575865442438) (lf 958515) (lf 126458199326806)) (node (lf 12685025453) (lf 14027432137) (lf 3227907) (lf 12685025453))) (node (node (lf 110512261111941) (lf 12953493673) (lf 9224371956933029675162) (lf 3539287)) (node (lf 18790744072) (lf 860289795624386718) (lf 15839543492) (lf 126454441230366)) (node (lf 810742502202318980) (lf 7969930299079227113608) (lf 1859763) (lf 810742502202318980)) (node (lf 16040468655) (lf 14698586323) (lf 3408153) (lf 16040468655))) (node (node (lf 26939175837705) (lf 12550824091) (lf 139103053766813) (lf 3457383)) (node (lf 1302559) (lf 46734412161093) (lf 9076870067985174806694) (lf 123157382692916)) (node (lf 127005875364007) (lf 14832771277) (lf 16712130775) (lf 127005875364007)) (node (lf 106114751766673) (lf 121510330671253) (lf 3195179) (lf 106114751766673))))) (node (node (node (node (lf 1106053) (lf 12953460881) (lf 990910679573102740) (lf 3178801)) (node (lf 7674638256168252850316) (lf 33539064504349) (lf 123709890863261) (lf 3342703)) (node (lf 7010483411371519295630) (lf 117111747322053) (lf 1941613) (lf 109963377180726)) (node (lf 1384489) (lf 15906611405) (lf 2039929) (lf 1384489))) (node (node (lf 13221798021) (lf 11363716799950764785700) (lf 9076770979996205891734) (lf 3522881)) (node (lf 1237015) (lf 106115557138589) (lf 123710025195679) (lf 3539325)) (node (lf 53328528777233) (lf 12027736546106405347334) (lf 131407076245678) (lf 116561655005256)) (node (lf 1433773) (lf 14966972559) (lf 139104999932092) (lf 1433773))) (node (node (lf 1122313) (lf 12282388647) (lf 1794139) (lf 3293515)) (node (lf 118209782145171) (lf 35738356211759) (lf 123709622460577) (lf 105563585773596)) (node (lf 1351717) (lf 44535120437257) (lf 811091) (lf 138553498501216)) (node (lf 12684992653) (lf 123709085524113) (lf 3350935) (lf 12684992653))) (node (node (lf 95118293082253) (lf 136351657132200) (lf 53332555767885) (lf 3244383)) (node (lf 120409073885339) (lf 4362575905) (lf 1892455) (lf 100066832859176)) (node (lf 30239321546759) (lf 647245) (lf 8389566549) (lf 30239321546759)) (node (lf 16040452239) (lf 981902380739747986) (lf 3522845) (lf 16040452239)))) (node (node (node (lf 1089541) (lf 3959857203) (lf 12617996332616565440534) (lf 3391797)) (node (lf 10134659219) (lf 68723839311925) (lf 139103053717661) (lf 3252619)) (node (lf 8191210140077751713934) (lf 13490495621) (lf 1941677) (lf 126456051843126)) (node (lf 10920688686960707141640) (lf 6376005711) (lf 16980599003) (lf 10920688686960707141640))) (node (node (lf 2617434119) (lf 12148170917) (lf 119311441764553) (lf 3342661)) (node (lf 2080563207) (lf 139101174472861) (lf 122610245099679) (lf 86871082516496)) (node (lf 87046201075363972919820304) (lf 127008023060679) (lf 15973843120) (lf 1638472)) (node (lf 3288703013) (lf 53331750363153) (lf 8389599297) (lf 3288703013))) (node (node (lf 4899020805) (lf 9076653868811560468630) (lf 14967087323) (lf 3424597)) (node (lf 118209782145159) (lf 106115691405495) (lf 1013431976446263456) (lf 1277980)) (node (lf 1315079681447600132) (lf 12101532530700077023240) (lf 2056439) (lf 1884262)) (node (lf 3288719399) (lf 1728595) (lf 3547567) (lf 3288719399))) (node (node (lf 918828892453707908) (lf 12819341499) (lf 68725718556701) (lf 3490145)) (node (lf 10478020867438799962124) (lf 12953575601) (lf 127008828350631) (lf 126455112319016)) (node (lf 56628540137479) (lf 1794253) (lf 8121147495) (lf 56628540137479)) (node (lf 35737416572945) (lf 1531287651155091538) (lf 3211559) (lf 35737416572945)))) (node (node (node (lf 10000343173) (lf 11289668611578937106450) (lf 119311441748167) (lf 3359031)) (node (lf 99516339626131) (lf 95509714830349899919622172) (lf 9298154428528259072156) (lf 3473785)) (node (lf 2214846481) (lf 954875284611965060) (lf 16980484301) (lf 109964048269376)) (node (lf 10920940892388331913224) (lf 14027448519) (lf 2072701) (lf 10920940892388331913224))) (node (node (lf 11208302727) (lf 103915996881045) (lf 136903762043081) (lf 3408201)) (node (lf 5838659591) (lf 139100905906333) (lf 6510338129) (lf 105562780467216)) (node (lf 106113677910161) (lf 127008023044231) (lf 15839396016) (lf 138552693194836)) (node (lf 3020201997) (lf 123709085573265) (lf 3162371) (lf 3020201997))) (node (node (lf 4899282953) (lf 12953510057) (lf 14967070875) (lf 3408215)) (node (lf 18790744086) (lf 106115691307167) (lf 1892579) (lf 105563719991326)) (node (lf 12148121765) (lf 114912455614601) (lf 2056403) (lf 12148121765)) (node (lf 3154436111) (lf 6107619411) (lf 3522833) (lf 3154436111))) (node (node (lf 113811198828687) (lf 12819325107) (lf 123709890977949) (lf 3342691)) (node (lf 8117414157133615939732) (lf 12953460897) (lf 1071983720075411622) (lf 100067638165556)) (node (lf 127005338443943) (lf 6241755205) (lf 7986798647) (lf 127005338443943)) (node (lf 12953460911) (lf 121510599237829) (lf 3457321) (lf 12953460911)))) (node (node (node (lf 11074117765) (lf 12550856883) (lf 122609976533143) (lf 3522871)) (node (lf 117108525670533) (lf 103916399665309) (lf 53332690001951) (lf 3219847)) (node (lf 53328528793617) (lf 56630687899719) (lf 201218077605934) (lf 126456722931776)) (node (lf 11879653513) (lf 14966972615) (lf 139105067049149) (lf 11879653513))) (node (node (lf 13355835527) (lf 11437512784544503578662) (lf 136904298930377) (lf 3162443)) (node (lf 47832446984199) (lf 9298010295745849426076) (lf 123710025212121) (lf 86871887822876)) (node (lf 123705863938193) (lf 1646665) (lf 974931) (lf 136353804124246)) (node (lf 15906250925) (lf 15101206733) (lf 3252619) (lf 15906250925))) (node (node (lf 110512261177481) (lf 16711688373) (lf 1810525) (lf 3178845)) (node (lf 10404369013426501148690) (lf 1581121) (lf 15839543460) (lf 136350046027806)) (node (lf 1368103) (lf 936859236700815496) (lf 1126035161941164210) (lf 1368103)) (node (lf 12819226791) (lf 14295916691) (lf 3473689) (lf 12819226791))) (node (node (lf 82209907429028706310520840) (lf 16845856923) (lf 123709890928845) (lf 3539303)) (node (lf 52231030448159) (lf 46734143692805) (lf 66527500755017) (lf 136351522422836)) (node (lf 127005338427527) (lf 15906513101) (lf 16712130743) (lf 127005338427527)) (node (lf 12953460909) (lf 990910679573217476) (lf 3244331) (lf 12953460909))))) (node (node (node (node (lf 1204357) (lf 7084346957107568115856) (lf 1761367) (lf 3309873)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 139103322218653) (lf 3482023)) (node (lf 8191210140627843104918) (lf 13758963909) (lf 200118431744044) (lf 116560447045686)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 1693419988264583272) (lf 22542605918217))) (node (node (lf 1105927) (lf 1387172460931489842) (lf 9076798002144061472918) (lf 3547567)) (node (lf 2080563219) (lf 139101174472885) (lf 123710025162959) (lf 3383707)) (node (lf 4362346513) (lf 118211393167559) (lf 16040960209) (lf 123158724870216)) (node (lf 1532077) (lf 16040714383) (lf 1139548160517701820) (lf 1532077))) (node (node (lf 2751537159) (lf 12819292327) (lf 6376104027) (lf 3342667)) (node (lf 100615985488007) (lf 35738356211743) (lf 1013431976714764496) (lf 109961632350236)) (node (lf 29140078370853) (lf 57729259970569) (lf 811059) (lf 1835104)) (node (lf 15906349229) (lf 14027399313) (lf 3416479) (lf 15906349229))) (node (node (lf 112710479126669) (lf 136352328237224) (lf 68725987057749) (lf 3318163)) (node (lf 102815008776339) (lf 4362477601) (lf 108203214782563847118798918) (lf 109962437656616)) (node (lf 56628540153895) (lf 745549) (lf 8389566517) (lf 56628540153895)) (node (lf 8781505959783715618958) (lf 1744981) (lf 3211553) (lf 8781505959783715618958)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 12618104422856248672278) (lf 3424565)) (node (lf 12013723795) (lf 33538661785629) (lf 139103053652125) (lf 3375481)) (node (lf 1318945) (lf 14295867589) (lf 16980484301) (lf 136351656640566)) (node (lf 10920940892388331929636) (lf 7449747535) (lf 16980598971) (lf 10920940892388331929636))) (node (node (lf 4764917767) (lf 103915996995749) (lf 136903762043093) (lf 3227975)) (node (lf 3691241495) (lf 103915996946589) (lf 1008928926708908190) (lf 92368640737296)) (node (lf 88521357631633) (lf 118210990497927) (lf 130857723101360) (lf 117661971955796)) (node (lf 4094042157) (lf 123709085573321) (lf 8389402689) (lf 4094042157))) (node (node (lf 2751602697) (lf 12953510069) (lf 14832853203) (lf 3490133)) (node (lf 819742003734659206) (lf 106115691405471) (lf 1013430876934635680) (lf 92369580261406)) (node (lf 11611218085) (lf 12101532530700077006856) (lf 2023651) (lf 138555109113976)) (node (lf 4228259887) (lf 5839167571) (lf 3383707) (lf 4228259887))) (node (node (lf 96217938927759) (lf 12685107379) (lf 105181121531399715726917660) (lf 3514795)) (node (lf 103914654638229) (lf 12953575585) (lf 131407143297191) (lf 136350717116456)) (node (lf 10846928735012546469894) (lf 1794255) (lf 8121147479) (lf 10846928735012546469894)) (node (lf 11215908654132681342992) (lf 1531287650685304900) (lf 3309863) (lf 11215908654132681342992)))) (node (node (node (lf 11074084997) (lf 12282405043) (lf 122610110881943) (lf 3408183)) (node (lf 117108525670547) (lf 106115557187765) (lf 1826911) (lf 3506553)) (node (lf 4362346527) (lf 1630279) (lf 16980484269) (lf 116561118134336)) (node (lf 11879653543) (lf 14966989007) (lf 8389615677) (lf 11879653543))) (node (node (lf 13355786375) (lf 846776247694688404) (lf 123709622493385) (lf 3457353)) (node (lf 5838921751) (lf 7084401006900703232156) (lf 6510338081) (lf 109960827043856)) (node (lf 123705863954577) (lf 963883583378350214) (lf 958563) (lf 1736788)) (node (lf 7315234853) (lf 14027448465) (lf 3187075) (lf 7315234853))) (node (node (lf 110510650499207) (lf 16711688375) (lf 14698569883) (lf 3473751)) (node (lf 18790662152) (lf 105015911309471) (lf 15235326117) (lf 109961766567966)) (node (lf 11611185285) (lf 119311039013061) (lf 2056371) (lf 11611185285)) (node (lf 7449468967) (lf 5839151123) (lf 3277079) (lf 7449468967))) (node (node (lf 927837190414786694) (lf 12819325083) (lf 139103053766869) (lf 3359079)) (node (lf 8117414157133615939724) (lf 869299194305052832) (lf 1108012517094375590) (lf 105565196386356)) (node (lf 127005875314855) (lf 7315497029) (lf 7986667575) (lf 127005875314855)) (node (lf 11879702673) (lf 121510599237781) (lf 3522857) (lf 11879702673)))) (node (node (node (lf 13221601413) (lf 12282388627) (lf 9076798002144061571270) (lf 3277117)) (node (lf 117110136348821) (lf 139100906021045) (lf 12913153249393756454942) (lf 3391869)) (node (lf 2214830097) (lf 47833655336967) (lf 16040911055) (lf 136352327729216)) (node (lf 792726454291169416) (lf 16040714439) (lf 139104127525053) (lf 792726454291169416))) (node (node (lf 11208417415) (lf 11437512784544503578646) (lf 1008925627905638600) (lf 3195211)) (node (lf 84023517546408279781031942) (lf 9298023808193998979228) (lf 123710025212065) (lf 92369446043676)) (node (lf 123708011454621) (lf 44535120453701) (lf 974899) (lf 1753174)) (node (lf 12684992677) (lf 123709085556881) (lf 3260675) (lf 12684992677))) (node (node (lf 756683911430455428) (lf 16711590057) (lf 53332555817045) (lf 3277149)) (node (lf 87421711769747) (lf 35738356260897) (lf 15168209060) (lf 138549069316126)) (node (lf 30239724216359) (lf 972888033719779464) (lf 8389599349) (lf 30239724216359)) (node (lf 11745419407) (lf 14698602707) (lf 3490073) (lf 11745419407))) (node (node (lf 97317584773257) (lf 9224227824150620029082) (lf 139103322218709) (lf 3309933)) (node (lf 52231030431767) (lf 46734412128261) (lf 66527500754985) (lf 138550545711156)) (node (lf 127005875298439) (lf 14832738501) (lf 16577781975) (lf 127005875298439)) (node (lf 11879686289) (lf 990910679573217428) (lf 3260715) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a3aac31d0815 0x14f42064757879e 0x173c329840d8826 0x104e24e80d90bb2) (w 0x89a3acc49d0819 0x194a3adc20b0ad2 0x151c120475d8d4e 0x172c33d861b09d6)) (q (w 0x103432b86590b92 0x15dc18e850102ce 0x172e35386148b93 0x35411f86158bb2) (w 0x1a8434f475f8416 0x1d8605b80d48d3f 0x16343b1c5090b41 0x1d9e3ae85d88ecb))) (q (q (w 0x1da629f8549081d 0x1dae05d820b047d 0x109a3b6c3cf07d9 0xc9c210c4210aa2) (w 0xc2c2004427894e 0xa2c113476f8142 0x1dce2a485390ee3 0x1cd23acc0b10eb1)) (q (w 0xa9c2d147758a12 0x1de62a685a08eef 0x1d1439081390dbd 0xb3c16a81aa8e43) (w 0x194c3538648859f 0x158420583ef0ca7 0x1a242a54745879e 0x1a4c30745cf8b9e)))) (q (q (q (w 0x19ec34386568c1f 0x1a262e5860a8caf 0x19b23bdc6a10c95 0x1a4c326466d8cde) (w 0xc1618283fc8c9b 0xd82349c56f0e89 0x82c11447458786 0x8ac29d82228efb)) (q (w 0x8ae2bd873e8447 0x19123bfc5090b51 0x68c1b486010cce 0x1e0e04c800a8f03) (w 0xfae1f5853907e1 0xfc60d185c50c05 0x180e30686a10d21 0x18323c2c58f0355))) (q (q (w 0x143c2d447878d42 0x19bc308448f891e 0x193a3c5c64f0f13 0x1dec348464f8cde) (w 0x19de35386768f1b 0x14b2353c5090a55 0x15241f7478f8a12 0x180630081a28f23)) (q (w 0xdc23c9c39f0a49 0x133c1ce844d06fe 0x7e429a4795899a 0x171c30b47978a22) (w 0x1df4105860d047e 0x1a8a3ccc5710ac6 0x2843c1460f8c1e 0x1e0e18484008143))))) (q (q (q (q (w 0x17ca3cdc5790b11 0x137a3cec60d0d42 0x16442ae479f8612 0x1e8e2a482268f43) (w 0x16ea3d2c43b0b11 0xc2fe87a78d1a 0xa7c15881aa8f53 0xc3d386408f57)) (q (w 0x82c11247a786d2 0x192c35086348f5b 0x38c23d845a8c6b 0x1ec6105823c8f5f) (w 0xad615082b50355 0x24a2e1c5c50b85 0x8742ae421b8436 0x196633786588b8b))) (q (q (w 0x18a418047b38c36 0xda431e83018b6e 0x15a423483ec8c53 0x1ede28584da8f6b) (w 0xdc23dcc28105ed 0x14cc29683950a26 0x14cc0de852a8f77 0x1efe21785888f7b)) (q (w 0x14ca3b5c5770ed5 0x1ecc12047c186a6 0x1f0e1ca85328f67 0x1f063e087c5866e) (w 0x10c12b818103b2 0x104e05884128f8f 0x1c8a31cc66f0c71 0x13bc3e387c98b5e)))) (q (q (q (w 0x1f023e3c5790b12 0x13bc02187c7032e 0x17823e3c5790b12 0x1f2e06d85e18b9a) (w 0x1f1c3e6c7bf0e6d 0x193435147c78af2 0x1a8e13087c88c9b 0x16ee2de85bb0005)) (q (w 0x82c2dec2570e25 0xfac31a83488f9f 0x1f462ed80da8693 0x2042e3c5c7021e) (w 0x7411480170c1a 0xbe426f814502b6 0xf2c39680550692 0x142c1d58353072a))) (q (q (w 0x77c0ec852d0a66 0x162412b8181034a 0x1bcc1108043062e 0x1f3c27684ef0af2) (w 0x159425885af0e46 0xd263e386a308ce 0x1a8e114854907d9 0x7760ee81d905ed)) (q (w 0x1f1e380825d0f91 0x1f1a3e7c3ab0a65 0x13c06c43498692 0x1f4e1bc83148f8f) (w 0xf7c3d047d5804a 0x17de2e685f68f43 0x6aa30ec5cd0c39 0x173430947d782ea)))))) (q (q (q (q (q (w 0x184e3d481a28b9b 0x8f22fec5fd0345 0x1541a547a98a8e 0x190632083688fb3) (w 0x6aa14bc2970355 0x1712157c2af053a 0x65c0d581810b1e 0x1f6e29987bd03b2)) (q (w 0x13723eec0e308b5 0x1a842ed47df8a12 0x1f5426d460d8c1a 0x10543ef87db0a12) (w 0x10c2bc87530b12 0xcb41f384ed09de 0x1f562b482288d43 0x177431bc6870c6d))) (q (q (w 0x15402886ae8fc3 0x1f8e28b84dc8d5f 0xdec3dd81bb0b51 0x146628c80430fb6) (w 0xa3ddc77b0bb5 0x1a822dbc5b70b6a 0x4ac06a46a18692 0x17d634385f48fb7)) (q (w 0xc042da47e58bba 0x1d9c20843018006 0xf3c2bb80b70ec2 0x1f9e3d984108b6b) (w 0x1fa62bb80b70416 0x1fae1f687bb01a9 0x104a1a4c3490ea5 0x87413f44138232)))) (q (q (q (w 0x15dc16382428fdb 0xd4c27786a68fdf 0x15e41a48589087e 0xd4e25883e70d42) (w 0x8ee121853f0475 0xcda121c0b10da5 0x1f34350c72f0876 0xd4c27780430f86)) (q (w 0x1f02369c5790b12 0x10c0ec86d3080e 0x1b4e2bc858909de 0x1a9a3e1c60d0451) (w 0x101c19b87f1872a 0x10ec39b47f38086 0x13bc2c483530fe6 0x10ec39747f38af2))) (q (q (w 0x1f343e0472f865a 0xd4c2778043032e 0x6aa0cbc5790b12 0x16342c783710a32) (w 0x10fc19984150aba 0x91427684ef0962 0x1a82122c0430302 0x65c122842f0fe2)) (q (w 0x10c36987f30e5e 0x15e42c4835309de 0x9161058240832f 0x2121a9c31309bd) (w 0x1e24113441580ca 0x1f8406c45198bbe 0x1b4e18984048d43 0xff2397c30906c5))))) (q (q (q (q (w 0x37c04947898612 0x65c1a44093812e 0x65e2bb87e681bf 0x15721a4c3d90845) (w 0xae213dc27d04f6 0x77c03b427d84e2 0xa5e151829680ef 0x69e15d81a7057d)) (q (w 0x89a151c3cf0fd1 0x10f42c442b98d12 0x1cda15fc5790577 0x10cc21c873f0546) (w 0x1f12151c3170f36 0x6042c481d90866 0xafc151870104be 0x57402187470e26))) (q (q (w 0xa8e2bc84ef01be 0x7c32585c70105 0xbe418a83ef0032 0x88c3ce818c8b8f) (w 0xa342e384df028a 0x7a410385090ea6 0x1c8c29987bd0a56 0x1cb402a87370ad2)) (q (w 0xdac1ca83a10de6 0x1cfc19b8737079e 0x16242198439087a 0x5ec129870104ae) (w 0x5743a382a302ee 0x13bc27680430af2 0x39c086418d81be 0x1db2073c2d70182)))) (q (q (q (w 0x11b41f642a388da 0x15e426a84f689db 0x1c00280d08b8f 0x18d631a834e81a3) (w 0x192e1ef84a3083d 0x194e3ab865307d9 0x1ade02a804f0d6d 0xa6614c82a90355)) (q (w 0x13ca154c3c306c5 0xee4267479d89aa 0x19342cd47bd8906 0x19ee343867a8c9b) (w 0x1332343c4a90999 0x13223e0c3b3094e 0x13da3e2c4a308ea 0x1a3a3e6c15d062e))) (q (q (w 0xf0c29947e18eba 0xd2621583488fcf 0x1ca23c6c78d07d9 0x1cd2394c50309fe) (w 0x168a3f4c55f0ac2 0xdc27b47f18a12 0x170e2e180028fe7 0x1fd626a857f09ed)) (q (w 0x18923fbc3c30a69 0x157c15146258c4e 0x1fe623f83fe8547 0x1fee285830709b5) (w 0x1ff6155829b0355 0x13b23ffc4d509c1 0x6a415e48018ad2 0x135427842bd834a))))))) (q (q (q (q (q (q (w 0x194e1e786529007 0x1382402c56f0ea1 0x20262d088078aa6 0x109a03bc03b00ed) (w 0x15ec3df44278862 0x202e2b1877c8f7f 0x1d523bec5690ef9 0x2ec3f747558ae6)) (q (w 0x13b62b284ec8fdf 0xa2e0c5c10005 0x16fc00145b98b72 0x16fe2fc81a28007) (w 0x68a2fcc5fb0345 0x182410a41a38bfe 0x17ee31e8368842b 0xda22ffc63f06d1))) (q (q (w 0x19141b446098c86 0xda632383688c7b 0x134a31fc67509a5 0x1a2c2a544d38ce6) (w 0x177e33785de8a97 0x17522f2c6270bc9 0x1a6c2df45d58c4e 0x17ee34d85fa8b7f)) (q (w 0x17e22dcc69d0b71 0x1a742ff45f98d3a 0x17a634685e88bff 0xa313c68d0c5d) (w 0x1a0c0d140038d06 0x182634186088347 0x18c2315c6670c55 0x199c2e0462f8cce)))) (q (q (q (w 0x18c6333863c8b83 0x184a2f8c6230be1 0x89c0a4820f041a 0xf0c39746238446) (w 0x190e2c084f68c7b 0x187411f464582ee 0x163c0fc82b68c8f 0x14242d485a10a6a)) (q (w 0x180e30182268ccf 0x10341eb831f0b75 0xb1c389466f881e 0x19d62d687528ce7) (w 0x131a341c56f0ead 0xf443d3468b8766 0x1eec1f5468d87a6 0x1a76234869b81b6))) (q (q (w 0x1e1c3bd8791044d 0x16940de87848e5f 0x5a430941bd8b52 0x7cc0d5416382c6) (w 0x114044416983f6 0x184e05485ba83f7 0x1eba3c2c5550849 0x12b62c684ad07be)) (q (w 0xe05f80030bad 0x2fe0548213047d 0xfaa2ebc5f50d29 0xb4c37047918022) (w 0x29c06a47af8e26 0x20362c785a4814f 0xc12407c16709d5 0x59412048118912))))) (q (q (q (q (w 0x11c05680d882cb 0x184e05986129027 0x8fa40ac05501b1 0x68c3104817815e) (w 0x2a135c26b0596 0xbda061c0c30192 0x16fc30240c9859e 0x7843d542cb83de)) (q (w 0x73c0e6823a8b7f 0xbe01784ea8c0b 0x139a310c04b01b5 0xb401748198726) (w 0x206e29e8586805f 0x36440ec5e10d31 0x4d4064481f8b0e 0x1692064c6bb0dc2))) (q (q (w 0x100a410c2370aae 0x1541a6482387b2 0x22e04583ec904b 0x1774413c5f50325) (w 0x1f940ca482982ba 0x32c126482b81b6 0x20be10286ba905b 0x212418c0af0481)) (q (w 0x13ca419c071076e 0x64241ac52102f6 0x4d417b483782ce 0x7840d54839840a) (w 0x154c2c784f709e2 0x20ee2d485a50a22 0x20f61d883bb06e1 0x64241fc58f0b45)))) (q (q (q (w 0x18842dd47e58fca 0x64a053c813014e 0x187433e416182c2 0x36430a823a8cfb) (w 0x210622e869a9027 0x210e1ec842f07fd 0x21160fe81f50355 0x203a423c32706e1)) (q (w 0x7840c0480f8aea 0xd62424c4f709e2 0x1002425c3610032 0x334210484d8132) (w 0xf84005432f865e 0x7dc0378084909f 0x1f960ae87e483ef 0x20621fdc3fb046d))) (q (q (w 0xb1c11f48198636 0x18ac33f4851815e 0x5b60b682408c57 0x18042fe85c10c26) (w 0xe3c1c584e68bfb 0x2bc163823a871f 0x17f62ba85fc8c27 0x13ca329c5610ca5)) (q (w 0x1b20c6c4f1031a 0x4e04280870026 0x12ac33fc3af0999 0xe601c807890a7) (w 0x166a03cc39d0675 0xd43f948558a82 0x1fce2858534806b 0xce242bc5170b51)))))) (q (q (q (q (q (w 0x1a0a42cc423073a 0x13f4376485b8176 0x153c26f46ed8dce 0x217e1ed840290bb) (w 0x2186286815509b9 0x13ca431c4d90805 0x137206fc4f101be 0x135426d486589aa)) (q (w 0x21a61ec842490cf 0x1012435c5730ead 0xc74206486d8612 0x15e426a80de90df) (w 0x2ac05a85c281bf 0x19041b4866f10e3 0x21ce2f486408cdf 0xff232bc65709d5))) (q (q (w 0x10dc3c4487587b2 0x21b621b886c8f13 0x16a243bc1d90305 0x40c079487988fe) (w 0xebc26341018202 0xf0c2664103894e 0x112c1f6487b8862 0x2dc208444b888e)) (q (w 0x21fe2e5868e90fb 0xffa440c4d50ab9 0x1622441c3fd0046 0x48c34e48858af6) (w 0x221e3c582268d3b 0x13c2444c3c90995 0x70c0ad488b8652 0x223e15685a8911b)))) (q (q (q (w 0xaac2d148918a12 0x191e323865a9127 0x2256211839d0849 0x225e2bd842f0845) (w 0x132a40bc20b102d 0x10cc2c44899827e 0x227621a85889137 0x137244dc57b1135)) (q (w 0x22862d1889f8462 0x89a451c05101b1 0x2042452c20b0ace 0xd8a408c3d9085a) (w 0x140c2c348a78762 0x224624388909153 0x3d2455c20b044d 0x14d2456c13f054a))) (q (q (w 0xa9c3bf48af8402 0x22ce1ee83fe9163 0x161a45ac509107d 0xf743c148b78ac2) (w 0x22ee26a84de9173 0x168245ec30906b1 0xde41be83fd0aaa 0xdf62bc888086f3)) (q (w 0x22221ac4351109 0x1fc245fc3c100ce 0xe6429648c18502 0xec445e48c38a6a) (w 0x148c29648c5864e 0x21d61848874918f 0x136a464c3df0845 0x223426d48cb8ab2))))) (q (q (q (q (w 0x233e2ac88cd89be 0xff2468c5830499 0x7040ad48d388fe 0x235e3b4824091ab) (w 0x10842118335109d 0x7c4296484f8afe 0x23662d482b50a42 0xd8c1cf80370675)) (q (w 0x15fc19b48db86b2 0x171246ec4f309ea 0x10e42c445c58b02 0x2386012815a91bf) (w 0x1374471c4db037e 0x1dfc2d0855311cb 0xacc36248e78a12 0x13ac0eb816e91d3))) (q (q (w 0x1354322416f89ce 0xebc1dc837091d7 0x23b62b185868773 0xc12477c11101a9) (w 0x20742c3430588fa 0xc7420948f181aa 0x207406d48f380aa 0x1e760bd879c903b)) (q (w 0x219247ac04f01b5 0x19ec27448f78a12 0x21fc12046198c32 0x186c2ef80d48cf7) (w 0x5543f148f98482 0xf64216878291f7 0x23fe1c0831491fb 0x2372480c4670ed9)))) (q (q (q (w 0x36a46ec4f5072a 0xe7c19b4903823e 0x133a322c64509e6 0xf0c21b8481027e) (w 0x241e18488da920b 0x219a484c05501ad 0x12343bf490b87ea 0x243e1cb84ce921b)) (q (w 0x1e72488c2810efd 0xbe4433479d8b02 0x14d41cc85249227 0x9418a49158a5a) (w 0x143c1de8534922f 0x246e23f87889233 0x225a48ec2ad091d 0x10b443a489787b2))) (q (q (w 0x18f621b863c90eb 0xde248fc56f116d 0x10b4462437986f6 0x248623b8764918b) (w 0x40a43ec57710f9 0x15a439741038862 0x194e2b786528e5f 0x13e246bc57711ad)) (q (w 0xda227ac4f50a9e 0x218a27cc45f08ca 0x16942d488210aaa 0x208604f82b3091a) (w 0x1a42376c7290dd9 0x23b2394c8ed0e5e 0x14d2301c5630c06 0x88a431c51103fe)))))))) (q (q (q (q (q (q (q (w 0xa041f6878b8f16 0x248e2d085a308ba 0x1372492c4870d89 0x249e28487f10aa6) (w 0x235a494c3810b51 0x21f246bc5cb0eba 0xc7406b892b8ece 0x245a496c0b700aa)) (q (w 0x24c626e892f86fe 0x132426583c30881 0x3543b387568883 0x1ea63d484e89267) (w 0x35a0e8c1d1039e 0xac42d44935816e 0xc8c3d342b18a22 0x21ae435840b0156))) (q (q (w 0x17fe2ff8663093d 0x198e2b9831d0821 0x2e605c82130481 0x1a0c109c7e1123d) (w 0x1b8424e873e8fc3 0x24de2b88712893b 0x1c262b785710e11 0x1c2438785770e79)) (q (w 0x1ab409286bc8e13 0x44c08e86aa824b 0x243c264411d824a 0xef424284ca824b) (w 0x234e21588d28e7b 0x243e2bf832d0c95 0x89a319c6330649 0x15642014939841a)))) (q (q (q (w 0x2c408b80d89277 0x17042f78170927b 0x1a062dd8680927f 0x24ca4a0c5790e99) (w 0xbda499c577016e 0x151c27449438276 0x1a3c30e86770482 0x31421149458d32)) (q (w 0x14d24a3c3e10b06 0x24a24a4c3c30a12 0x1634248492986fe 0x161a4a5c5a30b52) (w 0x47c35e494d8ae2 0x15b43a646bd822a 0x10824a8c603129f 0xada4a9c84f0672))) (q (q (w 0x13da0d4c1a50352 0x5e62bf8179066a 0x1e9a3b8c5690ee1 0x2dc11f495585f6) (w 0x1a8a4abc20b0aee 0x1a6434885cd0ef6 0x1904313832492b3 0x161c2eb81928c4f)) (q (w 0x256e0b387b08baf 0x35a4aec11501b1 0x59c0c9495f8bc2 0x18442ef88ee92c3) (w 0x25960a084ce92c7 0x18ca46bc0b711ad 0x8c18a46338b86 0x9042a4887c92cf))))) (q (q (q (q (w 0x137447084da92d3 0x25b624084ca92d7 0x25be219843d066d 0x58a469c3d911a5) (w 0x6520b1c20d041e 0xfc4342497180aa 0x10c19c49738a3a 0x25de0a2822292eb)) (q (w 0x35219cc03d0671 0x30404940a98152 0xd3a049c3dd043e 0xa44b4421f80aa) (w 0x188a014c0b70056 0x274369434f828e 0x25a61e485308da7 0x25e602380b501ad))) (q (q (w 0x15bc08b80b111e1 0x182432f846e92f7 0x112c330846e8c13 0x1d74208840b10e2) (w 0xfb41f783750d1e 0x197e348877b079e 0x1b12474c2a711d1 0x1c4a4bec6c3049e)) (q (w 0x7340b9497f849e 0xdc20b9c191032a 0x260e23a8981890a 0x1acc38583c50995) (w 0xe442fd46b38e0a 0x112c237865f0cba 0xf3c1f683ef06ea 0x13e22fdc6910ef6)))) (q (q (q (w 0x12cc24d88f110e2 0xf3c2b083ed0ade 0x197648f86910ef6 0x11c20880310321) (w 0x68410a4047816a 0x11240b985cf029a 0xc6433785ed0bd6 0x16e42e0863f00aa)) (q (w 0x2ac05b88710602 0xdd43ae840b016a 0x18841738194829b 0xc040d0c00f0022) (w 0x53210ac375063a 0xfbc39182150342 0x1784110856107da 0x1a443bd86990bee))) (q (q (w 0x1d741e7856f0816 0x2d4055891f0d1e 0x11743bf41a18fc2 0xf3c2b083ed054e) (w 0x85648f86910ef6 0x2ac0a6831d0601 0xdd43ae840b016a 0x1ebc15282f6829b)) (q (w 0x1c422f5c2dd12fa 0xa8c2f5465f849e 0x65408781e90cbe 0x53400780110c42) (w 0x15841f683ef042a 0x1a642fb85e10442 0x2c405b86910ef6 0x1a3c1e7856f0fc2)))))) (q (q (q (q (q (w 0xda20d0c1a1123e 0x21c41808825071a 0x1c8a10ac4090156 0x17dc008819505ce) (w 0xdd410a8621001e 0x18e41f7844b12f2 0xfb434c85e10d2e 0x1a443bd83cf0ac2)) (q (w 0x17aa173c1a1123e 0x17dc0ca81e9021e 0x1aca2f5c91f0d32 0xb9c2f5811f049e) (w 0x44310810f0966 0x2c410a82fd001e 0x125c34b8639016e 0x17844bc81a10896))) (q (q (w 0xfbc1ba845d0d32 0x1dec1e7856107da 0x18a2173c91f0d22 0x35c1c880550096) (w 0x112c1ba82e70822 0x15bc2b083ed07de 0x1dec34c85e1079e 0x247c347875d0d22)) (q (w 0x16b439141a18342 0x17ae2d8872285cf 0xace3bf82b30d99 0xc020d0c1a10de5) (w 0x18a232fc00f0682 0x35c1c8800f0682 0x3c06d46298822 0x1a642f0865d0966)))) (q (q (q (w 0x1dec1e783ef07da 0x12ce2b0891f0d22 0xdd43ab844b0c51 0x19761e783ed07de) (w 0x68e14a81a30c3d 0x9a214ac5990445 0x1f230fc5850342 0x18040f5819303aa)) (q (w 0x4b422485cf041a 0x19ba031c46f00c6 0x5cc0a3806308c6 0xc7419f831909a6) (w 0x53432f830101b6 0x1a642ea85f70bc2 0x170416e80b1016e 0x17b42f388710cc2))) (q (q (w 0x2ac2db85d10b72 0x1a3c3ae856f0816 0xfbc1ba87e1016a 0x1dec1e7856107da) (w 0x19ba031c91f0d22 0x18c23083010632 0x15841f683ef06ea 0x2d405586910ef6)) (q (w 0xf3c2b7840b0fc2 0x18e48f868f0eba 0xe9403ec4a506e1 0x14541e280130996) (w 0x56c08f88090d62 0xbdc15682ab0d82 0x1bec37c86ff05a6 0x4b608786f50da2))))) (q (q (q (q (w 0x83407581af0345 0xb7409687d50446 0x1c02075c1e908ba 0x6540e680eb052a) (w 0xbe417e80110322 0x12c31083ed07de 0x2c430f8063001a 0xf3c2b087e1016e)) (q (w 0x1a642e685f70bc2 0x68448f86910ef6 0x1d7410a862880c7 0xfbc1ba844b12f2) (w 0x15bc2b083cf07da 0x1a443bd86990bc2 0x247c34b86390d1e 0x68438040eb80c6))) (q (q (w 0x17b42738172825b 0x7343c085f90726 0x8340d78191032a 0x4b43ea82230a8e) (w 0xdd40088409032a 0xfbc225893501ae 0x3ac000804b07da 0xf3c2b7856100c6)) (q (w 0x1a642e685f70bc2 0x1a3c33b86910ef6 0xc641b44001923e 0x2d405588710602) (w 0x197c25c80da80c7 0xfb41f7846501d7 0x1f8420580ab016a 0x17841e7856f0ac2)))) (q (q (q (w 0x1d74348877b0d32 0x4259891f0d1e 0x1afc44886f08003 0xdd4031846308c2) (w 0x77412640638dd6 0x169417b854d037a 0x4b42cc86f0825b 0x1f5411182090502)) (q (w 0x4e416980630022 0x2c437286cf0c3e 0x1f8420580a5016e 0x1d7434c85cd0ade) (w 0xfb41f7845d0d1e 0x1dec1e785610dc6 0x1bac0d0891f0d22 0x4e422040638002))) (q (q (w 0x187c32e80b10d9e 0xf9c3758063092e 0x1a642f0856f080e 0xfb422e868f0eba) (w 0x1dec1e785610002 0x62c2891f0d22 0x102c05580b501d5 0xdd400084b30fc2)) (q (w 0x1dec3ae83ed07de 0x1a64348868f0bc2 0xf3c2b78561123e 0x18e1e183588003) (w 0x3ae17e83190f4d 0x652096c17f09ed 0x2444113414d8362 0xecc1de837082e7))))))) (q (q (q (q (q (q (w 0x1d4a0d0c4cb032b 0x121c36341a38efe 0x142427141af8e4e 0x6f6492871a8363) (w 0xfb41f783750601 0x7564bf8700839b 0x1dfc14089771011 0xc7c07541dd8a12)) (q (w 0x16c43a340eb85f6 0xa5600e88d4842b 0xc060a3828f0445 0x136a19fc55309b5) (w 0x61400043698a9e 0x1e0416485fe8813 0x11063c688ec8593 0x1d4a224c5610e02))) (q (q (w 0x96c000444b8b56 0x11be1e7856f0892 0x1c8a269c50d09b9 0xd9c24f446f88de) (w 0x944000436586ca 0x127e02e835c86cf 0x6c2237c67508dd 0x1a443bd83e905f2)) (q (w 0x15841e78151123e 0x1122000c00108de 0x61e780010ade 0x84e1e7821310f9) (w 0x17843bd875d0cb9 0x247c34c86910d1e 0xfa605d856f0ac2 0x17fa224c1511175)))) (q (q (q (w 0x111c233846b07d2 0x84e10983910002 0x111c2b0897b0bfd 0x7e40d543e98002) (w 0x2dc32e446f83e2 0x88a2dbc56f0ac2 0x23ba172c0db05ca 0x4fc36a45b98162)) (q (w 0x44447845cf8266 0x13322e8c56f0162 0xb5c0d543c5878a 0x95438942d785b2) (w 0x10242eac6f305b3 0x17b6475874c8bcf 0x84e10985e705cd 0x1bcc173c2550e45))) (q (q (w 0x1c4a2f3c7130812 0x4417245f986ce 0x84c2b785fb001e 0x12cc34c85cd0bc2) (w 0x1a443bd83cf07de 0x182109c561123e 0x3b417481b500f6 0x178c12680dd0582)) (q (w 0x16ec2c081770ba6 0x88c273800f0e9a 0x8242a3820d01b6 0x84c3b881210516) (w 0x104405280b50156 0xdd41f483910726 0x17e4380897b07de 0x1dec3ae86770966))))) (q (q (q (q (w 0x18942f085cd0bca 0x247c34c86910d1e 0x15bc2b083cf0bce 0x10243798001088e) (w 0x1d742db40018e26 0x1a4434785e10ef6 0x6000891f0d32 0x21aa030c5610881)) (q (w 0x2dc3f0407b8022 0x3b60ed87aa81bb 0x6aa0dac1bf0b51 0x37416c4213859a) (w 0x1c8c20486f30002 0xba623486cc85cb 0xfa618b831d0bd9 0x37438983670e01))) (q (q (w 0x127c35d43678002 0xbe400780db024e 0x182422283b9039a 0x1cb42588375062e) (w 0x37438983ef07d2 0x158405584090de6 0x16b410a840b0646 0xd9c1e7856f00c2)) (q (w 0x1a443bd868f0eba 0x2d448f86990bc2 0x3e00082e50fc2 0xa2c231807b0445) (w 0x43f080b5001e 0x1a3c3ae86990b9a 0xfbc2b7806106ea 0x1a443bd83cf06ce)))) (q (q (q (w 0x17b42b082e5123e 0x1a3c3ae840b062e 0xf3c06e8713123e 0x102437980010ade) (w 0x3e0e981708003 0x18610088db0fcd 0x255203dc2d10425 0xecc26540ab85fa)) (q (w 0x1d8c284833e81bb 0x73642282f682e3 0x200423682930c99 0x31c060800a8427) (w 0xb960a787e28183 0xdc21b3c52109e5 0x1d821bac3b5077e 0xefe1e783ef0f76))) (q (q (w 0x133a1f4c65710f9 0x148c29844098792 0x1eac2cf81f10883 0x111e32c865c888b) (w 0x185c30d877b0bbe 0x127e28b81aa88c7 0x196a259c8ff09b9 0x8c47f45d392be)) (q (w 0x1bda2f1c4df09ba 0x11122f2c6c1055a 0xc1c27144458766 0x113424845e78a16) (w 0x17b6028834c8923 0x163c0d587d706cd 0x120c1b845f98aa6 0x12406b45fb88e6)))))) (q (q (q (q (q (w 0xd8c1ca833a8c13 0x118c4ab461f86be 0xc342714621816e 0x193c32e462582a6) (w 0x182c308875d0bbe 0x2dc326c75b0c53 0x88c30680d48caf 0x19362b4864c8cb3)) (q (w 0xc5232ec1d304d5 0xef4267465f877a 0x1ac6140875a8cc3 0x1932359c3bb0a69) (w 0x1faa326c0b70aee 0x15dc38646bf816e 0x15a432b46c18ae6 0x45c163875e8caf))) (q (q (w 0x1b4628685348d9f 0x9040e981b304d5 0x191e32387568367 0x1f7a27dc33709f5) (w 0x1b963b186e38aa6 0xa8415a846f118d 0x22d423788c28543 0x6aa150c5090542)) (q (w 0x16340ca46f186ce 0x16820cac7630cce 0xcfe28a8307067e 0xb7c32d85cd0eb5) (w 0x15dc49987570c8e 0x1d82323c0b70416 0x82c09087710c1a 0xfc4144875a8ccf)))) (q (q (q (w 0x13e416182c50f0e 0x126c3af87eb0bb6 0x1ee2161c12b0fb6 0x48c3f542c58582) (w 0x66c3ef43f188d2 0x96438944f98e8a 0x1bde17c83be8deb 0x51416f855309be)) (q (w 0xa043be89570b4a 0x121c326862908c6 0x15dc33386cd0ad2 0xf3c16142df816e) (w 0x2dc32385770ad2 0xb0c16f87468587 0xb7e2e686b08587 0x103a323c2610e45))) (q (q (w 0xb3c083464d8f66 0x1be621f85888d63 0x1bee1ce83950995 0x23d237fc1290f8d) (w 0x15a4310470b8252 0x17840c380d68c43 0x18a4326865b0efa 0xf3c05b820b0eae)) (q (w 0x174c3ab471b8ad2 0x18fe2f8863e8ba7 0x1734311c3010c45 0x1c02393c0b50ca2) (w 0xc5c2da475f84ba 0x1d3413585c701fa 0x51c0ae816702be 0x18a4231877d0482))))) (q (q (q (q (w 0x82c31086570e36 0x16f42b48577016e 0x118c120415f8ebe 0x57c37946218416) (w 0x13d20afc7230c8e 0x16342d2471b8a3e 0x1e3630680d68ee3 0x21143d3c51f0a65)) (q (w 0x16342c78371107a 0x1ee628f852a8f67 0xc1c47087b31125 0x135428484db09ba) (w 0xc5415589288f67 0x136c26e802511c2 0x137a3e3c4d50a12 0x13da3eac30d02b2))) (q (q (w 0x24a418a47e1807e 0x14d2435c1591013 0x211418383710762 0x1e3a438c4db0b1a) (w 0x21123c7c7fd0a42 0x154c4384891916a 0x21c628487f1116a 0x21143c748938f8e)) (q (w 0x224e449878f8536 0x21aa461c8710e59 0x1f1c26e84db054e 0x21ae37684d50a12) (w 0x14240a9880909b5 0x1caa404c4d50fbe 0x1eca46ac15f10e2 0xa9c3a4872b030a)))) (q (q (q (w 0x1c3a3d9c15f11aa 0x1bbc387c2550cae 0xa9c37e88050f66 0x1ece0af88d50502) (w 0x14ec29b86190481 0xfc439387b48a6f 0x252230cc569079e 0x1d0c393c29b108a)) (q (w 0x1bf43fe81cb0c32 0xa0415382ad0d96 0x18660af872b11aa 0xa9c37e82810e1d) (w 0x15cc30c86ef02be 0x18660af88d50f66 0x1d32387c2cf0399 0x13fc46182a71126))) (q (q (w 0x1d0e00083e7030a 0x195c3be81b312ad 0x15842b7862908c6 0x6ce380820b016e) (w 0x51407e86f71175 0x1c043a6877d12ae 0x18a423181b30ac2 0x6ce05b85610ade)) (q (w 0x16da314c60d0445 0x18443ae85df0c9e 0x1c042dbc75b0c16 0x1d0c2ea8281054e) (w 0x1a4a30cc6191186 0x42e983470686 0x14843fe45d3816e 0x142440486578a5a))))))))) (q (q (q (q (q (q (q (q (w 0x1a4e12a82010e1a 0x174a0afc15f0ea1 0x427e856f0366 0x13f4349861902be) (w 0x430c833d10d6 0x21ac12d83e702be 0x186419e815f0002 0x147c1b8415f87ce)) (q (w 0x174e194871a8367 0x1e9a0afc15f0e45 0x11ec2d246198762 0x1a4e28f888a88f7) (w 0x1d1a37bc1d90a59 0x248a38dc72d087a 0x16842b483cf0b3e 0x148e291852a8e87))) (q (q (w 0x14d237bc1e10ded 0x13741ab87a78372 0x135443387b392d6 0xf9c21f874d1013) (w 0x15f42c48509080e 0x21ac15d872c90d7 0x2024498486b8afa 0x202626a88670f36)) (q (w 0x15342a788e50fe1 0x218c4b5488b8a12 0x168c35d8553078e 0x146c29548638a12) (w 0x151c27184e906ae 0x89c0a281870316 0x218c140859d0e86 0x1424095870b01b6)))) (q (q (q (w 0x17342f0857302be 0xfb432486770ca2 0x239c22e8569079e 0x101c1f384b1087e) (w 0x16221abc88b0b12 0x1ecc26d44e98e36 0x222c1ab84e88e37 0x57c16e826310d6)) (q (w 0x1e9c26e43578e02 0x6e426e474392d6 0xb7413447a792d6 0xd5e379835702be) (w 0x6aa37cc57d0df1 0x154c2c787b3906a 0x1374494891690c7 0x14243f8855309b6))) (q (q (w 0xdc41d3808290d7 0x138c18a801f0032 0x248c0dd8207028a 0x130c0d4852b0a6a) (w 0x120c23984870982 0xb741e784070df2 0x222c2c4850902be 0x239c1f3886b0b3a)) (q (w 0x57c16e82630ad2 0x1d441ab8701067a 0x1d8c2a9896a8033 0x13c093882a8107) (w 0x81e2c7849e8377 0x16a21abc12b1265 0xad4103c5a5040e 0x9b613682b6856b))))) (q (q (q (q (w 0x6d628b81b50fc5 0xf9215bc4870569 0x9fc048c09108ae 0x13ea22bc21d0b8a) (w 0x127e03a807303ca 0x2e227dc431121d 0x158c4a640b98aee 0x1be62b188aa8b3b)) (q (w 0x25823f1c5811069 0x158c454482b89fe 0x224e2ba895a906b 0x84a454c56912b1) (w 0x2bc36742138ace 0x14de2ba85368d9f 0x74224fc1df093d 0x15dc01441d182d6))) (q (q (w 0x19362bb864c8053 0x620e8c57503a1 0xbfc1df48ab84a6 0x90431386330a76) (w 0x21240ae80270172 0x176418b85cb0b8e 0x1d842da849b0932 0x1d1c09580b706ae)) (q (w 0x1c4c3968577057e 0x13542bc84e502be 0xd5e02a893485ff 0x171c27885bf10d5) (w 0x17643ae887d062e 0x135419e857906ae 0xbfc1e783e70e26 0xbfe00c88ab0de6)))) (q (q (q (w 0x1fac1f8845d0565 0x17642e582410a76 0x168a159c12b0fb6 0xf0c2a6852b01da) (w 0xacc3a382bb1292 0x59c1e780b70a12 0x1c4c496872d02be 0x1b041e7874d0de6)) (q (w 0x6600c82ff1156 0x62076c5091141 0xb0c38042b38dea 0x1f7a159c2b302be) (w 0x97c15942c382a2 0x14406d40198032 0x643a842b3824e 0x15342ab824c8033))) (q (q (w 0x6ac2a988fa85ff 0x76c3d588b50fe2 0x14843d543bf8a56 0xc541de89290a56) (w 0x135443284db02b2 0x19f427543f18a12 0x3a6074827e8933 0x8a224dc12101a9)) (q (w 0xefc4a4453b8292 0xfa42a38196877f 0x132a1f4c0b70aee 0x8540af45b58266) (w 0x13fc3a042158032 0x218c07645bf8dd6 0x3b62c084d511f6 0x18ce37984ff0e99)))))) (q (q (q (q (q (w 0x3b437683c3077d 0x99c13480010a12 0x642c2815f05ba 0xd443e940ed842a) (w 0xefe2a6836684cf 0x19f626a88e310c9 0x1b06284848711b1 0xc541b883c30f71)) (q (w 0x1b040ca84730906 0x219426d8153042a 0x57c16e83e709aa 0x2a360c50901da) (w 0xe8c073810d018e 0x14941d388b504e2 0x14ac0f8846f05ae 0xf0c31289490f2e))) (q (q (w 0x1faa063c5090e5a 0x46c0ca845d0162 0x80c0f886bb056e 0xf3c370872d1292) (w 0x31c0af82dd0ac2 0x1b0410a874d09fa 0x31e00c800101da 0x7c415b86670d99)) (q (w 0x13f439687131292 0x8540af80c70e9a 0x6400080ed0d82 0x20340d540198e02) (w 0x11141b840c78f56 0x11cc24185530fe2 0x8540a886e50fbe 0x169200cc0ed0032)))) (q (q (q (w 0x16342d040e78aa6 0x1e6c284871a81db 0x242c21f411b89aa 0x57e3cd850911ce) (w 0x239c0af88df1011 0x1dfa0afc5790a12 0x223a0cac5090cfa 0x842024215891a)) (q (w 0xc4e189835304e3 0x111625580710215 0x21a312c4d50f3d 0x199e038810b072e) (w 0x5de0bb85810c89 0x191623f84870d91 0x1e6a360c21d0499 0x15e43d246eb8872))) (q (q (w 0x173e2e786c48e37 0xdc23a0c13d1111 0xf6c3ee4797861e 0x90a3dcc48d0b1a) (w 0x2f40b24243816e 0x163c288870e817b 0x20a0b2c5a50b52 0x232c3c140838556)) (q (w 0xff2387c5090612 0x23e23e9c47707b6 0x1f7605b820b02ce 0x255c120828f0cb9) (w 0x17643c385cb0df2 0x2dc10580d50bb6 0x183437c48098ade 0x23b2447c0d5101b))))) (q (q (q (q (w 0x82c27f81670cf6 0x99611082648cf7 0x103c3b48539044d 0x176c2ec87870eba) (w 0x142433e48a181aa 0x123409881648cfb 0x44c05888a082cb 0x127414082ad0d9a)) (q (w 0x230a450c6e1080e 0x158c2e848ab89fa 0x23c246ac6e11197 0x22ac12a82430232) (w 0x90e37085631142 0x1b32450c769044d 0x158c31982ad0ba2 0x1746370874d0486))) (q (q (w 0x1b3246ac63311a9 0x90c2e888d5121a 0x17463c782438e9a 0x122425d81b30f9d) (w 0x20ea3c7c45d08ee 0xc5c3c785a50a9a 0x17843ae86710eb2 0x80408985b90bb2)) (q (w 0x39c0ba83be8ce3 0x1b3424682b50b4a 0x140c46140e78ce2 0x19c6448878e877f) (w 0x123433881130d99 0x161c34b866d0efe 0x174407386f3077e 0x101c24e86e10486)))) (q (q (q (w 0x202416c40e78ac6 0xab4089c6cd0246 0x44a121c0fb05ba 0x3ec16e824302ca) (w 0x90e05a86228227 0x44c37985631142 0x39c15686cd0502 0x1a642e687fd0396)) (q (w 0x23c216cc68f0eba 0x161c34c85cd0486 0x161c16c84b70ac6 0x44c37985630c66) (w 0xab4366828101ce 0x88433e87fd0396 0x1aea121c0e70226 0x202438587af1072))) (q (q (w 0x48c16cc0fb05ba 0x18cc2c386990bc2 0x19c22e8c6f30ac6 0x1a5c3bf866d0246) (w 0x158c2e883bf0b0e 0x59436681130de6 0xb622e8c0e70486 0xefc2c386990bc2)) (q (w 0x59436685d1096e 0x39c08986f30486 0x39e40287510ac6 0x39c089c5eb0ea1) (w 0x90e09187dc81cf 0xb6605d85c91185 0xa9c16c825b0de5 0x23ec29081aa85b3))))))) (q (q (q (q (q (q (w 0x135444888b50a5a 0xa9c16c874d0a12 0x1274370897f0e02 0x44c07384070e02) (w 0x14dc4a2858685b3 0x18ec2f086fe877f 0xeb4029834d016e 0x1382029c8390d76)) (q (w 0xb3c0aa83fb87f6 0x155c16186f300a6 0x1dfc3f8831d0aa6 0xa9c45588c30a12) (w 0x12240d940538e02 0x1dfc448852d08ee 0xa9c029874d0a12 0x39c380897f0e02))) (q (q (w 0x14e3a8811305b2 0x14b4073c39906e1 0x154c3f882f10a6a 0x12242c483f509b6) (w 0x239c284888b08ee 0x8e413142c380a6 0x23cc39642d98586 0x18a406c44b78dc2)) (q (w 0x1c8c396812b00aa 0x140c1824d014a 0x6a40df826d02b6 0x156c0a287f10502) (w 0xfd426d84e30aa6 0x239c284848d0b12 0x15f43d286f309ca 0xb0c02982d90e26)))) (q (q (q (w 0x6a631480da8307 0x57c3a6426d8516 0x1c4c2be87a50306 0x1c04029840705b2) (w 0x60e1fa84da82bf 0x1f6a161c6a10699 0xb66105828b0a32 0x103432d85e10fb5)) (q (w 0x14e4495434d816e 0xb6605b82d90fb6 0xa843dc879702e1 0x127416c86cd091a) (w 0x101c18e834d092e 0xc241b487a48543 0x1c8c150872c85b3 0x5c42c687968543))) (q (q (w 0xb6415041718ec6 0x96413087130a12 0x1e5a0afc05302be 0x219c28f83f50eca) (w 0xa863cd850901be 0x14c0af834d8e9a 0x151424c415f8e02 0xb0a0cbc1970482)) (q (w 0xc7402a85c9096a 0xb8441342c3816e 0xb8606c88130bba 0x65e1f48549032d) (w 0x1aec1e38361062e 0x1c8c1708045009e 0xb0c396843b04ba 0xb0e0b380b70aee))))) (q (q (q (q (w 0x1404396850905b1 0x1b3409180530586 0xdc2161c15f1042 0xb0c1a642d98912) (w 0x94c38942c380a6 0x14c0af86f30586 0xb8612e87228587 0x14c161825f02bd)) (q (w 0x17344bc862280a7 0x72c47686990bc2 0x65414087fd0c66 0x1b342b1847f10f2) (w 0x1d4438086f30e8e 0x14c2848215100a 0x1ff4422844082bf 0x15449e41958536))) (q (q (w 0x57e0af8268842b 0x1d1a134c8c70355 0xecc291405380a6 0xa6e2aa84030f2e) (w 0x31c14d823509b9 0x1d8c3bf85530b1a 0x14c23f82b10a12 0x1ff4103415f82be)) (q (w 0x8d61d88360840f 0x163c172846f04d1 0x1ff2134c5090aa6 0x228a14dc201118e) (w 0x9a40b842c3823e 0x57c029847f0ec6 0x65e05b819682bf 0xc740cb434d82ce)))) (q (q (q (w 0x1544201419782ce 0xfa604680a286d3 0xd5a15cc2b912ad 0x154c44f44418f86) (w 0x14243b1877f11ce 0xd362b9834c88df 0x11fc3b1854d11bd 0x65a029c15f00a6)) (q (w 0xac4063415f8aee 0x640298736818f 0x57e280815e80a7 0xdc20cbc3f10f8d) (w 0x14d41d985fb01da 0x3b628482011232 0x592158c72710e1 0x7140094165855a))) (q (q (w 0xa9c4b54013810a 0x1d8c3bf85530556 0x23a42f240858a12 0xfc631785ee838b) (w 0x39a24cc30906b9 0x22bc296892106f2 0x1cb2073c5090402 0x1f621bcc74d09fa)) (q (w 0xe84043449d863a 0xd8c01b8358896b 0x14de1d081088a33 0x14e6058811101b1) (w 0x107a2e4c2cd0fd9 0x161a2e8c3d90856 0x32c22245e5903a 0x17be28f88028bd7)))))) (q (q (q (q (q (w 0x3fe07e80ff01a9 0x141a311c7a307d9 0x1514205437786ee 0x6021c6c38f071a) (w 0xe3e27984f10086 0x11b4113860f0b35 0x111a205c2930ace 0x2002223c5df0c9e)) (q (w 0x1d92283c565110e 0x2bc478460f88e6 0x144415585a88c53 0x18be193841e8a23) (w 0x3b439b847f0109 0x19c600c873e81db 0xbc6178883f02d1 0x1b72350c67101d9))) (q (q (w 0x1bfe169811504ae 0xb443fe885700f5 0x129c218862e8e4f 0x5142b486a28c5f) (w 0x154c12784e10dfa 0x1a6c17c85170b46 0x1e1c3bd872708ba 0x1bfc12b80db0bb6)) (q (w 0xb443fe807b01da 0x7ac0b044e1809e 0x1cac17d80ab0f02 0xf44113862f050a) (w 0xfb42a483cd07a6 0x1e1c3bd85f50602 0x36c34d85db0bba 0x17ec3658389023e)))) (q (q (q (w 0x15a4027845d090e 0x1e1c2b4817282c3 0xfbc17c81dc82e7 0x1e1c2b481730a92) (w 0x93c37e81610ef6 0x3b4350858304ae 0xe6c03b82fe82e7 0xab4265810b0b4a)) (q (w 0x29436e86cb0952 0x35c0878115023e 0x5840b985db01b6 0x160c076824f0dfa) (w 0x95c35c84e1009e 0x78429840778d42 0x16843fe82eb05fe 0xdc428a85a905e2))) (q (q (w 0x132c26784a7082e 0x1dc30783750282 0x1aa42d941618d42 0x1dec1f683d10c62) (w 0x36c34d85db05f6 0x17aa0b9c0550ad2 0x5cc08886dd05a6 0x129c26684310e56)) (q (w 0x121c2fd86cb0712 0x93c37e816108ba 0x12c403b814106ea 0x3b430782dd0b2a) (w 0x95437786a104ae 0x212c005407784ae 0xebc193832f128e 0x1f1a0b0c4a70862))))) (q (q (q (q (w 0x1cac2808749049e 0xf9c04285fb02c2 0x954377807701da 0x1aa03bc6a104ae) (w 0x6e07b80f50036 0x1af435588ef0d59 0x161c34c85e111e2 0x1abc35b86e680d7)) (q (w 0x16a20b9c5e501ef 0x95412785090106 0x78612787008107 0x1dec34a881b07d9) (w 0x7ae2b085f30bea 0x47c37084450d75 0x1542f080db0222 0x1b3439683710ca2))) (q (q (w 0xa162b0853d07da 0x44408a81690d55 0xb41268003043a 0x179406b819302ba) (w 0x161c34c85e10472 0x81435b416983d2 0x180c14082f702d2 0x5241f6854907a6)) (q (w 0x161c34888a90ef6 0x5a60f58561050a 0x180c2f4828f0295 0xbec2a483d10c82) (w 0x1dec1f583ed05fa 0x7ae2c386911152 0x15436381110dad 0x23c434c85e101ae)))) (q (q (q (w 0x44437042858b0e 0xa1429e87eb0d9a 0xbc62b080a50196 0x194402a81110f95) (w 0xfb4366872d0dc2 0x10a2180c5610a7a 0xdc425383b5096a 0x17940b9804505da)) (q (w 0x1a443bd83ed079a 0x5a416983010b0e 0x784379858305e2 0x1584350860f0906) (w 0x954041848708ba 0xcbe07680770032 0xbc28b87ff0db5 0xb4c11c800300f6))) (q (q (w 0xdc41c480aa8007 0xc08880ad035e 0xbe42a283d1065e 0x5241f583ed0116) (w 0x22a43bd8677028a 0x161c14286910d1e 0xbc40b482d30602 0x160c30784b10de6)) (q (w 0x117403b85610d42 0x95404184870906 0xe0f080ed0032 0x5ca045c1970dd9) (w 0x43c09c81410602 0x121c04580030de6 0x9541f3808308ba 0xe07680770ac2)))))))) (q (q (q (q (q (q (q (w 0x1de21884a70cfd 0xcfa041c04f12b9 0x183c0b083710906 0x1ec2001c6a10006) (w 0x4e443d408b90fe 0x10c403140ed8952 0x5ce2a6878482d3 0x65e06680c50015)) (q (w 0x200a0d7c2930df1 0x11f41fe42858af2 0x1e6a178c3710f2e 0x82c15c43018866) (w 0x1d743b986628573 0x126c2ed85d90f0e 0xebe1e983ec865f 0x13221dac4ff0b0d))) (q (q (w 0x11c4264449b86f6 0xcda270c4a3096b 0x15943a745158df6 0xf244b245178032) (w 0x98c05087828a7b 0xb743d285510afa 0x11f41b8832b087a 0xa4c283459588e2)) (q (w 0x641e787530a0f 0x16a623387528b4b 0x1d4a2d9c1510e01 0x17ae02985e98b5e) (w 0x1d1c12e86318e46 0x19fe217873f0872 0x17ba34ac0530ea5 0x8ac2c446a18666)))) (q (q (q (w 0xd8c1e386ba8d47 0x2452354c045009e 0x1aae0d281b90386 0xc24356c15f0e59) (w 0x16242a889410802 0x1c4c11986a30de6 0x1cdc380867f04a6 0x250233fc7510b66)) (q (w 0x237c351c22b02be 0x15f446f46af8de6 0x9b6090826c8d6f 0x1abe35786b70e25) (w 0x8418488cf0f11 0x165445e46b790da 0x1adc23883b90872 0x165611086af0e5a))) (q (q (w 0x20c4370813910a5 0x1d34105857502ce 0x95c15f85cb0e26 0xa4c39182230c16) (w 0xdc436687530b2a 0x11f4238848108fe 0x10e4357872d0d6e 0xafe3798221028a)) (q (w 0x2dc2cac7bf0e7d 0x82c2ba81670482 0x95c38d87130e9a 0x1e1c11446af8de6) (w 0x1abc38986170416 0x1abe0a2856704ae 0x1d342ca85750485 0x95c38d86cd0e26))))) (q (q (q (q (w 0x1c8c3578753091a 0x165615f87470de6 0x8ac4a082430e25 0x1b343d2856b0afa) (w 0x90e15f87470de6 0x90c2b5c48d0bd1 0x90e15f87470b2a 0x1d442cac2570e45)) (q (w 0x9b42b586cc8d5f 0x1bcc02a81450d5e 0xafc3a382430e5a 0x1a8c2c4456b8ea2) (w 0x90c396856b0e26 0x1102121c7510de6 0x9413844418416 0x15ae18488ce84e3))) (q (q (w 0x1a8e095828d0351 0x9c40ad879b0d55 0x90e3a882210486 0x1a8c36682b50ea5) (w 0x1c4c12b872304da 0x70c433874d02be 0xfdc1fc815b034a 0x1d1c11081450042)) (q (w 0x154217873f057e 0x9c6379843b0e5a 0x1a54351c5af0e8d 0x10bc39f82bf0d5f) (w 0xe6c04046b78e46 0x1a52044c13b0112 0x176c3c382230526 0xe6e02a812301b6)))) (q (q (q (w 0x16f234ac1b301bd 0x1a5634a874d02be 0xe6c36684790916 0x1cfc15f8747028a) (w 0x1bcc21d872d085e 0xf6c34a46b98d6e 0x10ec39686f30806 0x14d2201c42f0e7e)) (q (w 0x250418b85ef0796 0x1b8425b84130e9a 0x70407c813b0262 0x238426c81b9037e) (w 0x10bc39f87470806 0x1bcc21d872d00aa 0xc3c49d87b68277 0x5141cd86cd0276))) (q (q (w 0xafc3a386f30442 0x10bc39f843b0e5a 0x90c35c86b704e2 0x15ac3c1413b8ea2) (w 0x9c609586468487 0xdd435d81270c8d 0x43c26484cf094a 0xafe13887470872)) (q (w 0x120436681210c8d 0x9c61388747057e 0x1efc38987610e7d 0x88c30885df04b2) (w 0x51413087230516 0xef403e427184e2 0x120426484cf024a 0x17ac3a384390266)))))) (q (q (q (q (q (w 0x1b3432387bf0e7e 0x19fc09d875104e2 0x14c39f407d8e6e 0x9c63a887bf024b) (w 0x19cc3d686890ed5 0x1efc12c873f0e26 0x159c1308723051a 0x1d440a282710ea6)) (q (w 0x19fc03e86e10276 0x54c005407d8e6e 0x202c05789628277 0x160c01980ce84e3) (w 0x18bc1ad80c3011a 0x211c1b883b9084e 0x10b41ec830508e2 0x13540bc86f28067))) (q (q (w 0x33e39683790a06 0xf6425384a305e1 0x33c09d86f2857f 0xb62067c72d0a06) (w 0x16ac3a988c50fa6 0x1d1c43a8309085a 0xc2443a80210066 0xce39b807d11fa)) (q (w 0x19d43bf847f0e8d 0x4ee2c287230226 0x1c4c1bc820b12a1 0x1d4c4a3884f0526) (w 0x11fc36680a307d2 0xfdc38082bf0902 0xdc41f4889485b3 0x2484244848d0a9a)))) (q (q (q (w 0x1d1c2d587530fe2 0xbc61ec83f705b2 0x254a0d1c5ab0345 0x28c1f480090766) (w 0xafc26484c7027e 0xbc40d187470856 0x254a09dc0210276 0xfa40048421072a)) (q (w 0x132426380ef0146 0x5c2077c42b057e 0x1d4c28481718536 0x3bc3a381130b56) (w 0x39c3a940ef8b0a 0x1d1c08980e78b56 0x56c07783f705b2 0x842c2813b037e))) (q (q (w 0xcc03e87370466 0x11341ce879681df 0x15fc1ec884f084a 0x114435087968277) (w 0x15fc09d808f0aba 0x941ec8379019e 0xe8c20f40cf89ae 0x14aa14dc57f09e2)) (q (w 0x100426c83970746 0xb6639b83d901de 0x39c3a9877702b5 0x161408985ab0d56) (w 0x100426c802500fa 0xbc639b80ef07b2 0xc160a880550de5 0x4442af8701103e))))) (q (q (q (q (w 0x1fe4366875304e2 0x9c61ff81450902 0xb6420f854d05e1 0x9c43a384d70536) (w 0x1b840cb8713126e 0x33c05280250186 0x1cb4077840107fe 0x1cdc03e83d90066)) (q (w 0xb662d587468537 0x65c389893704e2 0x1cb41ff80cf014a 0x30c370807d0066) (w 0x3bc1ec8401004a 0xe5429542718e6e 0x11dc3cb829b073e 0xffc26c82710ea6))) (q (q (w 0x1cdc07783d90802 0x14d41ca817284e3 0xa9c3cb88910b46 0x39c3a9815b08ee) (w 0x161408985ab0d56 0x1f4012813b09b2 0xf6420083ff04e2 0x1c02073c73701de)) (q (w 0x18e40d7834b060a 0x161c34c86970b9a 0x160c18b855f0e26 0xd2421086cd0ea6) (w 0x1d1c15f84810ff2 0x9c409d894f01ce 0xffc17c8025019e 0x3bc39b83d90802)))) (q (q (q (w 0x33e03e80330e5a 0x212073c055106d 0x161408981a302e2 0xa9c1118700810b) (w 0x2143a9413b8502 0x1f426c83f50b56 0x1cdc067842b0e8e 0x5c6284844a810b)) (q (w 0x1d1a0b9c37910ce 0x1f4067842b02e2 0x66c33341718e6e 0x11e4167820506e2) (w 0x1b3437086bb0e46 0x48c08c81290256 0xeac4574129821e 0x3620d1c4bb0226))) (q (q (w 0x5ba016c049005a 0x1a142f8802d1016 0x13ac27381d70a3a 0x125c40c8429062e) (w 0x19dc33681290346 0x1a3c34b85e10b9a 0x53c38088ed0d32 0x16140a2818502a2)) (q (w 0x44a016c45d07b2 0x59c38988d100f6 0x16140a2819102ba 0xb437980550ab6) (w 0x1344433874d129e 0x5cc0b884db0a9e 0x10ac3a380851046 0x1cdc03e80ef019e))))))) (q (q (q (q (q (q (w 0x1fc2016c0330e5a 0x44c2d587530276 0x16140a285f30f0e 0x33c215874700fa) (w 0x1aac01641298e6e 0x136c43385530252 0x112a016c08502e2 0x3bc411802d0912)) (q (w 0x33c2158747010a 0x1792016c73700fa 0x19ec379408580aa 0x5640a987130e02) (w 0x15b405280c30196 0x39c0ea811281df 0x207c2ee85630bea 0x16140a2805501b2))) (q (q (w 0x46427e856d014a 0x1cb401680ef0dc2 0x10ac3a3807d0066 0x23c2094c737019e) (w 0x54409dc7010ac6 0x1b8408c81290de6 0x1cb42b684fd01de 0x10ac3a3807d0066)) (q (w 0xb40528737019e 0x15742c7844a81df 0x13dc00587d7011e 0xf640a9814f02f2) (w 0x1cdc215874700fa 0x33c01684190836 0x23e077874d09aa 0x4a626a87e11091)))) (q (q (q (w 0x46406c87e509ed 0x15409480cb0dc2 0x135404786f30a06 0x106c20c80ef0e9a) (w 0x10ac3a3802d014a 0x514019872d019e 0x1982016c73700fa 0x10dc16c403388fa)) (q (w 0x14c3a988b9011f 0x13540bb86f2819f 0x33c39683790a06 0x33e39f800b011a) (w 0x18ca077c4d50c85 0xfc02080ef04aa 0x8742c880e8807f 0x1a4c28581ab06e2))) (q (q (w 0x1604433872d0fc6 0x18cc03d850309aa 0x54c0ab80d10de6 0xfe01f80cf004a) (w 0x6aa067c2930445 0x180407081cb02ae 0x8406885c101e2 0x33c366800d003a)) (q (w 0x83410788f1021e 0x104401582230522 0x1d4c2af82290a92 0x1d740a285cd00a6) (w 0x178405280d70d1e 0x15bc38088ed0d32 0x22401c401d8e7e 0x6940dc81c10102))))) (q (q (q (q (w 0xe612a815a8057 0x1b8408a86bb0056 0x43c022801d0182 0x2942af88f101ae) (w 0x173406786cd0bc2 0x15bc01f88ed0d32 0x1cfc02987530e02 0xeac10f401d828a)) (q (w 0x24144b683030e5a 0x18b42d5874706ca 0x11c2dd85c30cca 0x4c424b81530de6) (w 0x1b342a4820f0ed2 0x1d7431c80cf044a 0x1a3c34b85f70b9a 0x15bc0a288ed0d32))) (q (q (w 0x1cfc02987530abe 0x741408701014a 0x3439b807d049e 0x3601680d101f6) (w 0x1bcc281863d0e59 0x1d4c2d5874704aa 0x1cfc0298017001a 0xe439b807d005a)) (q (w 0xb4127801d037e 0x932006c07d0e6e 0x574104848106d2 0x64406782250d9a) (w 0x20d434c85f70b9a 0x18f439680550a06 0x56c47080170042 0x6fc03d82550de6)))) (q (q (q (w 0x1c042af81450502 0x5c01a805e803b 0x20e431e858109aa 0x1b843d7872d0c66) (w 0x1a442dc883511da 0x33c30887870bbe 0x14c3a9856f028a 0x1eba015c6f30472)) (q (w 0x178417b80d70162 0x20d40ad86990372 0x3e4396802100aa 0x1b342408905027e) (w 0x15bc37982950056 0x7412a87010472 0x1d4c2b785ab0e8e 0x34127873f00a6))) (q (q (w 0x36016807d0e6e 0x202a00ec3dd1099 0xb043cc402b8b9a 0xa4c366813f05ee) (w 0x237429940358502 0x24fc1eb887c8073 0x35c014804d0686 0x177c4ab824103a6)) (q (w 0x1eb430586110b96 0x15bc39684fd006a 0x2dc02987530abe 0x66c31e40298416) (w 0x196c2d587470052 0x1d4c0a282010056 0xa6380818500a6 0x23b401ac02b0d31)))))) (w 0x5140a887010052 0xb439f87370ade 0xa603e800d0e26 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,139103321989303),(6,106115154354260),(7,10847144917140509089798),(9,515044718533180521813973803150),(12,16979255381),(13,544755279439118145865691381904),(14,972894630655205523),(20,106114214830164),(21,1950125162796326948),(22,14429757524),(23,108203214755541699262603271),(25,1013428677710028960),(26,1697923583663579172),(28,71939609680755968468893830),(41,2072663),(48,4665511347147453021144332090482857),(49,1013428676904665284),(53,391236205834352431068171010070),(59,1013428127551529120),(60,1035950524204638342),(61,106115691372716),(62,11073945684),(65,1261030437732663313),(66,36574359997418664267948064),(69,13909376490421583519782),(71,977398230617661561),(72,117661972979867),(73,959367336615452819),(80,117110136283270),(83,1788082986445701151),(84,153935319138323),(85,27203967239142594794635270),(92,1396163716931960851),(94,93696104843578564000686087),(95,1396180759832092691),(97,118208171532420),(99,139102986346670),(100,7121289985950398791696),(103,1387177408263913501),(110,1013431976714690720),(111,136905171460193),(115,89464348038160787999891492),(117,27204041057644087159070738),(118,1013428127148810399),(119,127006882062502),(123,109962438246409),(127,153938003746847),(128,67405731727066671241920652),(129,1013430876867518665),(137,16644571233),(141,9335174024611331735720),(142,711654512695975969),(146,2072790),(150,9076838540037124972679),(157,6641372866968516034582),(166,89464532510089730620424200),(175,463918595274367017),(176,1013428127551529143),(177,31131795439656287464644612),(178,1139527816666407069),(180,1013428127148851396),(182,93696104915636158038458375),(187,69823804974946435258982534),(193,1062973771706212565),(198,1121531563119272162),(202,9335115465172194959549),(203,118209782145156),(208,1013431976714780832),(211,1135012671898681500),(212,270245117116547080),(215,11363757365882650009629),(216,16980148388),(217,131407143452876),(218,139103389319341),(221,3837215527698396643345),(222,9335047902374241239068),(226,1139514613868953628),(230,869299194305134752),(232,108210298305266000844955695),(234,12952453172),(238,1387247788216582197),(240,12953509940),(245,164716274055689077185593918376083424870429),(251,7674633752569565028492),(253,7674638256168252833801),(259,139102986444974),(265,37783433354946641343717405),(266,10330568534581466963999),(269,7748447747163028619411),(273,169328817643556),(277,16712130646),(282,972891332456005768),(285,1396149973036613654),(289,65289853477487868126593156),(290,11437512780696078565398),(306,136351657033781),(307,954878033323925636),(308,139105066934441),(309,2361467001749538963486),(310,292763115253374984),(317,1108009767241474203),(318,9298023808193998979227),(322,136905171460294),(330,98967322140813),(331,106115557138606),(332,106115557081245),(336,1139547610426286177),(337,12544348986602209058845),(340,1013428676904648840),(343,103915996954781),(344,139103322054849),(345,153936527368209),(346,139102986289309),(347,139103321833629),(348,4280036472357084651573),(349,136905708282057),(350,1135011022027219100),(353,1261048029784490001),(354,869291495843684413),(356,1947346557761733558664032065798188),(357,2361444477154332344336),(359,106115691282591),(363,105015642783903),(367,1950162548204953653),(368,16711589952),(370,139103388934313),(371,12282306624),(372,85768417288277),(383,1130507972356915350),(384,136904701649111),(393,1017934476562047109),(407,31133049917344037193621526),(412,1035941177416278159),(415,139102986543305),(422,3837386685926659776553),(423,762606125262411078500843036678),(425,124259109470341),(427,1261055729318944809),(435,1108012517094187174),(443,200118431686700),(444,126457259958377),(446,1126036811544150194),(454,7261949424761318277198635013365830),(455,74357719596934550942761128),(471,1531287651155091475),(474,13872496543863466156073),(476,123709689569481),(479,299617156877492785292129910806),(482,8302034751047320469649),(500,810733704968315012),(501,186923151433796),(504,2679079),(509,584376011005927966967250436260),(516,1013430876934242449),(517,37783433354946639397535773),(518,1540282755446259734),(522,62870636653085369849487502),(531,1013428127551529110),(538,16711868617),(544,35062058831086084453376036),(546,68009715161141307633746065),(547,15827837903776338583574),(548,127006747828393),(549,16912425057),(555,5071174397523272421231499501068471),(561,11474406302380884402198),(567,16980345000),(573,1139548159376588957),(583,139101979771037),(584,8265145769249046364316),(588,959381083329708168),(589,8302034751047857709216),(590,99135754595085519187116073),(591,609136323133382041685091147919),(598,1139531116677685405),(601,8338883194402104443012),(602,8302034752697594978464),(617,15168020644),(624,8302021240249378316448),(628,136905707225160),(630,1531292598487629853),(634,130857387475110),(636,76472897032375288922161321),(637,1040455223679312073),(643,4612068869479248314397),(648,139102986444973),(650,68010194884595608055971974),(651,1116958686137999445),(652,972891882211803271),(657,129756332417199),(667,67103020836979225140650138),(668,1261055726500159496),(669,11363716796102272688133),(670,1013430876934512785),(677,129359564235807841105625138),(714,16711606336),(718,1693419987324559413),(722,391859900382593053),(724,138544975421525),(729,11342749748),(730,8302034753246813479069),(731,4464503925738563887157),(734,16711688246),(735,8486511172590022500448),(736,222652312633348),(737,224851335888900),(738,9224412492627606724791),(739,136904701427878),(740,9224241334949502181530),(741,3383607),(742,3547445),(743,8301899612812734611484),(744,9076811516241478590662),(745,127007486189734),(746,12952453160),(747,299617157098853683939135242248),(751,3514649),(752,3547417),(753,1017930077441392789),(754,4464643554372395204616),(755,13758963876),(756,16912228417),(757,6510272577),(758,12101532530700077023249),(759,135255434059974),(762,3481897),(763,3547433),(764,9335183040058936885417),(765,139103322218702),(766,6287802010311564371225781291073540),(767,3542202753600092471326),(769,4464643547772372820018),(770,1396146124343336982),(772,153936527015943),(774,2531609),(775,16980386011),(777,1396151622304055327),(778,2547993),(780,127007486189744),(782,3547447),(783,69521204585161854402232454),(784,292188911330234874156175114262),(785,102770058384061024948420661),(786,127007888842916),(787,30830929165428868883472390),(788,36574359997418663059914783),(789,2990405),(792,12885696599),(793,126455112474729),(794,12581147876616525348872),(795,3481929),(796,3514697),(798,123709353959560),(799,19797950563),(800,217709342736460),(801,1040455772025577638),(802,1139534415614607388),(803,16711491648),(805,9076811514592278274246),(806,28412966863738020437475350),(807,3514709),(809,4464535454786058362902),(811,9335115477815639122096),(812,270245117116547094),(814,2361467001749404704798),(815,8301989711202689261700),(817,12618036865013211799574),(823,6936876266711220201467943093608452),(824,16980295765),(826,16912425025),(827,3383655),(829,36574359938844929735073814),(830,1139537712002793640),(832,201761591705604),(833,12618117933655130808342),(835,8302007728900270194847),(836,2548021),(837,1013431976714764495),(838,3136320334185749331972),(841,1108012517094449353),(845,414377899525931016),(846,436895897662758920),(847,3416445),(848,135255434125519),(849,15033409601),(851,16980492496),(852,972888033584291849),(854,900776556161851433),(855,15033098305),(856,67102504206531478592635030),(857,129756131041456),(863,35062243361593710952767520),(864,9076653871010919268502),(871,531460493849042975),(872,13960085677),(873,990910679572783237),(881,16980598948),(882,16980344996),(885,136904701649109),(888,9076838540036319576230),(890,16711491638),(891,15839125671),(900,136353804632183),(901,153938137784337),(903,1139529467276370068),(912,9297884160865784561694),(916,36574359943365023043649589),(919,1878047778421571637),(926,1013431975707672733),(928,1013431976714281105),(929,1062973770833494184),(930,1013428676904665224),(938,12618036868861838114889),(939,12618104422856248696854),(941,1387155418501275701),(942,3383639),(943,16711688244),(944,153937466810400),(945,16980590812),(947,2810137),(950,1531287651155107925),(951,7969952822025367494789),(952,139102986657980),(954,130306355986516),(956,139104798736604),(957,3416405),(958,1387155418165714980),(959,16980345020),(960,3320765255823988736044),(961,972894631594893460),(963,3416373),(964,1013430876733325513),(965,187470759501860),(966,20736819208),(968,1531274456545402885),(969,131407076188334),(970,8302007725051375820960),(971,119861063303365),(973,16711999704),(974,130857387352239),(975,124259109773476),(976,9076816018191838306482),(978,136905708183753),(979,1062973768954421416),(980,7261870196599025378302320429162534),(981,139100905971886),(983,106115690315806),(985,9076838540036319666348),(986,12544222866021097578525),(987,15168282820),(989,2793753),(990,9335065929974206242976),(991,16711868629),(992,1013428677844263072),(994,8302021240249377882269),(996,12885925985),(997,29058400264),(998,1108012517093335079),(1000,27917549576),(1001,1139531116745236676),(1002,124258304303237),(1007,16980394148),(1009,127008761110703),(1011,130856984846512),(1012,138552693170293),(1013,4280059003001081430038),(1015,11437373174605322436639),(1016,16980590780),(1017,13960323248),(1018,127008023036070),(1019,129757473218736),(1021,15168282825),(1022,139101174472878),(1024,12544348966810663952413),(1026,16643973207),(1027,138004548583588),(1030,1265578019771572277),(1031,108202698242201285109932073),(1032,1139528917520589001),(1034,1261048030589878294),(1035,11437512784544503603231),(1039,36574359997418661516328968),(1042,12101532530700077023273),(1044,10367822327740365086728),(1045,89464975227449398050234376),(1046,74356870862035935812698271),(1047,12953460752),(1048,11437512780695877238815),(1049,7637744768021773295756),(1050,13872496543860580065321),(1052,869299194304913553),(1054,14631444681),(1056,995342251456725000),(1057,1121517267924459668),(1058,12953534641),(1059,981902929958609095),(1061,972891882211819653),(1062,7969952822025031950483),(1064,11437512786193771020319),(1065,8302007724501753921695),(1066,114852565071885135562563644),(1068,4990042280206309504225034221305990),(1069,103367622112502831582208031),(1070,16577495204),(1071,990912328840544404),(1072,15168086189),(1073,9335183040058936975532),(1074,15839584420),(1075,15839584452),(1076,9076770979996407218326),(1077,139102449631420),(1079,12618036868861838041110),(1080,139101711376572),(1081,161084493905996),(1082,120960709206217),(1083,1035925232349929606),(1086,1540278906820018231),(1087,3088695),(1088,1126035162276708530),(1089,990910679573217413),(1090,16711876823),(1092,1013431976714305681),(1094,1067452079008948356),(1095,4464382312055480516630),(1096,139101174464689),(1097,11437445230550093045801),(1099,1121518367436087446),(1100,8302034753246813757597),(1101,16711950551),(1102,136905708200137),(1106,1387177408733831221),(1107,972891332455989384),(1108,1697907642758242340),(1110,68010194790009567702106260),(1112,139102986444981),(1113,990910679572709523),(1114,16980082875),(1115,1693419988264484949),(1117,15503753380),(1118,972894631460675782),(1119,7563957791726800871560),(1120,16980590653),(1121,139101174464584),(1122,118211795869897),(1124,9076798003793396162710),(1125,4464580488031270854685),(1126,1017921280006226052),(1127,950367285595668612),(1128,7932955736241568268438),(1129,1139534415213011140),(1131,1860038328989442086),(1134,71939609680760917881831558),(1135,136905708282069),(1142,1693419988264484917),(1144,4464643554372395204630),(1147,16980435108),(1152,12544348983854101094485),(1153,153933574184968),(1154,1013427027637182621),(1155,72241804197143181134528713),(1156,153936527171606),(1161,15839584325),(1162,129757808558254),(1163,954875284611965093),(1164,139103322087600),(1165,1139534415078768841),(1166,139101979811997),(1171,16980082852),(1172,139101979844796),(1175,995412079304810661),(1177,423386199433338912),(1178,153937466810376),(1179,12214804599),(1180,1387172460931538997),(1184,16712130662),(1185,7121298999746992775313),(1188,139103322054832),(1189,76473265962750964663812252),(1191,15436030071),(1195,1396163717401862197),(1203,954875284611965077),(1204,1071986468787191953),(1205,1062973768954380456),(1206,8302034749398522790045),(1207,9187491977934352736390),(1208,10920940906132697063460),(1209,499942443484299308),(1210,1035941177416278183),(1216,1013431426824650909),(1217,123709890871453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2607348,get4 s2607348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2607348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f443380171119 0x16ac39687470612 0x1d340158699106a 0x15bc0a287010cf6) (w 0x1bcc05b80530ea6 0x284238885e8057 0x142c194833106e2 0x10dc18484db00c6)) (q (w 0x140c3a3872d09aa 0x15bc2c385ab0c66 0x1bcc02987530abe 0xdc425284cc807f) (w 0x14e4194810f0dc2 0x1b34354806301b2 0x1d1c48284370786 0x11e02987530b56))) (q (q (w 0x15e198805706b9 0x136c023c50b008d 0x140c39684d50612 0x178437980b70c66) (w 0x206015803f0d32 0x1d4c1ee808f1099 0x226184873f00a6 0x181402586810a39)) (q (w 0x2e40c78191077e 0x15bc1a681670646 0x11c433408f816e 0x2c013808f0e9a) (w 0x5140ac83090112 0x189a013c73f016e 0x9c37940478722 0x1a642fb85e10c3a)))) (q (q (q (w 0x1cfc040802b007e 0x2061ab872c804f 0x1a642f086f3004e 0xa439f802b007e) (w 0xb439b800d0e26 0x140c4b8400d80fa 0xa633a8722804f 0xb439f8053001a)) (q (w 0x9f407c400d80fa 0xdcc181402b81e6 0xfe25188c8805b 0x18a03ec5ad0ea1) (w 0x8ac15d4089865a 0x2863df8736811f 0x2e62a185490425 0x2e428385410815))) (q (q (w 0x13544a0818c8183 0x36628986b281a3 0x3a61b5836f0925 0x1d7446b87cd0819) (w 0x20cc29240f3816e 0x4a600280a281f3 0x54e29581f50a49 0x9ea0abc29905ed)) (q (w 0x54c29a40918122 0x37e29080de82a7 0xa1427980430a29 0x10e2bc82bb09aa) (w 0x9ec2ae84590b25 0xd5c3dd876c82df 0x5ce1dd87f282e3 0x5e62c182cd0d81))))) (q (q (q (q (w 0x6360fa87fd1121 0x219a0c7c57f0d41 0x160c21441918a16 0x142437b40cb8196) (w 0xc8418d80aa8347 0x5b6017816c8373 0x4a0dfc7fd10e1 0x4e0f9813500de)) (q (w 0x1262037c2051285 0x25a209ac0590656 0x2409441c1840a 0x75e26a82e48253) (w 0x7e00f83830629 0x1cfa0f9c38b0719 0x18ac0164205900a 0xb600881b706ee))) (q (q (w 0x6de2c083310259 0x86a106c4d510c1 0x78c126420f8496 0x84e2c0817b0f3a) (w 0x86e1b887fb066d 0x2426a8643073e 0xdc210fc3e307c2 0xe0418a82258d26)) (q (w 0x115c11884df09ba 0x155400384d50b02 0x8a61f183e107ba 0x8a4123821f09e5) (w 0x86a10fc4d50b02 0x13cc126839f018a 0x9e42c880090c86 0x135410b821f0aba)))) (q (q (q (w 0xe0411240098b02 0x8cc2f184df09ba 0x1644004820f0132 0x160410f855d04f6) (w 0x6aa004c21709aa 0x2426a817b10c2 0x6ac11984d28133 0x2410b808d0426)) (q (w 0x71c11b408d89aa 0x1bc40e3c15509ba 0x16040048099011a 0x1cb2004c21709aa) (w 0x2a046c6f30a06 0x140c39681b70faa 0x1bcc39b87510002 0x2426a82510e7e))) (q (q (w 0x178c0db800a8133 0x5540e384df0046 0x8e004821709aa 0xdc204cc2530131) (w 0x15741ed87970f6e 0xcdc020824d04f2 0x21840d5821709de 0x160404c84d50fc6)) (q (w 0xd4c00540418a3e 0x5541f3800c82ab 0x2402084f702fe 0x1062c0809909aa) (w 0x556005815902a9 0x2426a84f302fe 0x18920bfc5810132 0x5fc02081b7801a)))))) (q (q (q (q (q (w 0x2a020c09907ce 0x240aa409982b2 0xcd4096415589aa 0xc440d9412d8b02) (w 0x26426f417f8016 0x8c0d587a102fe 0x160427b84f102f6 0x4b40aa8009042e)) (q (w 0x1eca04cc4d50082 0x137c18883710f42 0x1604011800b02b2 0x4b40aa8009042e) (w 0x10404c833309aa 0x8e3cb84da8013 0x4a2020c295070d 0xf6c20083fd08f2))) (q (q (w 0xc941f8800e8133 0x219c49788f6825b 0x3c12041558a12 0x11f41b8400f847e) (w 0x77c0c0417f88e2 0x13d41d485810076 0x384084403b89e2 0x6062b085168213)) (q (w 0x3420e3c5850409 0x4dc22240d189ca 0x77e21d88bc826f 0x20b2044c4310111) (w 0x15dc05e42058b06 0x83e2b683b4817b 0x1272109c54d0bf1 0xc409642178a02)))) (q (q (q (w 0x4b62a688628063 0x39a0f9c57303e5 0x7b40dd40e78a02 0x86e2ba83be8377) (w 0x5b210fc5610bc9 0x13f4386416d8aea 0xe4401842298e0a 0x24d443e86830312)) (q (w 0xf3c00085db0caa 0x16641f64031816e 0xc43c3877b0eb6 0x82c2318241047e) (w 0xf3c2c281810ade 0x96c0144031816e 0xc438941898032 0xc600c87010ea6))) (q (q (w 0x1d4c125c07d05cd 0xcf42c280310032 0x179a0c4c18909ca 0x1722020c50b0082) (w 0x3962c8829901ca 0x147c25583290075 0xc1c0c842518786 0x1f9c041882e84e3)) (q (w 0x18742f087ef0e46 0x1b8442d80bb0cb6 0x1bcc389815d092e 0xca42e9803b04a2) (w 0x13541e181b306e2 0x7641c7403b8312 0xea05dc52f09e6 0xa4c3c5403b84e2))))) (q (q (q (q (w 0x1d4c38086cd07da 0x51422e848503b3 0xdc418385e70082 0xec00485810d26) (w 0xf3c2c281810032 0xee0c484d50786 0x1b42020c0b90a0d 0x1c8c07281ab108a)) (q (w 0x1d4c1e1858500fa 0xec26a87e30032 0x1fdc481882e80fb 0x76428285e10316) (w 0x11b402087230ca2 0x1f436685ad1002 0x16140c080090e02 0x6243798001079e))) (q (q (w 0x7ea03ec0190ea6 0x24d439186bb105e 0x43c090811f00da 0x1fac43087d50bc2) (w 0xa8c05b80310ca2 0xcf41e785850302 0x11b438984d509ca 0xf0c00c87530d9a)) (q (w 0x1b603e803b06da 0x62e23a84a50b69 0xfbc00582f900ad 0x22b404180950d76) (w 0x195439185e10ef6 0x115434186750cb6 0x16140c08019092e 0x2dc23a83c3079e)))) (q (q (q (w 0x15c44c802880af 0xc43ea818b0dc2 0x1f4389806d08ea 0x13540c4803b0de6) (w 0xf0c19e801909ca 0xee00c87528063 0x90407e816b04d5 0x118c3f5865312ae)) (q (w 0x82c2db85990522 0x1c8c05b825b0e02 0x15bc2d687130e9a 0xc41e785850302) (w 0xc400086330076 0xc6018874c80af 0x1bcc17380190ce9 0x401884ff00ae))) (q (q (w 0x118c162823e8063 0x15e05b820b0b6e 0x135422481510965 0x1d4c125871280db) (w 0x15a03ec5850032 0x15bc0148201027e 0x1b342c281810032 0x1c0403e820b0b4a)) (q (w 0x1401883e700da 0x15e0188001011a 0x196c38985e11269 0x124379841102ee) (w 0x101c3968503063e 0x135400083cf0ade 0x1b602b8031016a 0x165c007863f0a95))))))) (q (q (q (q (q (q (w 0x16dc1058463088e 0x96c3898701016e 0x1cb428186f302ee 0x15bc20386750e46) (w 0xf3c2c281810032 0x15c27280310002 0x643a9806d09aa 0x6000803106f2)) (q (w 0x13ec007c30706e1 0x170a02bc089031e 0x36c02680490152 0x1c5c00087188093) (w 0xa4c113404d8e3e 0x201c3f8406d8ace 0x25c459407d8a12 0x54413380ba811b))) (q (q (w 0x13542bf84f102b2 0xb2204ac86710ca 0x904207839103a6 0x172c3ae887d12ae) (w 0x2a605b85770416 0x11ac2308167008d 0x2f4120887d081e 0x1dec2e5875d07da)) (q (w 0x15dc1e785db0bb2 0x11e1058565016e 0x17fc3208117014d 0x12a424d8686814f) (w 0x2ee029873a816b 0x234205ec4a70d15 0x129425a40cd819a 0x5461e181de81fb)))) (q (q (q (w 0x13220acc19b0f3d 0x94c38041778902 0x198c3b389088303 0x11d422d4189879e) (w 0x1e220e9c0e30337 0x18820ecc3db08e2 0x15a42b980b702ce 0x35c0c3877c83bf)) (q (w 0x193432d85e10b9a 0x15dc1e780b70eae 0x97c38041878416 0x13d401e81e683f7) (w 0xf4c055403d82fa 0x2ae1f583ed07a2 0xe14154819d0fed 0x16c1b1417d86fe))) (q (q (w 0x5c3cf423f861a 0x2092125c559119e 0x5543bf42518a06 0x2cc30442538cfa) (w 0x45440f42678156 0xe8419c426b80a2 0x6560ca85a284e3 0x167213ec2970e01)) (q (w 0x22c4380408b8116 0x96e12d8700850b 0x1c02030c3c300c1 0x10ac2704297854e) (w 0xa8e00487008537 0x90420780ff0cb9 0x2dc2bb89570522 0x18741e7820b114a))))) (q (q (q (q (w 0x1d7432885cd0bc2 0x3fe2b489010c92 0x95c39f82dd0e26 0xa9c3388752854f) (w 0x343cf42a78e6e 0x8446642bf87ce 0x10ec18487830f3e 0xa9c3d2854f0aa2)) (q (w 0x10d43af82610442 0xb542868914854f 0x1e9a162c2ed059e 0x183448142c98a52) (w 0xa9c39642d580da 0x1e401b82a8854f 0x1bca16cc3c30f2a 0x2504115873703be))) (q (q (w 0x1cb413087470576 0x1e942a782be83bf 0x1d7c15381df0e5a 0x11c3b041df8b7a) (w 0x74e25281d28457 0xd620bbc13f02ed 0xe9408242a78656 0xcb44254105820e)) (q (w 0x5842928532857f 0x174424a42e58786 0x14c2173c4a70206 0x133c2928371070a) (w 0xbb41778427007e 0xafc2c1824905a2 0xb92124c3c30862 0xb961e18431057e)))) (q (q (q (w 0x1f143e08981099d 0x18cc09d42ed827e 0xdc401f80a5129e 0xafc12a858302e6) (w 0xbdc08783c30862 0xf0c21882ed057a 0x924127800305ca 0xdbc19382e68277)) (q (w 0x1074425424986d6 0x211443b84cd02f2 0x954002813b05ea 0x10c41768249057e) (w 0x4ee00185830786 0x3206cc1fd01b1 0x4ec2f3873f0062 0x1cfc00087368063))) (q (q (w 0x101400a82a88003 0xc2c21b837108e2 0x926194806282f3 0xe7c26682f50fcd) (w 0x92400283c300f2 0x212c21b830b02f2 0x133a0bcc3c3086e 0x2124c4cd089a)) (q (w 0xc609d803102f2 0xe74184843700c5 0x18e21b83c3099a 0x18f41ac832b00bd) (w 0x50421b83c30612 0x1f9c30c89068277 0x10dc1e1813b0402 0x41b8806306e2)))))) (q (q (q (q (q (w 0x18e018800103b2 0x5840cb803f06e1 0xc403185830862 0x3640ad85e680c7) (w 0xc40318255049e 0xb440df40318e5a 0x14c39c40638e5a 0x1ac08e85be81b3)) (q (w 0x6c40a285630cb2 0x334062800b061a 0x9340528125040a 0x253c2a7855b078e) (w 0x19f44b586f70a6a 0x88439680310a12 0xaac140806303c2 0x230c3fe81f5055a))) (q (q (w 0x5543b1406384aa 0x11ba035c1d70426 0x9432f40c582aa 0x4762ca8712819b) (w 0x24150811b0189 0x4742d7875304b2 0x964129411d8e26 0xc441b8413b8012)) (q (w 0x46c0c1813a82c3 0x1354284879b08de 0x10e43a3411b8012 0x177c10a872c8277) (w 0xa3411141798c22 0x60c0bc86f28307 0x1c8c38086e10e7e 0x12f429b85ee82f3)))) (q (q (q (w 0x173c070802b1306 0x1c641e780410d8a 0x10607d87010e2e 0x4241b883a10bdd) (w 0x164422b410988ea 0x4240d384950307 0x2426a84c3097a 0x65e099802a8213)) (q (w 0x1c0436680b90815 0x1c9402a826c8173 0x162c05c86c90dd2 0x4240cb81a708ae) (w 0x10cc0bc82d70082 0x840d58747087a 0x14142868145052a 0x219c45d88cd0f6e))) (q (q (w 0x95c00487010af2 0x46c3a984d50fc6 0x3343a140418276 0x149c02140b989ba) (w 0x33621984c1098a 0x13dc1b882470305 0x10c28a81a70746 0x13542bc802b0996)) (q (w 0x36a015c0050012 0x1cdc39785db01ee 0x1c0414081a7027a 0x147c0684043821e) (w 0x171a07bc59102c2 0xf94123836f12de 0x10c07b837d04fe 0x7c17c811b0056))))) (q (q (q (q (w 0x14003821d12ce 0x244066850b062a 0x2405c850d0356 0x1354219843d0fc6) (w 0x113c1be402b8af2 0x9cc07840438b22 0x10c1f284950b8a 0x1c048802b0986)) (q (w 0x6ac4b38315043a 0x7c05c850d0a16 0x242bc843d0866 0x1d1c08d84d50fc6) (w 0x1e6c12b813b0082 0x1c4c12c811d0e26 0x12140348100800f 0x74c09983710e7a))) (q (q (w 0x1d4c2d780fe8013 0xa34323402b8032 0x2dc22386110eb6 0x643a985650aee) (w 0x1c020c25f0e02 0x6cc06840438e7e 0x202034c2f90322 0x15dc208865b0bc2)) (q (w 0x1bcc39f80b7079e 0x1a8a040c0070086 0x1d4c0408091887a 0x20639f879b0032) (w 0x1cfc00c80910ea5 0x11ac23085fe8123 0x1d4c2b281708173 0x10c37980070032)))) (q (q (q (w 0x1e6c048873f0e5a 0xfbc05f80ea819b 0x176c2ec877b0b96 0x118405c80a7058e) (w 0xf3c2bb80cd08d6 0x1bcc00c87530aca 0x1cb418c80070086 0x24421f84b10e7e)) (q (w 0x2063cd83e70102 0x1d5c32d85e106ad 0x2dc048872d0102 0x1bcc3cd873f0aee) (w 0x20617080070086 0x51c23584610151 0x242422081710bb2 0x643a98565079e))) (q (q (w 0xf1435d4091816e 0x10f406b810f009e 0x24439680470456 0xac0c38747092e) (w 0x1cfc00c8753016e 0x10c37980810e02 0x43c078402b800e 0x6ac233827b0d36)) (q (w 0x6cc286874707be 0x7c1c0889b0a42 0x22ec26e85e305f2 0x1b414081450d9a) (w 0x15e402a875b0efa 0x82c396802b07ce 0x10e06884d5000e 0x11e45d82f907d5)))))))) (q (q (q (q (q (q (q (w 0x38c14c802101e1 0x1a437086cd119a 0x1c8c087812305f2 0x16bc06d83eb015e) (w 0x11c14a80551212 0x226c290874708ce 0x614110872d0056 0x177c06884d5000e)) (q (w 0x10e02186110c9e 0x10c3a983e70189 0x1ac3a94043830a 0x98439183e70b5e) (w 0x1d1a021c0430de6 0xac02180479136 0x13e180802a8087 0x1484157886b0bd1))) (q (q (w 0x10c38080d107ce 0x1c04170804f0e8e 0x1e840d5406b8086 0x70c116852100d2) (w 0x1a7417c89131176 0x34412f86f300aa 0x1c04015857909aa 0x1ac366872d0086)) (q (w 0xac44e804f0e8e 0x6dc39b402b8af2 0xfe43cd40438056 0x1cfa027c02b0e6e) (w 0x1cdc02788430c62 0x1cdc37587470056 0x176440a404f8056 0x125c17b80f3021e)))) (q (q (q (w 0x157422d827504de 0x37c0d5859104f6 0xb2400380b70af2 0x1374187850d0366) (w 0xfcc37984d501a2 0x237c3cd82610e8e 0x1cdc006857904ba 0x13c021872d0056)) (q (w 0x1cfc01580a0800f 0xfd43cd4007800e 0x22ec0158737000e 0x169a003c02b001a) (w 0x11dc1ed8881045e 0xee4425402b8b1a 0x186c2ef80d68087 0x35430688a4809f))) (q (q (w 0x1ae3c6806c80d3 0x1a2040c11100d1 0x2dc14682b905c6 0x6600c87530ad2) (w 0x6437084a90e7d 0x1d6c344820b10a2 0x246003874d0aea 0x13e416c84bf0ec5)) (q (w 0x22142c4854d0a9e 0x1c4a053c43d000e 0x1c0414682590122 0x1cdc053875304be) (w 0x1c6449987168123 0x77c24b80910e06 0x1f9a048c89b04b2 0xe741d18745033a))))) (q (q (q (q (w 0x9240be8370814f 0xf0c048810f099e 0x18f2048c43d014e 0x1efc0a8807900b2) (w 0x24639680070122 0x29e396843d0551 0x2a61dc83510c95 0x172c06188510dc1)) (q (w 0xa343ad860b047e 0x10f4307803f0ea6 0x1d342ba82610e46 0x1c04105857b000e) (w 0x15ec054800f04be 0x2a41b08327087a 0x3e39b843d0af6 0x3c01fc0410e7d))) (q (q (w 0xc24053872d0e6e 0x2142007c72d014e 0x82c37080d30c2a 0x108c38080a50186) (w 0x15d42bd825f07c2 0x24401f80070e9a 0x1640058045087a 0x17435d812700b6)) (q (w 0x1cb41308723001e 0x106240808c807f 0x29405b88970e7d 0x229448d8752814f) (w 0x29c06985db0f0e 0x1c0402086cd0516 0xfc39b83dd04be 0x16435d800b024e)))) (q (q (q (w 0x3c022805b00ba 0x984391843d0122 0x1c02007c6f50e5a 0x15c4314403f854a) (w 0x15c4057826a8083 0x205c34481ae80bb 0x27e04f87008123 0x28a053c2370e01)) (q (w 0x26c38040a38442 0x2a611987008137 0x1c0205cc2190e01 0xa7c38040c5853a) (w 0x3461108262819b 0x1c02069c22102b5 0x1eac38040df8462 0x3ae3b7870081c7))) (q (q (w 0x1c02078c221119d 0xfec38040f38faa 0x31e063870081ef 0x1c0207fc22107d1) (w 0x88404c401d803a 0x40611081288133 0x92a04ac0950e01 0x88412141098442)) (q (w 0x47610687008237 0xd3a015c02b0e01 0x240a094c2230396 0x13c120413b80a2) (w 0x2e406280a6809f 0x4e009827c8173 0x31643a88c502fd 0x4f62398483108d)))))) (q (q (q (q (q (w 0x19dc11e8547101d 0x54634c868f0c3a 0x46412086151029 0x1d7c39880af0416) (w 0x98437481671136 0x1c399857503be 0x155c4b380a682b7 0x1fc4438807d06fe)) (q (w 0x35a053c2970efe 0x8d41b84161814a 0x15d40a84171908e 0x1dec311415182ce) (w 0x5320bcc5690f0e 0x21541f6414d828e 0x18442e6864f0d4a 0x840e180d282fb))) (q (q (w 0x154442e84db0802 0x20f41b140218a9e 0x60e3d2875082ff 0x60c0c3c44b0e8d) (w 0x5402f81590a9e 0xdc41ed84770f06 0xdec1e183c70762 0x566184835f06b2)) (q (w 0x14c07481b70675 0x12c40ac83e7080e 0x20443e983708307 0x16ac3a988c50612) (w 0x3620c1c1830e7e 0x60c3a340d988fe 0x6641cf85328323 0x5c0e180d306e2)))) (q (q (q (w 0xc242a7885d09b6 0x18f423e81d90786 0x1e0c00a805e802f 0x18426681090282) (w 0x18f41e1830900f2 0x18626a822480bf 0x5c030805f0051 0x76423e818301b2)) (q (w 0x1e0a00bc1590322 0xc2402d80150212 0x5c0628746802b 0x1efc3a840178306) (w 0x5c3a8405b802e 0x3c01087a4802f 0x3a2007c309067a 0xd541cf800f0d4e))) (q (q (w 0x5c003861f0676 0x3e184815900b6 0x1643fd863d0925 0x1e0c387811b0ab2) (w 0x3c00281010132 0xc4c05140058612 0xff4202855907ba 0xdc2002c309000a)) (q (w 0x2c3fd8059114e 0x2342ac83db01e2 0x1418483fd0da6 0x2c1d88134801f) (w 0xc241ee837101e2 0xdc41d882a6802f 0x1e0c04b800a8043 0x122c23c8021002e))))) (q (q (q (q (w 0x5e1848005001e 0x11e400b801502fd 0x161848005001e 0xc24002801d0015) (w 0x841dd8518801f 0x3cc2ac80ea802b 0xc2400a800e802f 0x1d42007c005002e)) (q (w 0xc243e981d9030e 0x562a78589001e 0x1e0c00a80a90f3d 0x16002800f07b6) (w 0x4940028437030d 0xdc2007c005085a 0x2dc034401587b6 0x3c21d8750802f))) (q (q (w 0x148c0714005800a 0xf4417d8872801f 0xfb41f580110296 0x46348877b1152) (w 0x11b41e781210d7d 0xd42ce401d8076 0x1dc3de83708043 0x65201ac4310c1e)) (q (w 0x9941d9850904d2 0x16609282391136 0xdc202dc20104c9 0x81c30781f51232) (w 0x1f202cc0590bf6 0x96c379405f85f2 0x16423f828480c3 0x1f041b840698e6e)))) (q (q (q (w 0x23602c825a80f3 0x25e02c875f0ea1 0x178422e856104cd 0x22dc348877b0d32) (w 0x234379850300d2 0x1cb41c480970ae2 0x120c23983710562 0x16602c82970efe)) (q (w 0x6a2034c6710e6d 0x37c435404b8096 0x25e2d986f2811b 0x22da04cc1790d21) (w 0x28e27e857102a2 0x1cea054c1fb0de5 0x8e42ba8709000e 0x205c43f88ec818b))) (q (q (w 0x3a613086f281b3 0x912062c5770189 0x148401e40eb8ae2 0x22e2b8808a807b) (w 0x4a048c5710121 0x167c0074013807e 0x3c60fc86f2801f 0x1bca079c2010de5)) (q (w 0x954379410984b2 0x4d610186f28237 0x1bca0a5c1f10de5 0x53c379415182ea) (w 0x5660cf86f2829f 0x992069c18501a5 0x6140684175830a 0x20c410882ca81a3))))))) (q (q (q (q (q (q (w 0x1a6430e805d0c26 0x47c10f417f8b0e 0x41e25281068307 0x11ea0c2c3af0b81) (w 0x6aa0c8c58d055a 0x138a078c0f10296 0x14d20cac50b061e 0xef4285819781e6)) (q (w 0x67625486b08333 0x67e1ec885910d1 0x8a0d3c2871271 0x21c40aa818f0056) (w 0x142447b84d50efe 0x83a011c57f052e 0x23b2015c5630132 0x48c04240998132))) (q (q (w 0x5520d4c5030ac2 0x142432b877f10e2 0xfac140805e8363 0x514348877b02f2) (w 0x861bc80210b3a 0x1f202fc18d0361 0xa040a2894b1252 0x1d34107802b1152)) (q (w 0xf9c234850900be 0x23dc4a7402b8ac6 0x1f62818563010a 0x46436681650dc1) (w 0x1439641658246 0x1cdc0b2800d00fa 0x1d1c2d88723030e 0x154c2ab80f680fb)))) (q (q (q (w 0xa5c3f885090efe 0x61c2d8872300fa 0x1f63a38737001a 0x61a07bc11b126d) (w 0x82c2ea41b18fe2 0x203406d41b78c06 0x56408d80450e26 0x6c414087fd0346)) (q (w 0x1f403080f302ca 0x1c8c0c3800d0e6e 0x13c203ec7470b62 0x5961b881b30666) (w 0x61c00686e300f9 0x25d417f871280fb 0x5441b341a38042 0xb3c0d180608363))) (q (q (w 0x110c2118425095e 0xdb41b583e70b0a 0x155448e86cd08d2 0x154c2c781ab0362) (w 0xde447841a38a9a 0x6ac05281b1129e 0x15342a9858f0346 0x247436681230ac2)) (q (w 0x68e28780f30d66 0xde20d9c2970b45 0x23040db41bf80be 0x4940d181b301ee) (w 0x143c07986b3037e 0x1c8c0c3807d07ce 0x14d207bc7470b62 0x3cc07b851106f6))))) (q (q (q (q (w 0x143c3a385b10e46 0x6a439640f7830e 0x6340118173129e 0x247436680f70056) (w 0x61c2d88723024a 0x752011c07d0e8e 0x29c396814501ce 0x17dc1f3829710e2)) (q (w 0x15843a6820f0d32 0x1bc01087ae8057 0x1b3425c8119055a 0x1c8c39681a9010a) (w 0x1aec27f894f0b62 0x83c34c85e10e16 0x5d2010c5610e9a 0xac010833d00c6))) (q (q (w 0x17c2d887230b0a 0x61c3a385b10e46 0x1b82010c07d07ce 0x1c4c05280af021a) (w 0x13f42ed806301aa 0x114c09181b702f2 0x1b34248828108ba 0x78c0d987f10b42)) (q (w 0x14942c6819103ca 0x14b429a839906e2 0x1d3407983e70a12 0x8c03e8187129e) (w 0x1d1c2d887230042 0x61c03e83e700be 0x863a385b10e46 0x1a6430e81670f51)))) (q (q (q (w 0x245a011c68f0cee 0x3c426d87df1232 0x1dfc3b182730aa6 0xde445b402b8a12) (w 0x5e43488155129e 0x3c445a80cd0502 0x11742fd83b30a6a 0x142439b80210056)) (q (w 0x10c061814280bf 0x14943c982b7084e 0x183c35381350296 0xf0c02b8949006a) (w 0x1cfc010805f0862 0x1b8202fc2dd00a6 0x43c08b84cb0952 0x1cfc1b883bd010a))) (q (q (w 0x844a7850300a6 0x212031c5610e5a 0x129c06e807d821e 0x843b1858d00c6) (w 0x140c2b080530e7e 0x212031c94f0e5a 0x18c24386cd0242 0x140c0108561129e)) (q (w 0x148404a40638e5a 0x1d8c09680d301c6 0x5540da80250efe 0x18c26a88f710ce) (w 0x142439b80530e7e 0x1fc0a1405f80be 0x109c1b080430186 0x76c2928793056e)))))) (q (q (q (q (q (w 0x252401a860f0d4e 0x17c21883c300ae 0xb74029873f0042 0xbe2a2802e806b) (w 0x441f680ab1212 0xa3c2f0877b0cee 0x26434c86910d1e 0xc383401191da)) (q (w 0x1ca2021c71700b2 0x1dfc0ee828105f2 0x17e47686990b9a 0x1b52031c71509fa) (w 0x43c08888890952 0x1540c185e50d6a 0x1cfc3bf802b038a 0x84021856100a6))) (q (q (w 0x13f403180350e2a 0xd402187150e3a 0xa12031c94f0042 0x164001822900be) (w 0x8401a804300c6 0x1584008405f929e 0x3c493401189fa 0xbc055400f812e)) (q (w 0x1dec33b80d707da 0x1a64348868f0bc2 0x13f42b08055041e 0x6f4008800f005f) (w 0x10c25887150e3a 0xe2422e894f006a 0x8402f85fb0766 0x3c2b081ea8023)))) (q (q (q (w 0x8a438686c3005e 0x4402c80030e0a 0x121c2fd83890766 0x10c4a7805f08ba) (w 0x34a001c021006a 0x219c0da800f804a 0x142401584d511ee 0x252008c0210006)) (q (w 0x31c29085090546 0x14c39f80030022 0xdc2001c00302aa 0x1cfc081860f067e) (w 0x46010800300a6 0x114012c2f91081 0x183c021817102d2 0x43c09e84830862))) (q (q (w 0x1cfc00185fb00ee 0x44010803500a6 0x11fc05e87968007 0xc215860f11a6) (w 0xe01080530e7e 0x10439040118052 0x180c14082f7021e 0x1d2c388856d0416)) (q (w 0xb7400180210962 0x362014c5630022 0x1d2c38886df0ada 0x10e09f873c806b) (w 0x55a029c58502e9 0x17340d74059827e 0x161c34c87130d9a 0xa62b1894f0052))))) (q (q (q (q (w 0x1c4c39b82df05ed 0xa42c3813f0d32 0xde44a780110042 0x401040298ac6) (w 0x161402d80288003 0xb1401a40298022 0x16643c885fc806b 0x1d6c0b581a70522)) (q (w 0x82c04580bf0efa 0x158c4a787130e9a 0x18742e6877b006a 0xc45b86990d22) (w 0x1cdc1bc894f0022 0x1d4a014c0290582 0x6bc36640358006 0x1a642e680350e26))) (q (q (w 0x253c1bc85630b0e 0x1aec18e85ec80b7 0x10ac1d5873f0e9a 0x12040bb88990e82) (w 0x161c34b863900b6 0x253c39680110042 0x17e014856306f2 0x128c019c03306e1)) (q (w 0x21ba031c42b094e 0x1cfc389874d016e 0x4fc24b875d00c6 0x23b402d805f0d1e) (w 0xde44a7872d0042 0x1e2014c0110052 0x10ac09c80b501fa 0x10602086e080b7)))) (q (q (q (w 0x203a02fc0610021 0x13b401785450636 0xbdc01f86cd08da 0x6b40bf86e10272) (w 0x39c41581e903a2 0x15401a874d02ce 0x187439b802100be 0x1a443bd86990bee)) (q (w 0x1fa42c3868f0cee 0x253c1bc872d0006 0xbe38980110052 0x17e008802900c1) (w 0x7440d6821112e5 0x8c415823d0636 0x1d340b380e70146 0xbc160805f00aa))) (q (q (w 0x1a642fb861d0e6e 0x1fa42c3868f0cee 0x253c1bc872d0006 0x5fc37040238e26) (w 0x39c02d81d1035a 0x17dc33b873f0bae 0x1a3c0af81670c3a 0x157c2c3874d0d32)) (q (w 0x253c0108055006a 0x1c4c008872d06f2 0x4401480610046 0x8c08d80108047) (w 0x16414081288053 0x1aec41786cd00de 0xbe05681150222 0xf7c1f6845d0341))))))))) (q (q (q (q (q (q (q (w 0x42c13880cb079a 0x43c01786e10952 0x15448485e5014a 0x42b183790022) (w 0x17342f080210046 0x20d4348877b0d32 0x1cb439b894f0052 0x10541d38524805f)) (q (w 0x1aec36683c90382 0x1ebc28681150222 0x211402a85e5021e 0xbc16882cd00f6) (w 0x1cb400880210052 0x8c11c8379129e 0xa6c019402f8ac6 0x19ba019c42b0f82))) (q (q (w 0x1d542a483d50a76 0x150c016859a80b7 0x1b34149806d019e 0x125c265896d08ba) (w 0xdcc1d581f300b6 0x1cfc18e821704a2 0xf9c2b180210066 0x173401a874d005e)) (q (w 0x1d74348869f0d32 0x1a5c31c868f0cee 0x253c396837911da 0x158c014807d0052) (w 0x7841bc894f0e5a 0x722011c0110046 0x1434271801f05d6 0xe200fc2cf029e)))) (q (q (q (w 0x13542908151007a 0x1f8c12380588053 0x22016c4d501de 0x1564005824d013a) (w 0x1d403985530ab6 0x14840bd81e7093e 0xb4c2c0809300b2 0xa0404086cc8013)) (q (w 0x2e05782f700b2 0x9e413b819b0d99 0x2c16082db0122 0x1c4c008802101f6) (w 0x4ec1e486ba8017 0x14142ef8197005f 0x1b343ad80c10c22 0x8417b80590502))) (q (q (w 0x4407980350e5a 0xf7c00586e1003e 0x13540b281b10946 0x439b857f0332) (w 0x3cc01180350042 0x162005c7130022 0x574075401f8052 0x182c02285cb02b2)) (q (w 0xa610581af00d6 0x56200fc0f3003d 0x14cc46e84f5006e 0x3cc011852102a2) (w 0xfe429e40378022 0xa6413b80f50036 0x120400f80370356 0x137c28680290d9a))))) (q (q (q (q (w 0x2dc0cc84d510ca 0xf9c019800d0e7e 0x8c01a80210016 0x2e389801101e6) (w 0x1b3435d805105a9 0x82c005813f0282 0x1cb400880210e26 0x2e008811b006a)) (q (w 0x4543e5401b80a6 0xf2441286bb0c76 0x1fd429a83170756 0x1ebc03d82470a1a) (w 0x1f8c11c805500b2 0x176c017401f89aa 0x11b428281790a6a 0x7c36682930182))) (q (q (w 0x4401080010e6e 0x2c28180350046 0xb200fc01b0e5a 0x1d0424b840d062e) (w 0x1b84058826b0d76 0x8c00880090902 0x1cfc00d85030ac6 0x71c41a868f0eba)) (q (w 0x1cb4010801f0066 0x5bc08340098016 0x13540ca801506e2 0x1aec10480a5026e) (w 0x1b406b87af0dc2 0x2436688cb0276 0x20d434c85e10b9a 0xcc006873f038e)))) (q (q (q (w 0xc010801f07ce 0x15428180350022 0x160411c872d0016 0x36a004c0230036) (w 0x105c08a88d11052 0x121425484cf0dc2 0x3941b883bd0086 0x14fc16a4015843a)) (q (w 0x63c00a86cd0306 0x8c01080010e6e 0x1cb400580550a06 0x20bc42281f503d2) (w 0x240fe807b006a 0x93200ac0110036 0x1a640ae85e102c2 0xcc0e388350bae))) (q (q (w 0x211403d821d002a 0x8400481e903fa 0x15428185630022 0x6c2c0872d0016) (w 0x14fc2f240098046 0x50436686bb05aa 0x154004810f027e 0x158c01a800b0a06)) (q (w 0x2639680110042 0x35a005c01100c2 0xb3a00ac055015e 0x8c00a86e1023a) (w 0x161c34c85e10e26 0xd42af81e1126e 0x44004800b0a06 0x1b3401f82f70e5a)))))) (q (q (q (q (q (w 0x137a00ac0110012 0x47417c80c901be 0x17941f5811109aa 0x154011846d0306) (w 0x24dc2c386910ef6 0x2c28180350abe 0x6e39680110012 0x4740ca80130191)) (q (w 0x1aec1e486bb0dc2 0x1cfc05b85390586 0x6c39b800d0066 0x1c4c02a8023002a) (w 0x24dc2c386990bc2 0x140c01a855f03c2 0x4400480210016 0x30c0ce40138e5a))) (q (q (w 0x2e404f809b0002 0x9c0a2884501c2 0x161c34c85f703d2 0x20bc02e86e1126e) (w 0x157c010800b0a06 0x240f087130e5a 0xd4008801303fa 0x1b3408f8084802b)) (q (w 0x24dc009882f002a 0x1cb4005850303c2 0xd42af80110012 0x1aec02e81d48027) (w 0x4c09c81410dc2 0x2c28180350abe 0x44010872d0012 0x133c1c283708013)))) (q (q (q (w 0x2e21880770492 0xdc41bf808902a5 0x1dc0058249099e 0x841e180010862) (w 0x2400280110012 0x2bc149888e8027 0x43c3a986e10d9a 0x1c4c0098139027e)) (q (w 0xcf401080030062 0x4403080110012 0x3b43f480408027 0xc01887130002) (w 0x840878009067a 0x20c35d40158022 0x146c00585e10382 0x83c10d80150d32))) (q (q (w 0x1d34057816709fe 0x3b41e187e90dc2 0xc01887130002 0x44004833d0042) (w 0x8400080570026 0x600480050012 0xdc2001c07106e1 0xba439b40098712)) (q (w 0x22fc00180868017 0xedc1b84003825e 0xe09a88bf0006 0x7341b880e10209) (w 0x4c415684ad123a 0x123c00487808023 0xa004c2810512 0x22001c045025e))))) (q (q (q (q (w 0x72c14082830ee2 0xc35d4009856a 0x12b42ef82b301b6 0x89c36786e10c22) (w 0x1d3410580090aea 0x10d408487130e5a 0x12e40898569000e 0x119422f82dd08ba)) (q (w 0x2616e81128007 0xe00480030141 0x21d40cf40138016 0x210c44180ff0202) (w 0x15ec00983d9085e 0x11740018009000e 0x3c26d40038bd2 0x14243b185530fbe))) (q (q (w 0x4e15a81a5001f 0x4a004c0a10011 0xf9c005875308ba 0x11c00185af0012) (w 0x7dc292852a8007 0x4bc1e080670a16 0xe00187508013 0x11743918511001d)) (q (w 0x3a4391400b8006 0xe001800b0027 0xc3df85a90e6d 0x1d42001c7510e8e) (w 0x6e2001c0031136 0x64a005c3d307a2 0xc6c346401582c6 0xbec2a2816d09d6)))) (q (q (q (w 0x193c1f587b505fa 0x1d6c30b86790c22 0x6e2ba820b02f2 0x209200fc63507d5) (w 0x1dec31b83ed0016 0x15400f85db0bba 0x7e0bc87d08017 0x1d42010c28b0242)) (q (w 0x56c36c40138026 0x9e003874c8047 0x7941bd84910215 0xaac3fe82f3001e) (w 0x21ac00885350a5a 0x1dd439a82c5031a 0x3e3df80070046 0xa04156801b0d99))) (q (q (w 0x12c4007875310d6 0x15402780a50a02 0x15d40b3820b03be 0x181a007c7bf004e) (w 0x73c0f78149030a 0x39c0c9864f029a 0x18440be88930e16 0x1d6c30b85db0be6)) (q (w 0x13c059850102f2 0x15d40b3820b00aa 0x2c38540118ace 0xa0441c86bb075a) (w 0x1cdc37082c50022 0x13c057800f0ace 0x140402a820b000e 0x9c2ba816703be))))))) (q (q (q (q (q (w 0x4c00185bd0f7e 0x1c8c3a880470ea2 0xe4c36784a08017 0x15141e884bb09ce) (w 0x19a41a28341068e 0x12406d83eb07da 0x176c33586790c9e 0x15a43ad81790c22)) (q (w 0x3e2ba812b0e6e 0xa04435828d0ea5 0x1c4a007c027001e 0x101c3df800f0212) (w 0x3e44d87470e5a 0x21ac140801f0e6d 0x1efc00780550256 0x226c3a3872d0bd2))) (q (q (w 0x10d400587510006 0x52402540038ea2 0x3e09287528017 0x1cfa008c6ad0e99) (w 0x241b8401b8006 0x17d400a82268013 0x176c2ee81470f0e 0x7b415981bb0016)) (q (w 0x2e02a8501024e 0x5600986af0035 0x7e46f847f0ef1 0x2ec015832f0c89) (w 0x1c0018509003e 0x6c05b80130ea2 0x102435d4003867a 0x120400b810f024e)))) (q (q (q (w 0x237c4a0832f0d9a 0x6c05b87510872 0x1d4c39b8013051a 0x1cb2001c0150006) (w 0x237c2a7800d0f3e 0x5400187370ea2 0xe3a881090e26 0x4c00d80190e25)) (q (w 0xe3a881090006 0x1d42006c1df01a1 0x57c3894013804e 0x34001801b0026) (w 0x14b2006c0030ea2 0x7fc286806501f2 0x16540064015834a 0x6c2f580178ea2))) (q (q (w 0x1cdc46f87468033 0x643a8800d0afa 0x7e23680208033 0x62c16b81370011) (w 0x4cc35d83c9002a 0x1d1c36686e10016 0xa340068751000e 0x29400b803b0b5e)) (q (w 0xc00d81890162 0xec00f80130ad2 0xc00d80550032 0x15f42744003802e) (w 0x16bc0018751001a 0x6400b801b0076 0x2603080038002 0x2a2005c0010ea1))))) (q (q (q (q (w 0x1efc005400d8006 0x2a400540138e7e 0x1400840158006 0x4c00a800b000e) (w 0x60400540058e26 0x1a2002c003000a 0x4e0028735086a 0x4c01d84350e7d)) (q (w 0x1439b40138016 0x1b9401284e2802b 0x143a98509011a 0x3439680550006) (w 0x1d7c39180150256 0x4e00580130006 0x4a00ac0030ebd 0x4e00580150f92))) (q (q (w 0x1d1a001c0030301 0x226c00540138026 0x343a840178026 0x2dc231823a801b) (w 0x214c1b840198aca 0xb1c37081330316 0x59c00e86cd0032 0x153c4a085650ff6)) (q (w 0x10f415d808f0e6e 0x31400283c30ea2 0x1cfa007c00d001e 0x3c3a880070022) (w 0x4c00b8001001a 0x1c74003804c801b 0x57c0ef8750800f 0x1cfc00087230012)))) (q (w 0x1d42004c017001a 0x40048007002a 0x4c002800d002e 0x580030e26) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h44 h63 h64 h92 h114 h116 h120 h122 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2607348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1226 120),(R Z2167 u122 122),Z3524⟩,⟨Z400,Z1500,Z2368,Z3821⟩,⟨Z757,(R (R Z1735 u33 33) u50 50),Z2657,(R (R Z4049 u63 63) u127 127)⟩,⟨(R Z983 u81 81),(R u101 Z1937 101),(R u121 Z3040 121),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),Z1288,Z2218,Z3610⟩,⟨Z505,Z1536,(R Z2408 u63 63),Z3875⟩,⟨(R u12 Z789 12),Z1775,(R u120 Z2839 120),Z4077⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),(R (R Z3205 u122 122) u128 128),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1365 u28 28),(R Z2273 u76 76),Z3665⟩,⟨Z550,Z1553,Z2472,Z3944⟩,⟨Z823,Z1822,(R u57 Z2924 57),Z4134⟩,⟨(R u85 Z1108 85),(R u120 Z2053 120),Z3325,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1438 92),Z2335,Z3749⟩,⟨Z647,(R u64 Z1615 64),(R (R u114 Z2592 114) u122 122),(R (R Z3980 u63 63) u127 127)⟩,⟨Z942,(R Z1869 u116 116),(R u57 Z2949 57),Z942⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),Z3439,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2188,Z3560⟩,⟨Z405,Z1511,Z2372,Z3833⟩,⟨Z774,(R u114 Z1752 114),(R u120 (R u114 Z2790 114) 120),Z4055⟩,⟨Z999,Z1958,(R (R (R Z3099 u116 116) u122 122) u128 128),Z999⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1312 u10 10) u28 28),Z2222,Z3632⟩,⟨(R u12 Z515 12),Z1540,Z2415,Z3891⟩,⟨(R u12 Z795 12),Z1797,(R u120 Z2889 120),Z4107⟩,⟨(R u85 Z1066 85),Z2009,(R (R Z3210 u122 122) u128 128),(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z150 12),(R u92 Z1373 92),(R u37 Z2284 37),Z3707⟩,⟨Z556,Z1565,(R Z2484 u128 128),Z3950⟩,⟨Z897,(R Z1840 u44 44),(R u57 Z2928 57),Z4151⟩,⟨Z1128,(R u120 Z2057 120),Z3335,Z1128⟩⟩,⟨⟨Z291,(R u92 (R Z1446 u76 76) 92),Z2342,Z3757⟩,⟨Z660,(R Z1627 u28 28),Z2616,Z4023⟩,⟨Z946,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2956 57),Z946⟩,⟨Z1182,(R Z2138 u44 44),Z3491,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1248 57),(R Z2194 u44 44),Z3569⟩,⟨(R u65 Z450 65),Z1518,Z2377,Z3859⟩,⟨(R u12 Z778 12),(R u114 Z1757 114),(R u120 Z2794 120),Z4063⟩,⟨(R Z1013 u28 28),(R u37 Z1969 37),(R u121 Z3150 121),(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1325 92),Z2254,Z3649⟩,⟨(R u12 Z519 12),Z1544,Z2435,Z3901⟩,⟨Z806,Z1801,(R (R u120 Z2909 120) u128 128),Z4115⟩,⟨(R u21 Z1080 21),(R u120 Z2043 120),(R u64 Z3283 64),(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z159 12),(R u92 Z1422 92),(R u101 Z2310 101),Z3715⟩,⟨(R Z560 u76 76),Z1584,Z2488,Z3964⟩,⟨(R u114 Z924 114),Z1845,(R u121 Z2937 121),(R (R Z4166 u63 63) u127 127)⟩,⟨(R u21 Z1133 21),(R u57 Z2070 57),Z3372,(R u21 Z1133 21)⟩⟩,⟨⟨Z335,(R u85 Z1481 85),Z2356,Z3764⟩,⟨Z718,(R u92 Z1643 92),(R Z2641 u116 116),Z4032⟩,⟨(R Z959 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3003 57),(R Z959 u17 17)⟩,⟨(R u120 Z1215 120),(R (R Z2143 u10 10) u44 44),Z3506,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1268 121),Z2205,Z3577⟩,⟨Z495,Z1529,Z2383,Z3864⟩,⟨(R u12 Z784 12),Z1770,Z2799,Z4069⟩,⟨Z1027,(R u101 Z1987 101),(R u64 Z3174 64),Z1027⟩⟩,⟨⟨(R u65 Z125 65),Z1341,Z2261,Z3658⟩,⟨Z528,Z1548,(R u64 Z2451 64),Z3915⟩,⟨Z813,(R Z1814 u97 97),(R u57 Z2917 57),Z4124⟩,⟨(R u85 Z1103 85),Z2048,Z3319,(R u85 Z1103 85)⟩⟩,⟨⟨Z177,(R u92 Z1429 92),(R u101 Z2322 101),Z3722⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1596,(R u114 Z2586 114),Z3970⟩,⟨(R u114 Z929 114),(R Z1865 u116 116),(R u121 Z2942 121),(R u114 Z929 114)⟩,⟨(R u85 Z1156 85),(R u121 Z2093 121),Z3432,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z352 u69 69),(R u85 Z1488 85),Z2362,Z3786⟩,⟨Z723,Z1712,(R Z2645 u116 116),Z4038⟩,⟨Z972,(R u101 Z1932 101),(R u121 Z3027 121),Z972⟩,⟨(R u120 Z1221 120),Z2158,Z3517,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u120 Z1227 120),(R Z2168 u122 122),Z3525⟩,⟨Z401,Z1501,Z2369,Z3823⟩,⟨Z763,(R (R Z1737 u33 33) u50 50),Z2667,Z4050⟩,⟨(R Z985 u81 81),(R u101 Z1938 101),(R u121 Z3041 121),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1309 u10 10) u28 28),Z2219,Z3613⟩,⟨(R Z506 u76 76),Z1537,Z2409,Z3876⟩,⟨(R u12 Z790 12),Z1782,(R u120 Z2842 120),(R (R Z4078 u63 63) u127 127)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),(R (R Z3206 u122 122) u128 128),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1366 u28 28),(R Z2275 u76 76),Z3666⟩,⟨Z551,Z1554,Z2474,Z3945⟩,⟨(R Z824 u76 76),Z1828,(R u57 Z2925 57),Z4138⟩,⟨(R u85 Z1109 85),(R u120 Z2054 120),Z3327,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z272 u5 5),(R u92 (R Z1441 u76 76) 92),Z2336,Z3752⟩,⟨Z648,(R u64 Z1616 64),(R (R (R u114 Z2593 114) u116 116) u122 122),Z4017⟩,⟨Z943,(R Z1870 u116 116),(R u57 Z2950 57),Z943⟩,⟨(R u85 Z1170 85),(R u121 Z2109 121),Z3445,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1239 57),(R Z2191 u44 44),Z3563⟩,⟨(R u1 Z421 1),Z1512,Z2373,Z3840⟩,⟨Z775,Z1753,(R u120 (R u114 Z2791 114) 120),Z4056⟩,⟨Z1005,(R u37 Z1959 37),Z3105,Z1005⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1314 u10 10) u28 28),Z2250,Z3639⟩,⟨(R u12 Z516 12),Z1541,Z2417,Z3896⟩,⟨(R u12 Z796 12),Z1798,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4111⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2011,(R u64 Z3276 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u12 Z155 12),(R u92 Z1375 92),(R u37 Z2287 37),Z3708⟩,⟨Z557,(R Z1577 u63 63),(R Z2485 u128 128),Z3958⟩,⟨(R (R Z906 u17 17) u50 50),(R Z1842 u44 44),(R u57 Z2929 57),Z4152⟩,⟨Z1129,Z2059,Z3337,Z1129⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1449 21),Z2346,Z3759⟩,⟨Z687,(R u92 Z1633 92),Z2618,Z4025⟩,⟨Z954,(R u101 Z1889 101),Z2999,Z954⟩,⟨Z1188,(R (R Z2139 u10 10) u44 44),Z3495,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1251 57),(R Z2195 u44 44),Z3570⟩,⟨Z455,Z1519,Z2379,Z3861⟩,⟨Z781,(R u114 Z1758 114),(R u120 Z2795 120),(R (R Z4064 u63 63) u127 127)⟩,⟨(R Z1014 u28 28),(R u37 Z1972 37),(R (R Z3155 u117 117) u127 127),(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1328 92),Z2255,Z3651⟩,⟨(R u12 Z520 12),Z1545,Z2439,Z3902⟩,⟨Z807,Z1808,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4117⟩,⟨(R u21 Z1081 21),(R u120 Z2045 120),(R u64 (R Z3290 u56 56) 64),(R u21 Z1081 21)⟩⟩,⟨⟨Z160,(R u92 Z1424 92),(R u101 Z2311 101),Z3716⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z1585,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3965⟩,⟨(R u114 Z925 114),Z1849,(R u121 Z2939 121),(R (R Z4167 u63 63) u127 127)⟩,⟨(R u21 Z1140 21),(R u57 Z2074 57),Z3375,(R u21 Z1140 21)⟩⟩,⟨⟨Z343,(R u85 Z1482 85),Z2358,Z3773⟩,⟨Z719,(R u92 Z1644 92),(R Z2642 u116 116),(R (R Z4033 u63 63) u127 127)⟩,⟨(R Z962 u17 17),(R u37 Z1906 37),(R u57 Z3013 57),(R Z962 u17 17)⟩,⟨Z1216,Z2145,Z3509,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z1271 121),Z2206,Z3578⟩,⟨Z502,Z1530,Z2387,Z3866⟩,⟨Z785,Z1771,Z2806,Z4070⟩,⟨(R u92 Z1029 92),(R u101 Z1988 101),Z3183,(R u92 Z1029 92)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1362 u28 28),Z2263,Z3660⟩,⟨Z531,Z1549,(R Z2457 u44 44),(R (R Z3917 u63 63) u127 127)⟩,⟨Z817,(R Z1817 u97 97),(R u57 Z2918 57),Z4126⟩,⟨(R u85 Z1104 85),(R u120 Z2049 120),Z3321,(R u85 Z1104 85)⟩⟩,⟨⟨Z183,(R u92 Z1431 92),Z2325,Z3724⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R Z1605 u127 127),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3974⟩,⟨(R Z930 u81 81),Z1866,(R u121 Z2943 121),(R Z930 u81 81)⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),Z3433,(R u85 Z1159 85)⟩⟩,⟨⟨Z365,(R u85 Z1490 85),Z2365,Z3789⟩,⟨Z724,Z1723,Z2646,Z4041⟩,⟨Z980,(R u101 Z1933 101),(R u121 Z3028 121),Z980⟩,⟨Z1222,Z2161,Z3519,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1228 120),(R Z2169 u122 122),Z3545⟩,⟨Z403,Z1506,Z2370,Z3825⟩,⟨Z771,Z1749,Z2753,Z4053⟩,⟨Z989,(R u101 Z1939 101),Z3052,Z989⟩⟩,⟨⟨(R u65 Z71 65),(R Z1310 u28 28),Z2220,Z3619⟩,⟨Z512,Z1538,Z2412,Z3879⟩,⟨Z792,(R Z1788 u33 33),(R (R Z2858 u117 117) u127 127),Z4103⟩,⟨(R u85 Z1060 85),(R u101 Z1999 101),(R (R Z3207 u122 122) u128 128),(R u85 Z1060 85)⟩⟩,⟨⟨Z141,(R u92 Z1369 92),Z2276,Z3668⟩,⟨Z554,Z1558,Z2479,Z3946⟩,⟨Z883,Z1831,(R u57 Z2926 57),Z4139⟩,⟨(R u85 Z1110 85),Z2055,Z3328,(R u85 Z1110 85)⟩⟩,⟨⟨Z287,(R u92 (R Z1444 u76 76) 92),Z2340,Z3753⟩,⟨Z654,(R u64 Z1622 64),Z2594,Z4018⟩,⟨Z944,(R u37 Z1873 37),(R u57 Z2952 57),Z944⟩,⟨(R u85 Z1171 85),(R Z2112 u97 97),Z3458,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1242 57),(R Z2192 u44 44),Z3564⟩,⟨(R u65 Z434 65),Z1513,Z2374,Z3854⟩,⟨Z776,(R u114 Z1754 114),(R u120 (R u114 Z2792 114) 120),Z4058⟩,⟨(R Z1010 u28 28),(R u37 Z1960 37),(R u121 Z3137 121),(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1316 92),Z2251,Z3641⟩,⟨(R u12 Z517 12),Z1542,Z2421,Z3897⟩,⟨Z801,Z1799,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R (R Z4113 u63 63) u127 127)⟩,⟨(R u21 Z1077 21),Z2029,(R u64 Z3277 64),(R u21 Z1077 21)⟩⟩,⟨⟨(R u12 Z156 12),Z1393,(R u101 Z2304 101),Z3710⟩,⟨Z558,Z1580,(R Z2486 u128 128),(R (R Z3960 u63 63) u127 127)⟩,⟨(R (R Z908 u17 17) u50 50),(R Z1843 u44 44),(R u121 Z2935 121),(R (R Z4153 u63 63) u127 127)⟩,⟨(R u21 Z1130 21),Z2064,Z3339,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1475 85),Z2348,Z3762⟩,⟨(R Z692 u10 10),(R u92 Z1637 92),Z2636,Z4027⟩,⟨Z956,(R u101 Z1891 101),(R u57 Z3001 57),Z956⟩,⟨Z1199,(R (R Z2140 u10 10) u44 44),Z3500,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1256 u17 17),Z2198,Z3572⟩,⟨Z491,Z1524,Z2380,Z3862⟩,⟨(R u12 Z782 12),(R Z1760 u97 97),(R u114 Z2796 114),Z4067⟩,⟨(R Z1015 u28 28),(R u101 Z1985 101),Z3158,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),Z1331,Z2257,Z3653⟩,⟨(R u12 Z521 12),Z1546,(R u64 Z2443 64),Z3903⟩,⟨Z811,Z1811,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4122⟩,⟨(R u21 Z1082 21),Z2046,Z3317,(R u21 Z1082 21)⟩⟩,⟨⟨(R u12 Z161 12),(R u92 Z1425 92),(R u101 Z2317 101),Z3718⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1587,(R u121 (R u114 Z2516 114) 121),Z3966⟩,⟨(R u114 Z927 114),Z1851,(R u121 Z2940 121),(R u114 Z927 114)⟩,⟨(R u21 Z1141 21),(R u57 Z2076 57),Z3399,(R u21 Z1141 21)⟩⟩,⟨⟨Z346,(R u85 Z1484 85),Z2359,Z3774⟩,⟨Z720,(R u92 Z1649 92),(R Z2643 u116 116),Z4034⟩,⟨Z969,(R u37 Z1910 37),(R u57 Z3014 57),Z969⟩,⟨(R u120 Z1217 120),Z2154,Z3512,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1274 121),Z2214,Z3579⟩,⟨Z503,Z1532,Z2389,Z3868⟩,⟨Z786,Z1773,(R (R (R Z2830 u53 53) u56 56) u63 63),Z4072⟩,⟨(R u92 Z1032 92),(R u101 Z1995 101),Z3194,(R u92 Z1032 92)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1363 u28 28),Z2266,Z3661⟩,⟨Z532,Z1551,Z2462,Z3940⟩,⟨Z818,Z1818,(R u57 Z2921 57),Z4130⟩,⟨(R u85 Z1106 85),(R u120 Z2051 120),Z3322,(R u85 Z1106 85)⟩⟩,⟨⟨Z186,(R u92 Z1433 92),Z2329,Z3742⟩,⟨(R Z644 u5 5),Z1606,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3978⟩,⟨Z936,(R Z1867 u116 116),(R (R u121 Z2945 121) u122 122),Z936⟩,⟨(R u85 Z1166 85),(R u121 Z2100 121),Z3436,(R u85 Z1166 85)⟩⟩,⟨⟨Z376,(R u85 Z1493 85),Z2366,Z3792⟩,⟨Z734,Z1727,Z2655,Z4047⟩,⟨Z981,(R u101 Z1934 101),(R u121 Z3029 121),Z981⟩,⟨(R u120 Z1223 120),(R Z2164 u122 122),Z3521,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1229,Z2170,Z3550⟩,⟨Z404,Z1507,Z2371,Z3830⟩,⟨Z773,(R u114 Z1750 114),(R (R (R Z2776 u50 50) u53 53) u56 56),Z4054⟩,⟨Z992,Z1957,(R (R Z3076 u28 28) u44 44),Z992⟩⟩,⟨⟨Z88,(R (R Z1311 u10 10) u28 28),Z2221,Z3620⟩,⟨(R u12 Z513 12),Z1539,Z2413,Z3881⟩,⟨(R u12 Z794 12),Z1796,(R u120 Z2888 120),Z4105⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),(R Z3209 u122 122),(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u92 Z1372 92),(R u37 Z2278 37),Z3670⟩,⟨Z555,Z1559,(R Z2482 u128 128),Z3949⟩,⟨Z894,Z1834,(R u57 Z2927 57),(R (R Z4140 u63 63) u127 127)⟩,⟨(R u85 Z1111 85),(R u120 Z2056 120),Z3331,(R u85 Z1111 85)⟩⟩,⟨⟨Z288,(R u92 (R Z1445 u76 76) 92),Z2341,Z3756⟩,⟨Z656,(R u64 Z1626 64),Z2615,Z4022⟩,⟨Z945,(R u37 Z1875 37),(R u57 Z2953 57),Z945⟩,⟨Z1180,Z2117,Z3470,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R Z2193 u44 44),Z3566⟩,⟨(R u65 Z446 65),Z1517,Z2375,Z3858⟩,⟨Z777,(R u114 Z1755 114),(R u120 Z2793 120),Z4062⟩,⟨(R Z1011 u28 28),(R u37 Z1961 37),(R u121 Z3138 121),(R Z1011 u28 28)⟩⟩,⟨⟨(R u1 Z103 1),Z1319,Z2252,Z3645⟩,⟨(R u12 Z518 12),Z1543,(R Z2432 u127 127),Z3900⟩,⟨Z805,Z1800,(R u120 (R Z2908 u116 116) 120),Z4114⟩,⟨(R u21 Z1078 21),Z2042,(R u64 Z3280 64),(R u21 Z1078 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u92 Z1421 92),(R u101 Z2307 101),Z3713⟩,⟨(R Z559 u76 76),Z1582,(R Z2487 u128 128),Z3963⟩,⟨(R u114 Z922 114),(R Z1844 u44 44),(R u121 Z2936 121),Z4165⟩,⟨(R u21 Z1131 21),(R u57 Z2067 57),Z3341,(R u21 Z1131 21)⟩⟩,⟨⟨Z334,(R u85 Z1478 85),Z2353,Z3763⟩,⟨Z709,(R u92 Z1638 92),Z2639,Z4031⟩,⟨(R Z957 u17 17),(R u101 Z1895 101),(R u57 Z3002 57),(R Z957 u17 17)⟩,⟨(R Z1206 u56 56),(R (R Z2141 u10 10) u44 44),Z3505,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1265 121),Z2203,Z3574⟩,⟨Z492,Z1527,Z2382,Z3863⟩,⟨(R u12 Z783 12),Z1765,(R u114 Z2797 114),Z4068⟩,⟨(R u92 Z1020 92),(R u101 Z1986 101),(R u64 Z3162 64),(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1339 u122 122),Z2260,Z3656⟩,⟨(R u12 Z522 12),Z1547,(R u64 Z2445 64),Z3906⟩,⟨Z812,(R Z1813 u97 97),(R u57 Z2916 57),(R (R Z4123 u63 63) u127 127)⟩,⟨(R u21 Z1083 21),(R u120 Z2047 120),Z3318,(R u21 Z1083 21)⟩⟩,⟨⟨Z174,(R u92 Z1427 92),(R u101 Z2320 101),Z3721⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1591,(R u114 Z2577 114),Z3969⟩,⟨(R u114 Z928 114),Z1855,(R u121 Z2941 121),(R u114 Z928 114)⟩,⟨(R u21 Z1142 21),(R u57 Z2080 57),Z3427,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1487 85),Z2361,Z3784⟩,⟨Z721,(R Z1656 u128 128),(R Z2644 u116 116),Z4035⟩,⟨Z971,(R u37 Z1911 37),(R u57 Z3015 57),Z971⟩,⟨(R u120 Z1218 120),Z2156,Z3515,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1277 121),Z2217,Z3602⟩,⟨Z504,Z1533,(R Z2406 u63 63),Z3874⟩,⟨(R u12 Z788 12),Z1774,(R u120 Z2838 120),Z4076⟩,⟨(R Z1038 u116 116),(R u101 Z1996 101),Z3204,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1364 u28 28),(R Z2271 u76 76),Z3663⟩,⟨Z538,Z1552,Z2465,Z3943⟩,⟨Z819,Z1819,(R u57 Z2922 57),(R (R Z4132 u63 63) u127 127)⟩,⟨(R u85 Z1107 85),Z2052,Z3323,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z188 u76 76),(R u92 Z1435 92),Z2330,Z3746⟩,⟨Z645,Z1609,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3979⟩,⟨Z941,(R Z1868 u116 116),(R u57 Z2947 57),Z941⟩,⟨(R u85 Z1167 85),(R u121 Z2102 121),Z3437,(R u85 Z1167 85)⟩⟩,⟨⟨Z396,Z1496,Z2367,Z3816⟩,⟨Z743,Z1730,Z2656,Z4048⟩,⟨Z982,(R u101 Z1936 101),(R u121 Z3039 121),Z982⟩,⟨(R u120 Z1224 120),(R Z2166 u122 122),Z3522,(R u120 Z1224 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
