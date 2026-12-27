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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 57349) (lf 57349)) (node (lf 1859747) (lf 126458199326806) (lf 1859747) (lf 1859747)) (lf 869299194305052832) (lf 6510338127)) (node (node (lf 15944059559941) (lf 3359079) (lf 15944059559941) (lf 15944059559941)) (lf 4094009381) (lf 972891882211819716) (lf 57731273269289)) (node (node (lf 954862087049461892) (lf 123155772080156) (lf 954862087049461892) (lf 954862087049461892)) (lf 12550840499) (lf 14027448465) (lf 1126035161941164210)) (node (node (lf 103914654638221) (lf 12080144436) (lf 103914654638221) (lf 103914654638221)) (lf 35738221977629) (lf 123709622509769) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3277117) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 16913358972) (lf 56628003282983) (lf 56628003282983)) (lf 13758963909) (lf 1004422578034032798)) (node (node (lf 918828892453707908) (lf 3408249) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 1794243) (lf 16980484301)) (node (node (lf 47832446984199) (lf 123155906297886) (lf 47832446984199) (lf 47832446984199)) (lf 12148056213) (lf 5839151123) (lf 7986798647)) (node (node (lf 86441664369572064459407374) (lf 117659958689846) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 139101174472877) (lf 8255135771) (lf 3244301))) (node (node (node (lf 4765048839) (lf 3490121) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 56630687883271) (lf 1013431976714764448)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 15906480269) (lf 1076488969238724782)) (node (node (lf 17044376608787) (lf 13422362659) (lf 17044376608787) (lf 17044376608787)) (lf 12953510069) (lf 121510599237829) (lf 16846119099)) (node (node (lf 4362346527) (lf 138551351017536) (lf 4362346527) (lf 4362346527)) (lf 4362592303) (lf 68725987057749) (lf 3293467))) (node (node (node (lf 2751537157) (lf 3408215) (lf 2751537157) (lf 2751537157)) (lf 483373) (lf 44535120453701) (lf 57731273252903)) (node (node (lf 12013707411) (lf 9664552976) (lf 12013707411) (lf 12013707411)) (lf 106114751766673) (lf 14966972559) (lf 1007699)) (node (node (lf 981886983952629915) (lf 16912769148) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124083) (lf 103367511432038389123694614) (lf 909407)) (node (node (lf 106113677910161) (lf 16913031292) (lf 106113677910161) (lf 106113677910161)) (lf 864796144299327662) (lf 139103322218701) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 138552827412566) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 680003) (lf 6376054863)) (node (node (lf 86321394720901) (lf 3178857) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 972891882211819656) (lf 909419)) (node (node (lf 3691175955) (lf 138548935098396) (lf 3691175955) (lf 3691175955)) (lf 6863008549520194945170) (lf 123709085556881) (lf 8389566549)) (node (node (lf 8117288054694580748428) (lf 117659824472116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 136904298930389) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 14295867589) (lf 6510321697)) (node (node (lf 43432789794823) (lf 3539321) (lf 43432789794823) (lf 43432789794823)) (lf 7449468967) (lf 5436448781) (lf 16980484269)) (node (node (lf 118209782145171) (lf 138549069316126) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 14698602707) (lf 16712130743)) (node (node (lf 105014032031887) (lf 136351656640566) (lf 105014032031887) (lf 105014032031887)) (lf 139100905971869) (lf 14832853147) (lf 3522833))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (lf 57727112224777) (lf 113812943986823) (lf 1859683)) (node (node (lf 82209907429028706310520840) (lf 9663963152) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737416605737) (lf 6376005711) (lf 15906513073)) (node (node (lf 10404369013426366930962) (lf 14362001443) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711688375) (lf 990910679573217428) (lf 8389369917)) (node (node (lf 2214830097) (lf 14228676692) (lf 2214830097) (lf 2214830097)) (lf 34638307647519) (lf 51132995575837) (lf 3490077))) (node (node (node (lf 40134926016521) (lf 3178845) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 57729259970569) (lf 108203214782563847118569510)) (node (node (lf 14161240211) (lf 86871887822876) (lf 14161240211) (lf 14161240211)) (lf 12953460905) (lf 53331750412361) (lf 679987)) (node (node (lf 51129505521691) (lf 11274838056) (lf 51129505521691) (lf 51129505521691)) (lf 12685107355) (lf 122610110881943) (lf 14093861976347205419070)) (node (node (lf 123705863938193) (lf 126457259802696) (lf 123705863938193) (lf 123705863938193)) (lf 4362592305) (lf 121510330736797) (lf 3408169)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 11342749829) (lf 136354475212896) (lf 11342749829) (lf 11342749829)) (lf 1728707) (lf 123710025195735)) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 745551) (lf 1958123)) (node (node (lf 5838725143) (lf 98966650126366) (lf 5838725143) (lf 5838725143)) (lf 1387172460931489842) (lf 14027399313) (lf 991351)) (node (node (lf 8117414157133615890572) (lf 15772057652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 1117012018962530504) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 7822338331541218279556) (lf 123710025212065)) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 14027432133) (lf 7449927759)) (node (node (lf 118209782145159) (lf 12080930868) (lf 118209782145159) (lf 118209782145159)) (lf 11437512780695877238806) (lf 1744981) (lf 2039929)) (node (node (lf 8191210140627843104910) (lf 109964048269376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9298023808194401697948) (lf 14698569883) (lf 3375385))) (node (node (node (lf 13355835527) (lf 3342673) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331913224) (lf 127008023109831) (lf 15906414757)) (node (node (lf 7674638256168252850312) (lf 100065222246416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 14027448519) (lf 130857723101360)) (node (node (lf 120407194837147) (lf 15435874339) (lf 120407194837147) (lf 120407194837147)) (lf 16711590057) (lf 1761367) (lf 139104127525053)) (node (node (lf 53330676293661) (lf 15033983072) (lf 53330676293661) (lf 53330676293661)) (lf 96111964126363120197550110) (lf 139103322218715) (lf 3522847))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 12101532530700077006856) (lf 1108016365720846534)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 44535388905489) (lf 2023635)) (node (node (lf 10478164998020239958042) (lf 117659019165736) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 12550824091) (lf 8191327264458147414166) (lf 991329)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 11806208975238779502624) (lf 9298167940976811278492) (lf 3162411)))) (node (node (node (node (lf 873787397950718084) (lf 3473719) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 138553901154406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734143692805) (lf 123710025097375)) (node (node (lf 112711552966797) (lf 3506547) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 1679555) (lf 1639370194860736556)) (node (node (lf 47830836371475) (lf 13087522846) (lf 47830836371475) (lf 47830836371475)) (lf 12148170917) (lf 5839167571) (lf 974951)) (node (node (lf 52231030448159) (lf 12214362166) (lf 52231030448159) (lf 52231030448159)) (lf 106115557138605) (lf 8255152219) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338427527) (lf 56630687899719) (lf 123709890896033)) (node (node (lf 113810124955783) (lf 3383707) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 15906480325) (lf 16040911055)) (node (node (lf 18790662152) (lf 12886237248) (lf 18790662152) (lf 18790662152)) (lf 12819292327) (lf 1531287650685304900) (lf 2056315)) (node (node (lf 2214846493) (lf 126456722931776) (lf 2214846493) (lf 2214846493)) (lf 35738356244535) (lf 53332555817045) (lf 3490073))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 8486430125394151096454) (lf 129757540286628)) (node (node (lf 5570224147) (lf 109960827043856) (lf 5570224147) (lf 5570224147)) (lf 11879702673) (lf 14966972615) (lf 958547)) (node (node (lf 120407194820755) (lf 1925283) (lf 120407194820755) (lf 120407194820755)) (lf 136351657132200) (lf 12617996332616565440534) (lf 1139548160517701820)) (node (node (lf 87046201075363972919820304) (lf 1597547) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691372703) (lf 139103053766813) (lf 3195173))) (node (node (node (lf 756683911430455428) (lf 3539297) (lf 756683911430455428) (lf 756683911430455428)) (lf 1053944579064430754) (lf 114912455614601) (lf 1108016365720617126)) (node (node (lf 117110136283269) (lf 13087506460) (lf 117110136283269) (lf 117110136283269)) (lf 3959873587) (lf 123709085573321) (lf 2056371)) (node (node (lf 103914386186389) (lf 136350717116456) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026805) (lf 9076798001593970114710) (lf 8389599297)) (node (node (lf 811043) (lf 15772319828) (lf 811043) (lf 811043)) (lf 12953575585) (lf 6510338139) (lf 3309867))))) (node (node (node (node (node (lf 548869) (lf 3277107) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 14362173526) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 6510338079)) (node (node (lf 42333143965709) (lf 3408231) (lf 42333143965709) (lf 42333143965709)) (lf 3020201997) (lf 7969930299079227113608) (lf 66527500509225)) (node (node (lf 954862087519248516) (lf 126454307012636) (lf 954862087519248516) (lf 954862087519248516)) (lf 12148170899) (lf 123709085556937) (lf 8389599349)) (node (node (lf 103914386137229) (lf 13087703092) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311925) (lf 136904298930391) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3309885) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546759) (lf 138555109113976) (lf 30239321546759) (lf 30239321546759)) (lf 14295834821) (lf 1843297)) (node (node (lf 17043571204103) (lf 3449251) (lf 17043571204103) (lf 17043571204103)) (lf 7449485359) (lf 1053962173398220994) (lf 16980484269)) (node (node (lf 84023517546408279781031942) (lf 126454441230366) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 14430150867) (lf 7986667575)) (node (node (lf 88521357615255) (lf 123157516910646) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472861) (lf 14967087323) (lf 3211535))) (node (node (node (lf 79187223900077411688054791) (lf 3539273) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 22542605918217) (lf 98531217785703672605851654) (lf 1013431976714698912)) (node (node (lf 44531361882121) (lf 3309953) (lf 44531361882121) (lf 44531361882121)) (lf 1450033) (lf 8707854109071898083468) (lf 16040960209)) (node (node (lf 32437673631771) (lf 13423108168) (lf 32437673631771) (lf 32437673631771)) (lf 12282405033) (lf 119311307415701) (lf 1135045110511911098)) (node (node (lf 6509830175) (lf 13422362691) (lf 6509830175) (lf 6509830175)) (lf 4362592287) (lf 53332555767837) (lf 3375389))) (node (node (node (lf 4899020805) (lf 3473751) (lf 4899020805) (lf 4899020805)) (lf 483375) (lf 40136939708425) (lf 108203214782563847118798918)) (node (node (lf 10403111059) (lf 15771762704) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 16040714383) (lf 1007667)) (node (node (lf 981886983818403986) (lf 98967321215016) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341787) (lf 122610110882003) (lf 909375)) (node (node (lf 123705863954577) (lf 116561655005256) (lf 123705863954577) (lf 123705863954577)) (lf 864796144299262110) (lf 123709890863261) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 126458870415456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 811075) (lf 52232641437727)) (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 972891882211803272) (lf 876643)) (node (node (lf 5838659603) (lf 10603487262) (lf 5838659603) (lf 5838659603)) (lf 1482805) (lf 14027432081) (lf 8389566517)) (node (node (lf 8117414157133615939732) (lf 123157382692916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714830349899919622172) (lf 136903762026697) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (lf 56628540137479) (lf 117111747289221) (lf 12986944728738600452128)) (node (node (lf 9961593105863934074886) (lf 3187075) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243471) (lf 6241755205) (lf 15906480301)) (node (node (lf 100615985488007) (lf 11274616867) (lf 100615985488007) (lf 100615985488007)) (lf 11437260579116744491030) (lf 14430134419) (lf 16577781975)) (node (node (lf 7010483411371519295630) (lf 138550679928886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905906333) (lf 14967070931) (lf 3358995))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (lf 10920688686960707141640) (lf 127008023060679) (lf 13060772241828601151522)) (node (node (lf 97317584773257) (lf 10939924496) (lf 97317584773257) (lf 97317584773257)) (lf 35737416572945) (lf 7449747535) (lf 15973843152)) (node (node (lf 10404369013426501148690) (lf 14362632278) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711606441) (lf 972894631594852500) (lf 114852565098911132447113276)) (node (node (lf 4362346525) (lf 14362001475) (lf 4362346525) (lf 4362346525)) (lf 4228309039) (lf 68725718556701) (lf 3522845))) (node (node (node (lf 4899282953) (lf 3277149) (lf 4899282953) (lf 4899282953)) (lf 1433773) (lf 12101424440460528091144) (lf 127008828350631)) (node (node (lf 7748434236364146507923) (lf 10469269532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879653521) (lf 44535523123217) (lf 111830139851395718072385586)) (node (node (lf 51131384602653) (lf 13087604776) (lf 51131384602653) (lf 51131384602653)) (lf 16845873339) (lf 118211661586583) (lf 1024121)) (node (node (lf 123708011454621) (lf 13422649416) (lf 123708011454621) (lf 123708011454621)) (lf 4362592289) (lf 139103053717661) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 138553498501216) (lf 12148121765) (lf 12148121765)) (lf 1859779) (lf 123710025195679)) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 876635) (lf 1925347)) (node (node (lf 3691175943) (lf 100066161770526) (lf 3691175943) (lf 3691175943)) (lf 1387172460461703204) (lf 15101206673) (lf 8121147495)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 1117015867454554312) (lf 3416479))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 1630279) (lf 123710025179297)) (node (node (lf 113810124972175) (lf 3441021) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 14832771277) (lf 7449927727)) (node (node (lf 819742003734659206) (lf 12214255651) (lf 819742003734659206) (lf 819742003734659206)) (lf 11437512784544503480342) (lf 12544308438262509879364) (lf 8121131113)) (node (node (lf 8191210140627843072142) (lf 116561118134336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9298010295745849426076) (lf 16846119067) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3375445) (lf 11208417415) (lf 11208417415)) (lf 11342766245) (lf 118211393151111) (lf 15839543492)) (node (node (lf 7674638256168252833928) (lf 105562780467216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 14966989007) (lf 15973613744)) (node (node (lf 120407060603027) (lf 15436374118) (lf 120407060603027) (lf 120407060603027)) (lf 16711688361) (lf 65427317907527) (lf 139105000063196)) (node (node (lf 4362346513) (lf 15435874371) (lf 4362346513) (lf 4362346513)) (lf 106115691405495) (lf 123709890977949) (lf 3211553))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 114912455614661) (lf 1108016365720846502)) (node (node (lf 99516339626117) (lf 100066027552796) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 53331750395921) (lf 2023603)) (node (node (lf 10478164998020239958028) (lf 123156577386536) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 16845856923) (lf 9076798002144061571222) (lf 991297)) (node (node (lf 303139) (lf 123159530176596) (lf 303139) (lf 303139)) (lf 12953575613) (lf 9298154428528259072156) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 16643981419) (lf 1368103) (lf 1368103)) (lf 11953832472922519257092) (lf 122610245099679)) (node (node (lf 774704907479523460) (lf 3539315) (lf 774704907479523460) (lf 774704907479523460)) (lf 8707709976289488437388) (lf 1794253) (lf 2072813)) (node (node (lf 47832446984211) (lf 109961766567966) (lf 47832446984211) (lf 47832446984211)) (lf 103915996995749) (lf 6107603027) (lf 974935)) (node (node (lf 52231030431771) (lf 13087719478) (lf 52231030431771) (lf 52231030431771)) (lf 106115557138589) (lf 6241869851) (lf 3358983))) (node (node (node (lf 1543577607) (lf 3375433) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 47833655336967) (lf 123709622460577)) (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (lf 12819226767) (lf 13758931085) (lf 16040911023)) (node (node (lf 153933775552520) (lf 1597475) (lf 153933775552520) (lf 153933775552520)) (lf 12819292311) (lf 12544308438262509879364) (lf 1024123)) (node (node (lf 18144022470673) (lf 12885778496) (lf 18144022470673) (lf 18144022470673)) (lf 35738356211759) (lf 68725718605909) (lf 3522841))) (node (node (node (lf 2751537159) (lf 3490133) (lf 2751537159) (lf 2751537159)) (lf 11342749833) (lf 8486466154191170060422) (lf 15839297700)) (node (node (lf 10109185075051814371347) (lf 116557896908816) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 106114751766697) (lf 16040714439) (lf 958515)) (node (node (lf 120409073901723) (lf 16643981347) (lf 120409073901723) (lf 120409073901723)) (lf 136352328237224) (lf 12618104422856248672278) (lf 139104060407996)) (node (node (lf 88521357631633) (lf 16643981379) (lf 88521357631633) (lf 88521357631633)) (lf 106115691307167) (lf 123709890928845) (lf 3227941))) (node (node (node (lf 900799099506311300) (lf 3228003) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288703013) (lf 119311039013061) (lf 9076870067985174806694)) (node (node (lf 810733704834072708) (lf 109961632350236) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691405331) (lf 14027448521) (lf 1859795)) (node (node (lf 103914386186381) (lf 138549740404776) (lf 103914386186381) (lf 103914386186381)) (lf 33539064504349) (lf 123709622509781) (lf 8389402689)) (node (node (lf 1351843) (lf 136353669906516) (lf 1351843) (lf 1351843)) (lf 12953559217) (lf 53332690001999) (lf 3326251))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 15772336214) (lf 29140078370853) (lf 29140078370853)) (lf 565315) (lf 6376087639)) (node (node (lf 9887797121270329483268) (lf 3457383) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234829) (lf 936859236700815496) (lf 1621353597059530792)) (node (node (lf 1237015) (lf 10469859356) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 14027432137) (lf 8121131093)) (node (node (lf 121506572181645) (lf 109963242962996) (lf 121506572181645) (lf 121506572181645)) (lf 33538661785629) (lf 136903762043081) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3211583) (lf 9463472261) (lf 9463472261)) (lf 56628540153895) (lf 117111478853765) (lf 53332690051105)) (node (node (lf 25840603766799) (lf 3473785) (lf 25840603766799) (lf 25840603766799)) (lf 4228243495) (lf 1679437) (lf 15906480301)) (node (node (lf 100615985488019) (lf 10604077086) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 14698586323) (lf 16712130791)) (node (node (lf 122606352326807) (lf 126456051843126) (lf 122606352326807) (lf 122606352326807)) (lf 103915996946589) (lf 14832853203) (lf 3293455))) (node (node (node (lf 9597689991) (lf 3162443) (lf 9597689991) (lf 9597689991)) (lf 57727112241189) (lf 118211393167559) (lf 1013431976446263456)) (node (node (lf 44533509529617) (lf 85771570872336) (lf 44533509529617) (lf 44533509529617)) (lf 35737416622121) (lf 1695823) (lf 16040960177)) (node (node (lf 50029859676187) (lf 14227767331) (lf 50029859676187) (lf 50029859676187)) (lf 16711606453) (lf 121510330671253) (lf 2072701)) (node (node (lf 53328528793617) (lf 13423370312) (lf 53328528793617) (lf 53328528793617)) (lf 34638576148511) (lf 68725987057693) (lf 3391773))) (node (node (node (lf 2751602697) (lf 3490135) (lf 2751602697) (lf 2751602697)) (lf 876591) (lf 57729259986953) (lf 108203214782563847118798886)) (node (node (lf 12013723795) (lf 136349106503696) (lf 12013723795) (lf 12013723795)) (lf 11879686289) (lf 8781650092566125265038) (lf 811091)) (node (node (lf 981886983952621714) (lf 100066832859176) (lf 981886983952621714) (lf 981886983952621714)) (lf 8254873627) (lf 119311441748167) (lf 778303)) (node (node (lf 123708011454623) (lf 117661166649416) (lf 123708011454623) (lf 123708011454623)) (lf 1581121) (lf 139103322218653) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 11611218085) (lf 15033262176) (lf 11611218085) (lf 11611218085)) (lf 1614019) (lf 6376054815)) (node (node (lf 112709673787525) (lf 3178861) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 647245) (lf 1007723)) (node (node (lf 2080563207) (lf 10940039198) (lf 2080563207) (lf 2080563207)) (lf 1387141674136125476) (lf 15101206729) (lf 7852433461)) (node (node (lf 8117414157133615939724) (lf 126455917625396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187765) (lf 136904298930377) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (lf 88859811084653856798556166) (lf 13758931077) (lf 123710025212121)) (node (node (lf 9961593105864873598982) (lf 3219847) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449468943) (lf 5167947789) (lf 139104127393965)) (node (node (lf 118208171532423) (lf 11275624488) (lf 118208171532423) (lf 118208171532423)) (lf 11437512784544503578662) (lf 14698569875) (lf 16577781943)) (node (node (lf 8191075032088930599054) (lf 12885450816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7084401006900703232156) (lf 16846151899) (lf 3391763))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (lf 10920940888539839889416) (lf 118210990497927) (lf 1892579)) (node (node (lf 7674566190327676371080) (lf 92368640737296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215841098488869093392) (lf 6375989319) (lf 15973843120)) (node (node (lf 87421711769747) (lf 15033172003) (lf 87421711769747) (lf 87421711769747)) (lf 12953493673) (lf 990909030104334484) (lf 139105067180253)) (node (node (lf 6509830173) (lf 14362894422) (lf 6509830173) (lf 6509830173)) (lf 4228309023) (lf 105181121531399715726917660) (lf 3359007))) (node (node (node (lf 92918464454791) (lf 3293533) (lf 92918464454791) (lf 92918464454791)) (lf 1532077) (lf 12101532526851584983048) (lf 135805726941383)) (node (node (lf 99516339626131) (lf 10940022812) (lf 99516339626131) (lf 99516339626131)) (lf 12953460881) (lf 53331750412305) (lf 2056439)) (node (node (lf 10478020867438799962124) (lf 109962437656616) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 12819325083) (lf 122609976533143) (lf 1024097)) (node (node (lf 123708011454609) (lf 136352864600136) (lf 123708011454609) (lf 123708011454609)) (lf 4362575921) (lf 139103053652125) (lf 3506473)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 15435915366) (lf 11611185285) (lf 11611185285)) (lf 1613893) (lf 123710025162959)) (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (lf 12684992653) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 5838659591) (lf 105563719991326) (lf 5838659591) (lf 5838659591)) (lf 11363716799950764785700) (lf 8265082710607389065360) (lf 8121147479)) (node (node (lf 34636831121431) (lf 138550545711156) (lf 34636831121431) (lf 34636831121431)) (lf 139100906021045) (lf 1794139) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 47834058006599) (lf 123709890961617)) (node (node (lf 113811198713999) (lf 3539325) (lf 113811198713999) (lf 113811198713999)) (lf 12819226791) (lf 15906513101) (lf 7449731119)) (node (node (lf 153933775552520) (lf 12215148598) (lf 153933775552520) (lf 153933775552520)) (lf 93696104730988573316399126) (lf 1531274456545771588) (lf 1693419988264583272)) (node (node (lf 8191210140077751713934) (lf 117660629778496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298023808193998979228) (lf 9224371956933029675162) (lf 3424537))) (node (node (node (lf 13355901063) (lf 3391829) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 127008023044231) (lf 15839543460)) (node (node (lf 1204243) (lf 9664225296) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 16040730831) (lf 15839396016)) (node (node (lf 120409073885339) (lf 1925155) (lf 120409073885339) (lf 120409073885339)) (lf 105565331554472) (lf 52232641372183) (lf 139105000063164)) (node (node (lf 6509830161) (lf 15436636262) (lf 6509830161) (lf 6509830161)) (lf 106115691405471) (lf 139103053766869) (lf 3244321))) (node (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (lf 1532067) (lf 119310502125765) (lf 1071983720075411622)) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 53331750363153) (lf 2056419)) (node (node (lf 121506840682651) (lf 126455112319016) (lf 121506840682651) (lf 121506840682651)) (lf 9224227824150620029082) (lf 9076770979996205891734) (lf 794689)) (node (node (lf 319523) (lf 126458065109076) (lf 319523) (lf 319523)) (lf 106115691421857) (lf 1826911) (lf 3244331)))) (node (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 16644923512) (lf 30239724216359) (lf 30239724216359)) (lf 11953868503918561476612) (lf 122609976598687)) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 1695939) (lf 1941709)) (node (node (lf 47830836371463) (lf 116558836432926) (lf 47830836371463) (lf 47830836371463)) (lf 12685058213) (lf 5704933395) (lf 974903)) (node (node (lf 86441664369572614550798358) (lf 109963377180726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472885) (lf 6376087635) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3408201) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 56629748359175) (lf 1013431976714764496)) (node (node (lf 927837190414786694) (lf 3441023) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 15906611405) (lf 16040714415)) (node (node (lf 18790744072) (lf 1335363) (lf 18790744072) (lf 18790744072)) (lf 12282290327) (lf 1531287651155091524) (lf 16980599003)) (node (node (lf 53328528793629) (lf 15772155968) (lf 53328528793629) (lf 53328528793629)) (lf 35738356211743) (lf 51133398294557) (lf 3244315))) (node (node (node (lf 4899020807) (lf 3539285) (lf 4899020807) (lf 4899020807)) (lf 11879653513) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 13893165199) (lf 974931)) (node (node (lf 837756402579759250) (lf 16644333688) (lf 837756402579759250) (lf 837756402579759250)) (lf 136352328220840) (lf 12618104419007622332438) (lf 1007711)) (node (node (lf 106113677910173) (lf 16644595832) (lf 106113677910173) (lf 106113677910173)) (lf 105015911309471) (lf 139103322218709) (lf 3309861))) (node (node (node (lf 900812293645844612) (lf 3309923) (lf 900812293645844612) (lf 900812293645844612)) (lf 4094042157) (lf 114912455598217) (lf 66527500755017)) (node (node (lf 954848892909928580) (lf 116558702215196) (lf 954848892909928580) (lf 954848892909928580)) (lf 92484965266054652776169490) (lf 15101206735) (lf 1859763)) (node (node (lf 121508719730843) (lf 100067638165556) (lf 121508719730843) (lf 121508719730843)) (lf 68723570860085) (lf 119311441764553) (lf 8120967233)) (node (node (lf 1368227) (lf 138552693194836) (lf 1368227) (lf 1368227)) (lf 12953559201) (lf 6510338135) (lf 3440943))))) (node (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 29139809902597) (lf 136353804124246) (lf 29139809902597) (lf 29139809902597)) (lf 581699) (lf 52232909938719)) (node (node (lf 9887797121271134789636) (lf 3539303) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686309) (lf 972888033719779464) (lf 893035)) (node (node (lf 2080563219) (lf 136349911810076) (lf 2080563219) (lf 2080563219)) (lf 12282388627) (lf 15101206733) (lf 8121131061)) (node (node (lf 6936696433977169445004) (lf 116560312827956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810925) (lf 123709622493385) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (lf 56627600613383) (lf 13490495621) (lf 6510338081)) (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (lf 3154436111) (lf 5436448837) (lf 16980484301)) (node (node (lf 118208171532435) (lf 136350046027806) (lf 118208171532435) (lf 118208171532435)) (lf 1499191) (lf 14295916691) (lf 16712130775)) (node (node (lf 122606218076311) (lf 12214689846) (lf 122606218076311) (lf 122606218076311)) (lf 139100905971885) (lf 16846135515) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (lf 57727112241161) (lf 127007486189767) (lf 1013430876934635680)) (node (node (lf 82209907356971112272592904) (lf 86871082516496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 26941189333009) (lf 5436465223) (lf 16040730801)) (node (node (lf 10404369013426501156891) (lf 14228414548) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12953510057) (lf 990910679573217476) (lf 8389615709)) (node (node (lf 53330676293663) (lf 14227767363) (lf 53330676293663) (lf 53330676293663)) (lf 4228341815) (lf 68725718556749) (lf 3440925))) (node (node (node (lf 4899086345) (lf 3539287) (lf 4899086345) (lf 4899086345)) (lf 876603) (lf 44535120437257) (lf 108203214755541699262988326)) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (lf 106114751733905) (lf 1712209) (lf 811059)) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (lf 12819341499) (lf 122610110881991) (lf 8255168575)) (node (node (lf 106113677893777) (lf 123158724870216) (lf 106113677893777) (lf 106113677893777)) (lf 35738356260897) (lf 139103053717709) (lf 3375401)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 12148088997) (lf 15772418144) (lf 12148088997) (lf 12148088997)) (lf 1630403) (lf 6375989279)) (node (node (lf 95118293082253) (lf 3244399) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 745549) (lf 1941739)) (node (node (lf 3691241495) (lf 92369580261406) (lf 3691241495) (lf 3691241495)) (lf 11363716799950764785700) (lf 123709085524113) (lf 2023543)) (node (node (lf 8117414155484147122316) (lf 12080472116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 1008925627905638600) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 14295801989) (lf 123710025212113)) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (lf 91277957943850287122137102) (lf 7315496973) (lf 1957999)) (node (node (lf 118209782210711) (lf 12080021539) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503578646) (lf 8043744303020015894674) (lf 16577650871)) (node (node (lf 8191210140627843104918) (lf 13087801408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697964) (lf 14967070875) (lf 3277079))) (node (node (node (lf 11208351879) (lf 3178833) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929608) (lf 127007083520135) (lf 15906660549)) (node (node (lf 7674638256168252850316) (lf 98965710602256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215908654132681342992) (lf 7449862223) (lf 130857723101360)) (node (node (lf 102815008792731) (lf 15033720928) (lf 102815008792731) (lf 102815008792731)) (lf 16711688373) (lf 990910679573102740) (lf 139105067049149)) (node (node (lf 53328528777233) (lf 15033172035) (lf 53328528777233) (lf 53328528777233)) (lf 4228243487) (lf 123709890978005) (lf 3490079))) (node (node (node (lf 110510650499207) (lf 3342685) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 12101532530700077023240) (lf 131407143297191)) (node (node (lf 117108525670547) (lf 92369446043676) (lf 117108525670547) (lf 117108525670547)) (lf 7084346957107568115856) (lf 53331750395977) (lf 2023651)) (node (node (lf 10478164982626875817996) (lf 116559507521576) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 16845889723) (lf 9076798002144061571270) (lf 1024065)) (node (node (lf 864779649745649808) (lf 138551887888456) (lf 864779649745649808) (lf 864779649745649808)) (lf 4362477601) (lf 8265136760400524181660) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 136354877866086) (lf 12148056197) (lf 12148056197)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 112710479093893) (lf 3391859) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 1695949) (lf 1941613)) (node (node (lf 5838921751) (lf 10603749406) (lf 5838921751) (lf 5838921751)) (lf 1387172460931489828) (lf 1728595) (lf 8121147447)) (node (node (lf 52229017165847) (lf 105565330604086) (lf 52229017165847) (lf 52229017165847)) (lf 139100906021021) (lf 6376104027) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 56630151028807) (lf 123709890961569)) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 18790744086) (lf 12885426211) (lf 18790744086) (lf 18790744086)) (lf 12282388647) (lf 1531287651155091538) (lf 16712122584)) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 1810525) (lf 3473689))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (lf 11879653541) (lf 7896134315035445444742) (lf 15168209060)) (node (node (lf 1812127763) (lf 13087408144) (lf 1812127763) (lf 1812127763)) (lf 12953460911) (lf 14027448463) (lf 974965)) (node (node (lf 102815008776339) (lf 1335403) (lf 102815008776339) (lf 102815008776339)) (lf 136352328237236) (lf 12618104422856248672326) (lf 139104999932092)) (node (node (lf 6510092321) (lf 1925187) (lf 6510092321) (lf 6510092321)) (lf 106115691372719) (lf 121510733455517) (lf 3178789))) (node (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (lf 1925307) (lf 119311039013063) (lf 1108012517094375590)) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 12396644407632502292496) (lf 2056403)) (node (node (lf 86322065875085) (lf 11275165736) (lf 86322065875085) (lf 86322065875085)) (lf 1548349) (lf 9076798002144061472918) (lf 8389599329)) (node (node (lf 417827) (lf 14227955796) (lf 417827) (lf 417827)) (lf 12953575601) (lf 53332690034775) (lf 3260715)))) (node (node (node (node (lf 2483101701) (lf 3178813) (lf 2483101701) (lf 2483101701)) (node (lf 25841275035655) (lf 16912449643) (lf 25841275035655) (lf 25841275035655)) (lf 117111747322053) (lf 1008928926708973774)) (node (node (lf 918828892453732493) (lf 3375481) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288719399) (lf 1794255) (lf 1941677)) (node (node (lf 47832447049751) (lf 117658348077086) (lf 47832447049751) (lf 47832447049751)) (lf 12685058197) (lf 6107619411) (lf 7986798679)) (node (node (lf 86441664369572614550765582) (lf 116560447045686) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557073053) (lf 6376087579) (lf 3178765))) (node (node (node (lf 4764917767) (lf 3457353) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 56630687948871) (lf 8302034753247350751392)) (node (node (lf 927837191354310790) (lf 3506559) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452239) (lf 14832738445) (lf 131407143362735)) (node (node (lf 1269787) (lf 1597603) (lf 1269787) (lf 1269787)) (lf 9076653868811560468630) (lf 121510599237843) (lf 16980598971)) (node (node (lf 2214846481) (lf 136352327729216) (lf 2214846481) (lf 2214846481)) (lf 4362592311) (lf 53332555767885) (lf 3277083))) (node (node (node (lf 1140924421) (lf 3359063) (lf 1140924421) (lf 1140924421)) (lf 792726454291169416) (lf 1646665) (lf 57731273482279)) (node (node (lf 10403094675) (lf 123154966773776) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 16040845519) (lf 974899)) (node (node (lf 981871590655615122) (lf 16912449571) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228358203) (lf 12618104422856248573974) (lf 1007679)) (node (node (lf 123705863954589) (lf 16912449603) (lf 123705863954589) (lf 123705863954589)) (lf 105015642808479) (lf 123709890928797) (lf 3162407))) (node (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (lf 3288702989) (lf 119310502109321) (lf 66527500754985)) (node (node (lf 954862087519248530) (lf 117658213859356) (lf 954862087519248530) (lf 954862087519248530)) (lf 12282405043) (lf 123709085573265) (lf 1728691)) (node (node (lf 103914654638229) (lf 105565196386356) (lf 103914654638229) (lf 103914654638229)) (lf 35738221977645) (lf 136903762043093) (lf 1729450434685042752)) (node (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (lf 12953460897) (lf 53332690001951) (lf 3178801))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a512c4390aad 0x156a513c43f0bf6 0xa440c34a298a32 0x1b742ac4a2b851e) (w 0x1e7442f85598abe 0x4ec516c7b10abf 0xc42518c5ff145f 0x217a519c2f30e1a)) (q (w 0x1b9c1984a359172 0x1e5c442881b0cce 0x156443188650f2a 0x1c8c21c8681044a) (w 0x28de45c88128f2b 0x4dc1978a398f62 0x22c44574a3b85e6 0xf2c10e832c915f))) (q (q (w 0x1f5c3fa820904d2 0x1e043c387830f12 0x4da51ec71d000a 0x1a6c3a94a3f822e) (w 0x1ec2521c73d1483 0x291e2ad8a45946a 0x128a524c0670276 0x156a525c6190c26)) (q (w 0x1522526c6df0dd2 0xcba527c7530dee 0x294e08f8a5185e6 0x22da52ac5190a6d) (w 0x3b40c348b79172 0x1bc42bb4a57829a 0x185422285718ae2 0x3e4212854a8aef)))) (q (q (q (w 0x296e1c0831094b3 0x265252ec6e90db2 0x1a6c4fe4a5f8d36 0x298e376875294c3) (w 0x284c4e081e51251 0xf541ed827894cb 0x26c42c589b294cf 0x22c43e24a69937e)) (q (w 0x217c45c88528f8b 0x249c0f289be94d7 0x228c3e34a6d9422 0x22c44134a6f9016) (w 0x29ce286863c94e3 0x155c53aca6b0a71 0x1baa53bc5190e0a 0x202a44ac79d112a))) (q (q (w 0x224c431480b9146 0x201a53dc88514f3 0x22c442a4a7d946e 0x2a0634d865294ff) (w 0xc560b98a6f0629 0x21d2541c44b0ced 0x29c4404487590ee 0xd940a54a7187e2)) (q (w 0x112c2ba43658b42 0x215e45188568b43 0x2a160b9853b0f8e 0x151a543c6170ae5) (w 0x1c5453b4a89883e 0x2a2e286848894ef 0x2a362cf859b0c55 0x153a16dc2db04f1))))) (q (q (q (q (w 0xbcc1894a8f883e 0xc5c36d830c9523 0xc5e34d875a861b 0x1f22549c6f90ea9) (w 0x21c442547c98f2e 0x2a5613484950ff2 0x1d5a54bc0f10031 0x1b6429e4a99873a)) (q (w 0xddc3ab45358a6a 0x1fea54dc5b70a7b 0x22823fdc2690f22 0x152254ec8091162) (w 0xea43ab4a9f8a46 0x2a8e39f82789543 0x2022552c5eb0a91 0x277400c4aa79162))) (q (q (w 0x1a843ad49dd92ba 0x203a555c5ed1553 0x2abe42d8aad90ee 0x216a558c5390626) (w 0x1c345584ab390ee 0x2ade53f88a0956b 0x1b2a55cc8b91101 0x178431e4abb8d36)) (q (w 0x2afe34d86cc957b 0x9a2560c6e90a71 0x16a432047f98ff2 0x2b162f28aa09587) (w 0x128a563c4db0d81 0x1364564c5a3096e 0x16d2565c6450c8e 0x1b520a9c52d02a6)))) (q (q (q (w 0x2052566c6a305be 0xbcc404832f0f26 0x2b3e38b87071522 0x246648689190031) (w 0xc22568c5c502e5 0xd4c1a7823d04e2 0x202c4594ad383fa 0x2a5e07c8a9695ab)) (q (w 0x152a547c5e9151d 0x1c9439b4ad78846 0x2b6e217854a95b3 0x2b262a58ac90a91) (w 0x49c00c80f915b5 0x194a56dc523081e 0xcb256ec4b1096a 0x22c43f44adf877e))) (q (q (w 0x16bc30f4ae19012 0x6cc0d584d90c3f 0x15843cc886695c7 0x108c32b4ae5903a) (w 0x2ba63a0870095cf 0x1cda575c6e90621 0x228c40b4aed8b16 0x2bbe44e8786902f)) (q (w 0x194a578c0050fea 0xe9c13c4af3882a 0x2bbc4234af5872a 0x155a577c495000a) (w 0x2be638d8af78bfa 0x2bee42a88b11079 0x2bf60a885d90b69 0x195257fc6a70ca5)))))) (q (q (q (q (q (w 0xbcc1964b018d4e 0x9e2582c71d1607 0xf82583c3970756 0xf860d981ad06da) (w 0x3aa3c7c7910f1d 0x22ac42247918606 0x9e2584c4950f3e 0xc143804b0b851e)) (q (w 0x1c042d98742961b 0x6cc071856b15a6 0x14ca2b5c0570362 0x21dc4324af395e6) (w 0x106a587c81b10cb 0x2114417c783105e 0xcdc1aa4b11892a 0xefc5824b138632))) (q (q (w 0x2c561018656960b 0x2c5e38685c30a6d 0x2c662c784750cad 0x194a58dc77b132d) (w 0xddc2004b1d8d3a 0x134435284a2963f 0x2c8620786d30d9a 0x2c8e369828d0d95)) (q (w 0x1562592c57f0e6d 0x1c8c5294b27961e 0x2ca623b86d294a7 0x2cae15882550479) (w 0x1564596cb0f0661 0x1c6c2fe811705e6 0x115c26886d2965f 0x2452594cb291663)))) (q (q (q (w 0x188c0db81c315c6 0x28c60888a3095c7 0x2ca2420c8771081 0x1e643dd4b29881e) (w 0x22ca599c13d0f77 0x1e1c00248b390ae 0x1ecc09e47878f12 0x2cd6101865a8f13)) (q (w 0x1c6c29b8a6b15ed 0x1ba429b4b378a32 0x202442a8b398626 0xad415884009677) (w 0x2cfe0a781ae967b 0x2ba25a0c0650275 0x223434c4b438a52 0x2d1624a88450f06))) (q (q (w 0x20723f7c7990fdd 0x8cc13c481d8f32 0x1e663cc8810968f 0x9a2408caf104d1) (w 0x1b9c19647f58fea 0x2d26035846c95e3 0x9e2423c8470929 0xe4c13c438d871a)) (q (w 0x26f447a8393874a 0x8f439f8b0c9697 0x2c8c158825504f2 0x16d25a6c1fd0da6) (w 0x1a6c32a4b4f82a2 0x202445887b296a3 0xc74147821896a7 0xdc21884b70eb6))))) (q (q (q (q (w 0x94c5894b558ca6 0x14c40fe8b549627 0x245694b5584a6 0xcdc18c8b130432) (w 0x1a9c251873d0e02 0x103c5aa868f0526 0x1594129805703fa 0x112c33587250e6e)) (q (w 0x2b04189431988a2 0x1c34404885515a7 0x2d560ed80d29627 0x2b7a5abc70d0625) (w 0xf3451d4adf8e3a 0x2d6e38e8b59821e 0x2d763378255157d 0x1edc41fc893107d))) (q (q (w 0x39e073830896bf 0x14e2184cb010945 0x70c5ad4b6195f6 0x1ac03388cc96c7) (w 0xc2639e830896cb 0x14e25b3c6a90ca9 0xcca5b4c657082a 0x1d6a5b5c71d021e)) (q (w 0x2d342598b210512 0xc22356c6ad00ae 0x103c19b87010d2a 0xc26228866b0e4a) (w 0x1c9418485650e6d 0x75c0e688f48613 0xac43378abe9643 0xc2402b81fd047a)))) (q (q (q (w 0x1eca184c31916ba 0x2d7629c831994fe 0x1e040024b6d827a 0xd244e047838f06) (w 0x15aa5b8c77516df 0x2d8c494456b83c2 0x1b4c34e85150ad6 0xadc15a82b10d9a)) (q (w 0xd3c11e899504e2 0x26ac39b856706a6 0x7f4311872516e2 0x112c335866f00ae) (w 0x1dd44e08a2108a2 0x2dc61e68b6a8ad7 0xc263b683090ad5 0x15ae3c988550a6d))) (q (q (w 0x270442ac1d7026d 0x217c3ce87b1069e 0x26ac39181170aba 0x28241a285190866) (w 0x28d44034b738612 0x45c548855d16eb 0x2dde38685190e46 0x1edc3f5c8930fd5)) (q (w 0x2bde2198af696f3 0x1e06002882f0f01 0x16c030810b0b7e 0x14dc29c882f80d6) (w 0x1ecc42d813d026e 0x202440787930f2e 0x277c4af86df16ae 0x1e5e0eb870d0a32))))))) (q (q (q (q (q (q (w 0x2c4c09e882f026d 0x1e743c987b11676 0x1e5c57b885f10c2 0xd244bd89c103ae) (w 0x10cc5bb89ab046a 0x1c3428c89df12be 0x1c9458c87368f2f 0xc24298866b0c46)) (q (w 0x29142ae482f8406 0x1c8c08b8a3f10b7 0x20bc3cb4af78a32 0xc245048b73132a) (w 0x20be596855c8f2f 0x2c4e391811705e6 0x2c6629b8319026d 0x2cee0f981f716ad))) (q (q (w 0x14ca5b9c52d0e01 0x1db43cb4b77882a 0x1ed645187b48f2f 0x2caa451c30506e9) (w 0x19bc55d4b2b83fa 0x1e5c39b858f08ee 0x188c29883090e4a 0xccc36f832a8613)) (q (w 0x26d41a489a08657 0x11de08889128667 0x26cc2bf858b1661 0x115a3cbc057081e) (w 0x103c4f88b318b16 0xac43ba879696f7 0x1c9439b83090cde 0xda414b83ac8f2f)))) (q (q (q (w 0x14fc3ab8753160e 0x2ca439b453f8e02 0xc4a5bfc55116fb 0x134455d4b8196a6) (w 0x245429f81b49707 0x2b8c5a68a310dee 0x115c26e84d109b2 0x26f44b3858b00d6)) (q (w 0xcdc3ba89b314d2 0x8f41a2833d0672 0x7f4219840f0e62 0xc24335866f00ae) (w 0x15443cb87250e6e 0x14fc12a8b7e8a7f 0x14fe392866f00ae 0x2b8e225858b13e1))) (q (q (w 0x2c945a6c7751365 0x19bc02b82551652 0x2dfe39287370612 0x1cfc25186ad04f1) (w 0x11442b287010e7a 0x188c20789f90b1e 0x8f419b866b0cde 0x2dea19bc05703fa)) (q (w 0x2dfc19b857f1706 0x15c3cb853f15c6 0x1c9439b83090cde 0x14fe1798330866f) (w 0x159639b857f16f9 0x2cac2b28a610d99 0x15c39283370692 0xcde3a283090cde))))) (q (q (q (q (w 0x4ca2b2c42f0cad 0x169c380830315b6 0x152c2b984b70946 0x15fc2918ac90a92) (w 0x2a5c335872508a2 0x8dc20781fd00ae 0x19bc594466b84e6 0xac4392873700ae)) (q (w 0xd1411e466b8cd6 0x15c0fe83510cd6 0x1ab63b689fc8cd7 0x19ae19b83090cd6) (w 0x1e5e3ce88130661 0xc2619b83090d59 0x204e5048b2f1355 0xc4254bc08f019d))) (q (q (w 0x1b5c556c7b9155a 0x5c43e287b29593 0x2b8e5af813a95b7 0x1532594c2e5019d) (w 0x10bc2a74b2f885e 0x202452e8af896bf 0x1ecc3ce879310be 0x108c24547938f62)) (q (w 0x202621185468f3b 0x217e077814d01d5 0x4f2409c21b1025 0x6cc0ed89090f26) (w 0x2c8c51882ef1252 0x270403581d70da6 0xd2419c833d12f6 0x27bc409834b046e)))) (q (q (q (w 0x111c3b689951412 0x136426884dd08a2 0x19ac19b866f0866 0x1cdc5928b30866f) (w 0x1c941848337081e 0x22e441d430980ae 0x19ae391882e866f 0x1c023c9c5230ae5)) (q (w 0xeba409c37306e2 0xadc05e43af86d2 0x28c6587855c905f 0xe3219ac723066a) (w 0x9b41da438d8732 0x29f418843998762 0xed62c687368763 0x12e432a4b318e4a))) (q (q (w 0x2bda5bec65716f7 0x47c19a4b7f8396 0x12d43664335879a 0x2de409e4b838da6) (w 0x2e1e035824e970b 0x2e2621c860d0ab1 0x2e2e2ae86e50cc5 0x14da5c6c5cb14a9)) (q (w 0x51454a4b8f8b96 0x9b41f14b918286 0x193433b426d84d6 0x18542b743e38e4a) (w 0x14a4308856e9727 0x2e5e09489dc972b 0x2e665148a6b0a6d 0x2e6e035806511b1)))))) (q (q (q (q (q (w 0x9e25c6c7091719 0x2a521cfc38f073e 0x122a5cec6b10d66 0x19343394b9f8a1a) (w 0x2954535855c9743 0x29ae28c871f0872 0x2e8e2f085030c8d 0x2442459c8b30e95)) (q (w 0x26464c189911496 0x1912525c8931109 0x185c3224ba589fa 0x13f430a8644974f) (w 0x18442e986409753 0x2eb60528b909757 0x50405180a51021 0x6ec0ce819f0286))) (q (q (w 0x28243068928814b 0x50e557853a8283 0x2ebe10d84330ced 0x1b4a5d8ca35113d) (w 0x53c1ba4bb38a1a 0x1e4e2bd8792976b 0x14da5dbc14f0315 0x19fc4f44ab7956e)) (q (w 0x1c144fe4bb98d06 0x1a6c3aa4bbb8e06 0x2efe3b589fc977b 0x6ca5e0c76b1355) (w 0xac32b4bc3816e 0x1e3e3c78004978b 0x2f1e326872b0ced 0x3425e4c0b10365)))) (q (q (q (w 0x1dbc4df4bcb815e 0x2f3e28686d4979b 0x19625e8c76b1381 0x2d842364bd38d36) (w 0x2f5e1b5870097ab 0x28a2415c82d1055 0x11b2442c88514f2 0x14e219bc881066e)) (q (w 0x17742a4488188c6 0x1a74210865294f3 0xe841c8827897b3 0x2f763b5899497b7) (w 0x2e3a5efc64d0cb1 0x9c41d94be18e1a 0x193433843b384d6 0x2e6628c8b9897c7))) (q (q (w 0x1f425f2c2d717b5 0x1a6c52747d1905a 0x1bd432c4a4f8bba 0x20ba5f4c75317cf) (w 0x1a543a1482f809e 0x1b0634886c08e87 0x116222ec40f08b9 0x103c22b4459881e)) (q (w 0x14be208852e88af 0x15da218c40d0861 0x7f411e45778b02 0x8fe0fe823e847b) (w 0x86222dc40f08b5 0x1a44563421983f6 0x2c963938b24958f 0x1a62073c37101cd))))) (q (q (q (q (w 0x7d411743718d0e 0x8b60fa822c845f 0x107217ec1f705f9 0x101420d441d880a) (w 0x110e20384428837 0x192a34cc6890d6d 0x7cc104464b8d16 0x82e0f9820a8413)) (q (w 0x2a4235bc7071521 0x24e45a54a918e1a 0x289638f8a249697 0x2e22513c71f144d) (w 0x1c245c74b898222 0x2b2e2068aca971f 0x28f25cec6891739 0x1e340024a3d83e6))) (q (q (w 0x1e163c280048f1b 0x10a002c78b0009 0x1eac06d40438f36 0x36e3d680da8f17) (w 0x9a23cdc7f104d1 0x1fdc13447ab8fe6 0xabe3fe82ae84d3 0xbf23d6c80305f9)) (q (w 0x211424a42fd900a 0x1fce42484948fe3 0x12523fbc84b0929 0x21ec3254495909a) (w 0x200e43f864a8ffb 0x1baa325c87d0c95 0x226c3754805912e 0x1bae44c86ea908b)))) (q (q (q (w 0x10a3e6c8b90f99 0x22e43c540439172 0x36e45880da8f17 0x1e9a402c8b11009) (w 0x21dc3dc47a79126 0x1f3e43b87ce8f73 0x1ea23e5c82d0f95 0x22ac3ef47a9905a)) (q (w 0x1e6e455879a8fbf 0x1f623f8c8ab0fe1 0x22b43c247d9915a 0x1eae45687aa8f0b) (w 0x1f8a3edc89d0fb5 0x227441847e3913a 0x20c644e8834905b 0x20ca3fec89d0ff9))) (q (q (w 0x224400248339122 0x9a64488268800b 0x1e923f9c8910fe5 0x21c43e047a590e2) (w 0x20d643888368f83 0x1e3241bc87110d9 0x21c43fb478d90e2 0x127624e80188fef)) (q (w 0x62208c4110031 0x24ec00c440d881a 0x212e4ec80189093 0x62201c4030031) (w 0x104c00c440f881e 0x126624c80188827 0x62250c4a10031 0x271400c484d92d6)))))))) (q (q (q (q (q (q (q (w 0x21c64e4801890db 0x6243bc9af0031 0x273400c487b93c2 0x21fe4cd801890fb) (w 0x62448c9d50031 0x260c00c489393a2 0x226646b8018912f 0x128a00cc8f90031)) (q (w 0x24fc2514017802e 0x3600684a29137 0x226a009c0130945 0x7fc07344a392b2) (w 0x21260f8884881cf 0x100a425c9571095 0x8042094403927a 0x200e0fc88028827))) (q (q (w 0x1ff2325c1f90c95 0x24b442647fd83f2 0x21b64a1886c909b 0x21da438c94710e1) (w 0x258443d48779272 0x21f64a5887c90f7 0x224243fc93510fd 0x253c449489192a6)) (q (w 0x225e49888969127 0x6244cc8cb1131 0xbd4408401991da 0xc44103889b85ee) (w 0x14343ce489d861a 0x4c00b89dc8f3b 0x19da455ca1d001a 0x22c611a88ad8e5a)))) (q (q (q (w 0xeb245cc81d065d 0x1d4c36a873f05be 0x1b2a465c69b0eb6 0x294a46bc69d0a0e) (w 0x2a7418848ed879a 0x261421c898c91f3 0x148421d87869277 0x1fda49fc55b0ab2)) (q (w 0x28a24acc60b0c0e 0x13f431e496b8e2a 0x6745d6819e9307 0x2bba053c19f014e) (w 0x14d24cdc51d0a36 0x271609e89af8632 0x2b0418849c98b86 0x2a8a4e6caa714fe))) (q (q (w 0xa363ad8757051a 0x204611082271021 0xb8617082d504f1 0x15d24e8c1090f0d) (w 0x14a457e49d58dee 0x3aa4ecc73d0c36 0x534181852b024e 0xb8447240eb81da)) (q (w 0x1eba4f0c95d143a 0xcba091c123000a 0x2a7608487af85f6 0xcba551c3411351) (w 0x28dc29b86e90dba 0x4dc3d987b114fe 0x1ba41974ac1821e 0x2bf639f875695df))))) (q (q (q (q (w 0x2eb646981db11e9 0x100a5f5c2250ccd 0x2a225f6c0f101f2 0x186c4554bef8bce) (w 0x5c43b4bf18c3a 0xcc25f9c00d0026 0x1d40694bf58446 0x1bc5e540758112)) (q (w 0x2f2e2db853680df 0x4ea4e8c11313a1 0x7744634bf780d6 0x43c1974bf983ce) (w 0x1f463e8819c97f7 0x2ff6093812d13b9 0x14ca5cbc131172d 0x4a299c409080a))) (q (q (w 0x1e6c3ff4bff88a6 0x1fc442742cf859e 0x1cac225856e8fff 0x1a4415c8af4909f) (w 0x7cc1264c0183fa 0xfc3334c0383ea 0x301e030813c980b 0x30261ce839b1211)) (q (w 0x1cd2602c03d1809 0x1eec4544c0b8dba 0x303e39a813b181b 0x212608c06b0499) (w 0x1d5a609c1730952 0xe7460ac3250df2 0x30662258670982f 0x103260dc06b08dd)))) (q (q (q (w 0x1ac09e4c1d806e 0x308627a8470983f 0x14da611c237067d 0x15f42d040d981b2) (w 0x90c19845a18a46 0x309e3f5824e984b 0x30a609e8b7904a1 0x3072615c841114d)) (q (w 0x4bc19f4c1d83f6 0x2fce4de8bf2985b 0xcc2617c2ed11a1 0x14040674c31821e) (w 0x5c2074c338166 0x23c351829a986b 0x1aec11b8672986f 0x34009887c9873))) (q (q (w 0x15ca502ca05002e 0x199a61dc72f172e 0x17644554c3d844e 0x1e8c0554c3f8bda) (w 0x1e8e112824c8157 0x310617681e10801 0x310e2be8523109d 0x311609d8a3916e1)) (q (w 0x19dc33882b904f1 0x1d5c35186f50e7e 0x1ae44554c478eb6 0x31160878c449893) (w 0x312e27d85051155 0x1d52626caab1155 0x1a8c3aa4c4f8e7e 0x93a628c27915ea)))))) (q (q (q (q (q (w 0x4c60e421f843e 0x31562f38aa898a7 0xcaa62bc81d110d 0x211a62cc13b1472) (w 0x27122fcc6010bf2 0x15fc2a446018b6e 0xea45554c5b8a46 0x186c30e8bf298bb)) (q (w 0x206c3dc813498bf 0x93c5bc813a98c3 0xb8c16b827896f3 0x15e437d867698c7) (w 0x319e2e089aa98cb 0x30d6222844d1869 0x33a634c72117d5 0x3c42074c6b85b2))) (q (q (w 0x31be0a8818698db 0x19dc33882b90479 0x1224015848098e3 0x31d651b832a98e7) (w 0x15c263bc0f10a95 0x104263cc44d0262 0x1eec4434c7b8a56 0x31fe3e5817098fb)) (q (w 0x320616c80b1019d 0x247a2a2c5450649 0x19c6104c83821e 0x321629989c69843) (w 0x1c841dd82290659 0x27441158330990f 0x32263fc87f50f1a 0x132e26584c70cc5)))) (q (q (q (w 0x322e0688025019d 0x282644c7211911 0x9606780d1004a 0x1864646c4f90c89) (w 0x6b415d80bc991f 0x61405042bb835e 0x344145802d097e 0x136422e428b819a)) (q (w 0x324e2fa85569923 0x25ea64ac5dd0a9d 0x1a7432d4c978ed6 0x326e34e86d49933) (w 0x8fa64ec6a90eb5 0x327e02b82b90cde 0x1162584cb090109 0x14da650c57309b2))) (q (q (w 0x19f44ba4ca38dba 0x1bbc32b4ca592da 0x1a7c1098654994f 0x1946328854c9953) (w 0xc2633883090ce5 0x156a655c64d0ca9 0x19343294cad946a 0x15d2658c697195f)) (q (w 0x1c7c5144cb38a46 0x32de211854e996b 0x156265cc23b07c5 0x19341844cbb8872) (w 0x4543c74cbd8e4a 0x211c24a893f0216 0x33063ed8846997f 0x151a53dca7b0ccd))))) (q (q (q (q (w 0x1c6c5cc4cc38a46 0x20262c38808998b 0x2a7a65bc587196d 0x2ae45c54a9f8af6) (w 0xac411f4b8b946a 0x33262ee875a998f 0x6960d281a70311 0x18540d3c4f90c79)) (q (w 0x333628686449997 0x167429b4ccf8b02 0x7dc196459d8b2e 0x45c2ae4cd183ea) (w 0x335603388d499a7 0x101c273851308d6 0x335409d4cd7880a 0x336651b889e99ab))) (q (q (w 0x116466dc64d0e01 0x1f3c301819c99bb 0x71c1de832f1036 0x337e4cc8721020a) (w 0x28cc4e384250a8d 0x338e1df832e99c3 0xe046708807146e 0x337c48b815111ee)) (q (w 0x100c08285a9027e 0x274c390857301c6 0x16c4393856f0896 0x266417985af0b0a) (w 0x338632089ce99bf 0x33742d785a919be 0x16cc24f81330346 0x15cc2b7830b01ce)))) (q (q (q (w 0x337639385b10b5e 0xddc1c1875713bd 0x14e442e87991466 0x10242bf89c70e1a) (w 0x38c66e4cdf880a 0x16cc4cc8cdf0ae6 0x1c9c2d485af0b62 0x271c03589c899bb)) (q (w 0x160c2bf89c3139e 0x245c2b981b90b0a 0x54c0ac80e311ee 0x16bc2d885b3080a) (w 0x274a0a9c7270b52 0x20fc23686810c9a 0x1ac386853910b2 0x15fc4e189c70e02))) (q (q (w 0x101420484070b0a 0x7346704cdf8e4e 0x14e442e87bb026e 0x338638684050812) (w 0x33962a380350a91 0x54447b8ce1138e 0x15cc08281330346 0x25a40a9840319be)) (q (w 0x39c66e89ad06a6 0x16bc2d885b30616 0x1cda0a9c7270b52 0xc642994cdd8e4e) (w 0x43c38485c10276 0x544550891713be 0x1ac0eb89c911ee 0x15fc4e189cf138e))))))) (q (q (q (q (q (q (w 0x25a466e85850b06 0x26041a78351135a 0x16cc4cc840502a6 0x7344e441538b52) (w 0x26be4d781369393 0x26b266fc1cd0b86 0x1eec09b4ce18eea 0x1704384853299cf)) (q (w 0xddc519898099d3 0x33b61a8896899d7 0x33be47b8151122d 0x219c3dd811710a9) (w 0x1c8c203840919a6 0x33ce0e6813699e3 0x26b43ab83a311ee 0x45c2d485b319e2))) (q (q (w 0x102466988670f76 0x2012678c723080e 0x102c179870b0e76 0x101c2048cd310c2) (w 0x7346774cf58e46 0x1ac4b44cef8386 0x33bc67bc3510276 0x33c44ef8cf51302)) (q (w 0x334c43387bb022e 0x1c8c20384091386 0x139c2354cef9396 0x25a40db806b0c86) (w 0x1014203835119ee 0x1eec08b85a90b5e 0x334c431883f10ce 0x273c39184070812)))) (q (q (q (w 0x33c6386853888d7 0x6dc3208589138e 0x273c2358981026e 0x21843dd8a7f19de) (w 0x101c4e18cd310ce 0x16a42d784050812 0x11ae4e581170e46 0x16bc2d4858d14e5)) (q (w 0x33d62c58ce499df 0x100a67cc5c30a69 0x162c67a854901be 0x33aa67ac5a90b62) (w 0x277c47b87571542 0x33d44e38ce919f2 0x219c430879914fe 0x11ac67789cf19a6))) (q (q (w 0x16cc2028409080e 0x54c4e587230b52 0x101c66941539332 0x28fa235c7230812) (w 0x11ac43387bb0396 0x33ae1a7898099d3 0x33be38485cb0a65 0x277a67acaaf0621)) (q (w 0x6e45604cfb8ed6 0x1dac54c89de99fb 0x25a267fc5a90b66 0x1dac4ed4d01869a) (w 0x160431e4d0382a6 0x14f45194d058a1a 0x14e442e853d8f32 0x341e38384050812))))) (q (q (q (q (w 0x151c06f803501f5 0x34262d485b10a92 0x15ec685ccd31395 0xc444038a351a12) (w 0x271c3ab83770746 0x101c68189df1a0e 0x1c5c2d485b30812 0x33fc4c0870705e6)) (q (w 0x33fe0a989db1332 0x340e07a84250a9d 0x33fc683c771139d 0x290267fc15313b6) (w 0x277c684c5a90b66 0x343e28986429a1b 0x3432688c50d1385 0x276c67f89ad0ef2))) (q (q (w 0x111c338415382a6 0x343605d81b299ff 0x30623e8c7d110cd 0x1f442b04d138e56) (w 0x26b23e8c409080e 0x342014d158ee6 0x346627e8d17802e 0x271a68dc9d70966)) (q (w 0x1c0c38289df0bba 0x191426b81b29a3b 0x34865de89de9a3f 0x1014203868308d9) (w 0x349639585749a47 0x1cac225864d18e1 0x1a0c33f89c313a6 0x177467d4d2792d2)))) (q (q (q (w 0x34ae14982189a53 0x1a6c696c3a30eb5 0x34c60a688f69a5f 0x2fae205840717d5) (w 0x3462699c3a30ead 0x19446644d198a0e 0x3a43b889cf1a3a 0x271c5f682170806)) (q (w 0x1c0c4ef839d0e0a 0x100c2f58b2e9a6b 0x1bfc180830302c6 0xe745f68d35064a) (w 0x1c0c38289df138e 0x58c5628d06965f 0xc9437c83010606 0x343269ac39d02a6))) (q (q (w 0x9e40f28a670c32 0x178439f8161002e 0x24f43ad87550bca 0x1a6c68380e313ae) (w 0x34d410b82130806 0x343667d8153073a 0x1cd44e5834d1a4d 0x29fc51a88a119a6)) (q (w 0x2fb44e3853910a6 0x10242038b2f1a1a 0x266438b8153080a 0x2fb61d08754965f) (w 0x271c44a88530a65 0x1d5466485b70e72 0x1a6c2058409062e 0xafc46b80168a67)))))) (q (q (q (q (q (w 0x185c0f281b30176 0x58c0b080e314ce 0xda41d183a117b6 0x24f43b589df0a66) (w 0x2664179871713ae 0x273c59789810e0e 0xcba299c1530ee2 0x218440e88050ebe)) (q (w 0x272c669811710ce 0x102c20484070a66 0x1c1c4cc82f30e2e 0x100a299cb2f1302) (w 0x26b23afc0df01ea 0x335c68848d78ef2 0x22e645c8866965f 0x245a299c5331a29))) (q (q (w 0x10bc64a4cd79a62 0x1d5c1b481630ebe 0x16242ee8ce50dee 0x17fc3e84c958806) (w 0x1dd44e74d0d823e 0x225264acc951a23 0x102c20487390e3a 0x28cc1bb87571a4f)) (q (w 0x14e442e88530f32 0x1c3417984050812 0x186425a800c9a63 0x2acc29c4d358c8e) (w 0x10142048a33101e 0x58c1d489810e1a 0x190269bc37706d2 0x1b6c29c4d359a6a)))) (q (q (q (w 0x218440e8a7f065e 0x272c08b846b10ce 0x5940ef8d350b06 0x1d5c39f871d077e) (w 0x10244eb85e50eb6 0x26ba69acd37080a 0x160c4e581170396 0x346c32249af880a)) (q (w 0x26be2db89af0c32 0x15dc4e180671389 0x68c46a8af71396 0x344d781b703c6) (w 0xdcc3ab85b70bc2 0x34d447b816302be 0x271c67089cf1a6e 0x10144eb8407192a))) (q (q (w 0x14cc4ed81531332 0x14e20d1c9ad0806 0x10243868d2710a6 0x15324d7c2f3080a) (w 0x1d7e3af81910062 0x1d7c64ac9af138d 0x1bdc39f816503ba 0x100e1d184030eae)) (q (w 0x17ac4e389af1779 0xe8c1a789810806 0x276c0d181531332 0x13fc32241a38a66) (w 0x1d7e52281368807 0x58c1b483731779 0x15d20d1c1530346 0x15ca1b9c57309b2))))) (q (q (q (q (w 0x335a68dc7270afe 0x5c20e3c1c703a2 0x34320e8c31114de 0x2dfc4e34cd78e46) (w 0x1f42686c4070b12 0x245c08f860d0382 0x4fc67488f7029a 0x2aa2674c3bf0e3a)) (q (w 0x185400b8aa98bc2 0x33a44e585830ae6 0x344407180e913ae 0x7343af856099d3) (w 0x1d7e2048407022e 0x325269ac71d0bfa 0x29e464a4d378b12 0x260469a89cf1a6e))) (q (q (w 0x160c5434d37869e 0x34e62f38c5a950f 0x187400b89af138e 0x26be37689d70ae6) (w 0x272c4d7857f1929 0x3a447b81611a6e 0x26b41a7898101c6 0x37c376873f19d2)) (q (w 0x32561798bfa935f 0x1c344e385eb18b5 0x102464a8815100a 0x294a69bc2f30816) (w 0x15844338d3b903a 0x34dc4e5811f0c1a 0x26bc0a68917079a 0x33a44d6834f1302)))) (q (q (q (w 0x2ef437687390e3a 0x26be06f8409080e 0x102438681430621 0x2a1c6884143880a) (w 0x203a674c72702c2 0x704519819d0f9e 0x245c4c083bd021e 0x271c674814d0752)) (q (w 0x17d426c80171a72 0x4fc4eb85730aea 0xddc07180e901be 0x2602674c72706d2) (w 0x34c61d4817d1a62 0x33e42e18c7f10b9 0x271c0e38d3111ee 0x33a42c1857f139e))) (q (q (w 0x71e1bb813f080a 0xea45bfcb7f11ed 0x219c3cc8a331302 0x31fe1bb840708d6) (w 0x23dc6888d0d14f1 0x273a674cc7f138e 0xef40e0858919ae 0x5340be89170a92)) (q (w 0x272c63f89c719d2 0x3a406f813f038e 0x71e2c48a7882fb 0x11ac38689cd10c1) (w 0x34d44e781c7138e 0x170c0a141c7880a 0x34e430e801698ff 0x273c63f89c71a36))))))))) (q (q (q (q (q (q (q (q (w 0x71c4e58727150e 0x23dc0b0898105e6 0x5f44d683a3073a 0x38c4d7837706d2) (w 0x275c0d180df01d2 0x14cc4ed81531332 0x1c2c1c481d081c7 0x1dbc4d6416185e6)) (q (w 0x277a0d1c34f02fb 0x71e4e780e30eda 0x746390868117d5 0x273a4d7c1d71359) (w 0x275c68c4a878eda 0x31fe3b789de97d7 0x58466bc1a31301 0x6dc0ba85b711ee))) (q (q (w 0x58609f86450c7a 0x342a674c1170ac1 0x342e20484070b06 0x33a6204840719d1) (w 0x245c686c3cd1929 0x207467489cb0c2e 0x1c2c375884510ca 0x1c74205840905e6)) (q (w 0x335c68cc5f50e76 0x34d60f586429a63 0x1024179870b0dd5 0x34de39d871d0816) (w 0x58266bc86519ae 0x176c2a7416197d6 0x335c68581609a73 0x54c4cc871d1a62)))) (q (q (q (w 0x38c4ef853313b6 0x160c39b40e3838e 0x15bc02a857282a7 0x4b4229857082c3) (w 0x17942f0815f0026 0x33844e741c7801e 0x1c9c39b858306a6 0x148c2bf81608a67)) (q (w 0xcdc0e84d0b8e4e 0x164175825e866f 0x80c4b4821b11aa 0x7443338c2108da) (w 0x1e6455c883f1522 0x14e442e885310b2 0x16144e789c71386 0x102420385830afe))) (q (q (w 0x1c9c39b840b080a 0x1a0429989689a63 0x34c466e85851386 0x271a698c9991302) (w 0x2604698870d164a 0x34f63408cec9a63 0x34f44e185850e6d 0x1ac19b4d3d8e4e)) (q (w 0xd442c289691386 0x101c6988d3d0e6e 0xcde3938999080a 0x194c5838aab0861) (w 0x193434d88f70472 0x25a403589c9178e 0x10144eb893d0a66 0x2c944e38455000e))))) (q (q (q (q (w 0x16144e18583139e 0x2a1a299c7270e6e 0x277c39387370b06 0x1c9c0a945338a66) (w 0x2f1e2188656950f 0x38c19b853313a5 0x26b219bc9990e3a 0x6dc0f587d1077a)) (q (w 0x1902299c11f0e46 0x102429c47d183be 0x218453f8d31880a 0xefc4d64d3d88d6) (w 0x1c344c0834f065e 0x219c40e8d3d0db6 0x1c8c4e3811708d6 0xd3c4d74d3f9396))) (q (q (w 0x17ac69749af99ee 0x26b43af88f719ef 0x34dc19789df077e 0x1eec4d7898105e6) (w 0x45c4338865103a 0x16244e785fd15f2 0x102420389c31a7e 0x33c23afc9cb0e46)) (q (w 0x33824d7c4050812 0x26bc678c981069e 0x273c235886114fe 0x1d7c2c5858d138e) (w 0x266419b8ad91396 0x292c0e88cec9a7f 0x29fc4d7898110c6 0x16244e3846b10c2)))) (q (q (q (w 0x33b64e7858d1386 0x1bc43ab831f14f1 0xc7e2ee87370dda 0x1d546a0c31d0ca9) (w 0x1cdc37686ef1a87 0x2dfc4d64d458d36 0x1cdc376834f158a 0x33b46a24b7f880e)) (q (w 0x351e39c88049a8b 0xc5c1b4817902c5 0x3c2ee8a43149e 0x5e64e989cf19da) (w 0x16bc26985070025 0x26ba527c6410c8e 0x271c235886114fe 0x11aa6a2cd451302))) (q (q (w 0x35266428853146a 0x5e64e981791a89 0x351629887091a91 0x33526a4c0670275) (w 0x2e9466ac1b703c6 0x101c66988670f76 0x45c30c87230812 0x176c2ef801302be)) (q (w 0x16dc2d48d45138e 0x273c676800f13ae 0x1eec66a8a4e9a8b 0x101c08b8cd310ce) (w 0x3356391840913ae 0x17d42d7853302bd 0x18f2299c917027e 0x218c41f8533165e)))))) (q (q (q (q (q (w 0x351466a8a4f19a6 0x275c203817913be 0x273c391800f0812 0x5e64e589d319da) (w 0x275c527853314e5 0x274c67689cf001e 0x14ce4e581791386 0x19142fa8cd70ac1)) (q (w 0x5d44ef801309f2 0x16a40af85e50bc6 0x10244eb84070a66 0x33b44e78723001e) (w 0x47c0bc89c313a6 0x19120bac9cb122e 0x794675850d1a32 0x271a299c76f135a))) (q (q (w 0x11aa527cb7f063e 0x45c197881b10ca 0x26644c082f30e46 0x14cc4ef8a4f077e) (w 0x33b40bc89c302ea 0x272c69f89d3139e 0x29ce4cc80e3066e 0x2e8c00985af1585)) (q (w 0x26b2561c1e5191e 0x14cc4ef8ac314e6 0x5e44e1817513ae 0x34fc4e989cf19da) (w 0x266407183371396 0x25a41128b1282eb 0x101c1a783531302 0x272c0bccce10812)))) (q (q (q (w 0x34fc4e98999066e 0x1c2c188417582ea 0x15f45f7433785e6 0x2f0c13c45338a46) (w 0x29ce4eb893d14ce 0x58a229c4530af1 0x122a561c73f0b66 0x1dc44ed4b1389f6)) (q (w 0x1a0c39a4b7f82ea 0xda468481629787 0x3c2ee8ac30eae 0x2fbe5bf89cf01c6) (w 0x2fbc4e387051a79 0x2fbe4cc817513b6 0x33560ba877313b5 0x179466a8d2f1359))) (q (q (w 0x2fbe5bf89cf17de 0x2ffa66ac5e51a5d 0x4b43218579096a 0x1cfc2d981650c2e) (w 0x1d5c00786ed0dee 0x17940f583a30eb6 0x185c0af4bff93ae 0xda43ab4cd78b5e)) (q (w 0x33ae561816319c3 0x56c53983a10ead 0x572539c12d03ca 0x2b0c6758a7319c2) (w 0x6ca0aec00f19ae 0x4c096836d0172 0x18dc2f0815f02c6 0x335c0ae85a9038e))))) (q (q (q (q (w 0x345400789d717fe 0x5d44ed8bef1396 0x2e65bf89cf01c6 0x38e37686f702c1) (w 0xc420aec2f31009 0x30ac69141c785e6 0x33ea539c6830e6a 0x2e60ba89db0172)) (q (w 0x62a0bac4210905 0x14e2561c1eb0736 0x1c1453a4b7f94fe 0x161c4e589c719a6) (w 0x101420484070b02 0x271a5f7c9990e2e 0xba436a4bff9a62 0x1a0c4b4869b19af))) (q (q (w 0x2284670cb2f0e6a 0x270c42c8a7f107e 0x20fc44f8ce099d7 0x272c6698863146a) (w 0x101c6758bff0af6 0x270c4cc87170812 0x33ec3b989ad17de 0x2ffe1ce831697df)) (q (w 0x1c1c68e89df1302 0x1dcc4d68bef0e06 0x29ce0348a7297df 0x1ac2368b331085) (w 0x210e20284070d06 0x1204293804b0821 0x108c4048ae70052 0x210c4e1850d0f3a)))) (q (q (q (w 0x2d7409b4843927a 0x2db25aec4050812 0x10240f188d500ca 0x2d725b6c1b7080a) (w 0x1c145b68917021e 0x210e0db8843138e 0x26b246bc1e511ad 0x1a6c4ef8779069a)) (q (w 0x210c4b4820f0caa 0x2faa421c99917de 0x1d4c39e8b6d8026 0x13f43b589df0d36) (w 0x2fae4eb86470a0e 0x2282421cbef1086 0x102433e873516fe 0x2dfe3828717080a))) (q (q (w 0x272c0878617122d 0x143431e8af716ba 0x101c3828b7f1386 0x6dc421864d13a6) (w 0x2d764cc8bef17d6 0x245c454810f19cd 0x277c38188d70e6a 0x270c327867d0ea6)) (q (w 0x2d744e388090a8e 0x19344e98beb036e 0x1c5c42186f50df6 0x1522327cbef1332) (w 0x1cfc63148438a4e 0x1a6c1ce86d50eaa 0x1dcc4d6876b13be 0x193c4eb893d0c72))))))) (q (q (q (q (q (q (w 0x2d7639f8cfa91af 0xe345ae8bbd19f5 0x24f44eb8c6305ae 0x2dfe0098d1696bb) (w 0x1b5436984bd09be 0x18bc5ae85a313ae 0x1c5c539462f8c9e 0x144c4e188d51a02)) (q (w 0x2fbc31786450a1a 0x26643278d1d11ae 0x193e34d8c4e8c5f 0x235e27e89d716d9) (w 0x2dfa317c62f1a29 0x1c1439a4a7393ae 0x2db6326865696bb 0x14e44298d271779))) (q (q (w 0x1c1c17984050812 0x266431789c71302 0x102467a853896ff 0x2dfc1bb8beb880a) (w 0x2604383899905e6 0x2dfe67d89c70c5e 0x3386308861514e5 0x1b4a673ca4319f5)) (q (w 0x235c539863d09be 0xc441bb875b0972 0x1cfc6938c63100e 0x275c49e85471482) (w 0xcd2675c70705e6 0xfd448b82c10436 0x191c31e861909c2 0x235c53982d70d7a)))) (q (q (q (w 0x1d5c4e586a117b6 0x33ac37b85230ea6 0x1dac3b989df135a 0x10244eb893d080e) (w 0x26045f78ce705e6 0x34a45bf89990c5e 0x111c240433596fe 0x18be211848087eb)) (q (w 0x277c47b83890285 0x50e2db85e10bc6 0x23b608f8ae511d9 0x151c572c6f70ea5) (w 0x22e25bfc4b1096a 0xbcc5f7cce9022e 0x33ae66e89ca99cf 0x276c38e83bf19ce))) (q (q (w 0x339e2fa8999066a 0x25a464a806518c1 0xf3408783530e3a 0x7b40f288d5122e) (w 0x191c0db8ce7135a 0xcd44ed85e10c7a 0x34644cc4ce79332 0x50c4e34ced93be)) (q (w 0x33b431e41438bb6 0x26641798ce70286 0xefc5f78cea8287 0xd3c4d685f50e3a) (w 0x16dc2ed8c8497df 0x191c0db8136990b 0x21843dd8a7f190a 0x33ac674811710ce))))) (q (q (q (q (w 0x17d45f786db0dbe 0x28d42358cea97df 0x277c384853b10a6 0x16dc2ed85e1138e) (w 0x50c4c08bef0c7a 0x276c4cc84050812 0x45c6714143866a 0x245a29dc353135a)) (q (w 0x101c30988ed91da 0x23b25f7c5f50812 0x101c5f78a730c32 0x33844e585f50812) (w 0x20741df832a91db 0x89408b8ce910ce 0xd441a78969135a 0x33844e588ed1302))) (q (q (w 0x31fa476c7210bea 0x26b454389cb149e 0x43c6304a4f869e 0x235448b80651862) (w 0xd5411281ed03ca 0xbcc0db872112d2 0x31fa46ac9991302 0x2a1c4e54c618bba)) (q (w 0x26b463089c715ee 0x276c20388d506a6 0x293c4cc81b7066a 0x274c476863d0c8a) (w 0xcd44ed814315b2 0x1cdc4ed41439332 0x29fc67748d5866a 0x14344e181d11106)))) (q (q (q (w 0x173c2e989c711ee 0x1bc439285b513a6 0x276c05c89990dda 0x235c46a8143066a) (w 0x174446b48ed8286 0x2e42da88d691ef 0x235437686f111ee 0x23b60a188ed13be)) (q (w 0x274c47bc72519b5 0xcac197822505e2 0xf342b08867103a 0x16b43098917023e) (w 0x272c53987230b56 0x23b42fa8ce109a6 0x276c4cc8409080e 0x26022b0c143066a))) (q (q (w 0x23b6391835117de 0x17441a9817d13bd 0x50c05c88d70b6a 0x1bc4376856112d2) (w 0x2e619a89db11aa 0x2e426988ed14e5 0x25a446a87271396 0xcd44ed89990ac2)) (q (w 0x2e60a185070286 0x26bc4c081a313bd 0x1024669886114fe 0x160c4e58723080e) (w 0x2e42c489c71332 0x2d9a0a1c33513b6 0x1d5413c86f5050e 0x1b541598af50c9e)))))) (q (q (q (q (q (w 0x24f4597869b0d96 0x26bc4c0814313ae 0x21844318a7f107e 0x272c4e3872319a6) (w 0x276c05c85830b12 0x26642048407066a 0x50e2c28cdc8173 0x1cdc0bc872513a5)) (q (w 0x272c05c89cf1332 0x2e468841798286 0x271c4d7898082fb 0x26b40bc858b069e) (w 0x11ac4308a7f02fa 0x5e64cc81431396 0x142c0bec09101a5 0x2604179853a8347))) (q (q (w 0x11ac433881d06a2 0x1cda19ac9990e46 0x7444e987250ebe 0x218c525833512d2) (w 0x270c4cc855108d6 0x1ce4690417982f2 0x2acc1bb88951a6e 0x1c344d78beb10a6)) (q (w 0x1c74205840905e6 0xcd61d4831683a3 0x2c944e381d119e1 0x273c4cc81791396) (w 0xddc5de41798172 0x1b5426a86cc83a3 0x111427d862e88d7 0x158635e86cc8a77)))) (q (q (q (w 0x5e44ed80b91a0d 0x5e62118cc28173 0x194a3afc5290ae5 0x34ac32948d58df6) (w 0x23b637d88d78cae 0x151a48bc72f067d 0xa4410c493d8bba 0x266608b89969303)) (q (w 0x1a6c5de8be50d99 0x275e526833093a7 0x4c006801710e1 0x115463d49f993f2) (w 0x293e39585710ae6 0x1b3216dc2d105b5 0x1d6c58386bb05a6 0x136c025845c94e7))) (q (q (w 0x115a597c4810916 0x2f9633986750e56 0x2c322d0c72b0b41 0xf2c54a4b0d8e5a) (w 0x162439b4beb878e 0xc5c39f8b0a97df 0xdc21884b70ea6 0x19c432986550572)) (q (w 0x2fbc32683e30d36 0x2c2e39287370b1a 0xa3c630c0370431 0x31fe32a8c7b8ca6) (w 0x1a6c18b87530dea 0x330e1d488f4990b 0xcba670c64d1161 0x1e4236bc6db0dae))))) (q (q (q (q (w 0x58a673c52701e2 0x140c009416386da 0x1c1c39a436d89f2 0x33ae526832e99d3) (w 0x28d451b81170e46 0x33be0dc813699db 0x2a2244dc89b0621 0x2fd41044a898bb6)) (q (w 0x1fd43c687db0242 0x303439a4cf18ff2 0x1dec4a64cfb826e 0x1c7c21c86669a03) (w 0x3042683c1f903ea 0x256a608c1f303ea 0x1dc44ad4d098ed6 0x3456606813c9a23))) (q (q (w 0x256a5d0c2371741 0x24dc1a28d178ee6 0x19409e4d198682 0x348634d8caa9a3b) (w 0x348e33e8951041e 0x7d439a8cd90661 0x28dc56f4d2783ee 0x5c4244d298fce)) (q (w 0x24aa424c00d0026 0x2022691cd230d06 0x24dc2ee8a990dee 0x199c4a84d2b8ee6) (w 0x185c2b884330896 0x2ae44a4890b0b02 0x227c0828117021e 0x251438287351a4e)))) (q (q (q (w 0x1c5c0fc81f51a56 0x24aa693cd191266 0x22a43f78c11069a 0x346449987170e6a) (w 0x34c634d8cc89a57 0x25046958705128a 0x1dcc49b839d1a4e 0x9e416b8bce9a4f)) (q (w 0x1bd439f86550426 0x25540f8869b0eaa 0x25043b98937073a 0x256a691cd271a46) (w 0x10c2693cd23069e 0x195432985e1042e 0x193418b869b17de 0x250434089510e4a))) (q (q (w 0x348c4ad83511256 0x1cdc3768bbc9a57 0x348c4ad8d2b0b1a 0x1cdc3778b509a57) (w 0x256c695831d0b1a 0x34844a84d379a46 0xc7469b89410d02 0x256c1a8892b1a56)) (q (w 0x34a41264d2b9a46 0x7cc0fb81f51a53 0x24dc1a8892b1a56 0x256c68c89331a4e) (w 0x6dc57b4d279a46 0x1c9c2198acb1292 0x1cdc244848b128a 0x23242c6850f063e)))))))) (q (q (q (q (q (q (q (w 0x16403580651282 0x25541a8892b1a4e 0x348c4ad8d191266 0x348e08b83309193) (w 0x28a2693c34f126d 0x1ee409b4d2b8bfa 0x45c69bc3311036 0x24dc0eb81f703ea)) (q (w 0x25344a88721069e 0x34f668c89331192 0x34f669e81431291 0x2504340806b1a51) (w 0x7dc0fa89511a7a 0x24ac1a7893703e6 0x34a668c893306a2 0x1ac40d87b90279))) (q (q (w 0x84c5b34d3d9282 0x161469e8ade9a7f 0x75c0fb81f51292 0xd44495834f126e) (w 0x346449988c9129a 0x2b7e69487250e6e 0x25042c58d2b1289 0x1ee4432813b00d6)) (q (w 0x1c8c08b83311036 0x34a4392873715be 0x7d41a7893703ae 0x253468c893303ee) (w 0x2b7e1a8892b1192 0x2324694c7711299 0x2ef2464cadf12b6 0x1b642ad4adf873a)))) (q (q (q (w 0x30663268c189a57 0x257c1a7877b126d 0x54c4a64d3d9192 0x1c3c39189491a7a) (w 0x340269ecd191266 0x257c1a78937150e 0x12e42184d019192 0x1c2428c88049a8b)) (q (w 0x2b5a6a5c1f903ee 0x1a044a08ae70642 0x16454589409a9b 0x199c6018d070866) (w 0x1bc439289511a9a 0x25142c48bef0dde 0x257c0fc873b1a96 0x20541a8892b1192))) (q (q (w 0xcc440c8a4b0fd6 0x34f46808949022e 0x7dc0fa8d191266 0x7dc0fa8d229807) (w 0x23243bd895e9a03 0x300e6938c03129a 0x257a683c5c114a9 0x300c4ad88c90ed6)) (q (w 0x19d42688be49193 0x300e0e4813c97cb 0x19cc68cc4db08ad 0xc4a458c8b11a4f) (w 0x7dc464892f0e16 0x191a69ecaa703e6 0x14342c385df03d6 0x35361a48d089a97))))) (q (q (q (q (w 0x1ca43bd8bef1299 0x353449b877912b6 0x348c4994d4d928a 0x20540fb81f51a9a) (w 0x108c5974d239a7a 0x353653e8d009a7b 0x225455987470a6d 0x146459d8807101e)) (q (w 0x7e40fb870b1a46 0x257a3a3c8c9125e 0x14dc2db87391482 0x7e40fb88950e8e) (w 0x1464464892f0e1a 0x2dde2db8b769a47 0xc3a668c3b719a1 0x201c59d41d183a2))) (q (q (w 0x348e464892f1a46 0x1c340f981f703a1 0x225439c88c9125e 0x348c42e88530f32) (w 0x1d1c4af81f903ee 0x2324497870d0a32 0x201c51b8b0483a3 0xddc6a6830c83f3)) (q (w 0x1bb439487571266 0x24bc0f985dd17de 0x257c0e889451192 0x1b641894b058e8e) (w 0x7cc0fb85fd0ab6 0x4e2691c8c9125e 0x21946914d4d80d6 0x45c40a881b154e)))) (q (q (q (w 0x25341a489331a02 0x1dd44a64d23960a 0x2c166918937160a 0xc5a691c541195d) (w 0x134c3234d4f8bd6 0x345e5828d169aa3 0x354e28685870c8d 0x24cc34183471255)) (q (w 0x28dc4508d010e6a 0x24bc3838807154e 0x3406582895b1192 0xc3c6aac377062d) (w 0x34066a989411a02 0x1c1c0f981f703ca 0x23244978b0512b6 0x257c0e889450bba))) (q (q (w 0x7dc6804d578e8e 0x2c144ad870703e6 0x25142ee88c9125e 0x7463a3895f03a2) (w 0x7ac4758b8119dd 0x355c485811103a2 0x24bc38381f303ee 0x34a4582895b1192)) (q (w 0x2c144ad8d17126e 0x1d1e3968ba083a3 0x742485caaf0a6d 0x7e449941d18e36) (w 0x24bc0fa834b1676 0x75c60f41f99192 0x160c2c2894d1282 0x1ee439b81d11292)))))) (q (q (q (q (q (w 0x7444a48727101e 0x24bc59d81f91256 0x2c944a241f99192 0x7444a481f9160b) (w 0x7e41a9893683f3 0x1c7466884009677 0x23ac65e86bb073e 0x6dc0e682c312a2)) (q (w 0x304409e824b0d02 0x16144a6894100d6 0x25540f881f50b06 0x2cec49581d11292) (w 0x20343f58807146e 0x24cc548880f0f72 0x7e449b81f30692 0x1c9c39b88c9125e))) (q (q (w 0x252458281d11292 0x255442441f583a2 0x1b5426a86c083f3 0xdc218424b8d9a) (w 0x195432985ed1093 0x141c36a48eb8eb6 0x1af413c492b8d42 0x13f436a86d30d46)) (q (w 0x24dc631892b03f2 0x256c4aa81f10ee6 0x24ce39e873f03ea 0x2902582c1f51a21) (w 0x2cee582894d1266 0x164234848b1281 0x25245d481b7027a 0xc4c40787b903a2)))) (q (q (q (w 0x7dc0fa895b0e0e 0x13f40f988c9125e 0x1ae44e94ba1882a 0x16044a0867d12a2) (w 0x25140fc85351742 0x16dc2f085dd0ba2 0x33a43b989371676 0x1c44582894d1266)) (q (w 0x7444a4895503e2 0x2a9c450880f1566 0x7d44ad87070626 0x7cc464892f03ee) (w 0x148c2bd8a7883a3 0x7ce1d18aaa83e3 0x34220e8c1d112bd 0x1c020e8c1d103ea))) (q (q (w 0x204c07381510e86 0x7de205864a83eb 0x200a0fcc40b0ff9 0x148c68d440b8816) (w 0x5e62be81788c97 0xc223a1c5870f39 0x1c545ae43098e4a 0x1ff62598b7e8f3b)) (q (w 0x290a29dc57d0a75 0x1c8c66948038baa 0x24be2c08cca9193 0x2e2a499c70d1399) (w 0x1c8c4eb49378e3e 0x3fc00481029283 0x19d4377867881ff 0xc7e2c4831e8207))))) (q (q (q (q (w 0x19d625b84bb0319 0x19e62dc85bf0929 0x19424a2c5e50669 0x1d5c3ad8c150dee) (w 0x194607b83a90bd6 0x32924a4c01718a5 0x24cc450494d9772 0x23e4674495199d2)) (q (w 0x102c44a48f98e0e 0x1e060e8878092ab 0x256e35182e50da9 0xddc29b8aaf0619) (w 0x257e3a987550b6e 0x83c4b382250661 0x1a6c657865b1372 0x2e6429a86db082a))) (q (q (w 0x218453f8867103a 0x265c39181171452 0x1b4c16c88d2939b 0x9e409b86bd03aa) (w 0x1d6c5f986a309f6 0x31741d4873d0e7e 0x16dc2e188f51542 0x1eec4de8939139a)) (q (w 0x26dc2fe8a2910ce 0x265c39181170b1a 0x29a42c289b5068a 0x23d24e6c73108be) (w 0x1ae418449d38bca 0x8942ec89b917e6 0x1be437e83311542 0x2a82184cc5d05e2)))) (q (q (q (w 0x19524ebc73d0bb2 0x2a8634d8bbd0dea 0x23aa557c3a90642 0x2ef439b86f50b0a) (w 0xea44da87270d36 0x1b2a582c3350bd6 0x194c47586bd08f6 0x1bb437a82790e6e)) (q (w 0x1a6c3278bbd0426 0x207418483250752 0x1c8c08b8a2910ce 0x24e45578b050bfa) (w 0xd444b383a9137a 0x17ac4d98345132e 0x2fcc19a85e5136e 0x1d6a184c9d718ba))) (q (q (w 0x17545f943358972 0x1ae457a8c470bce 0x250410d81030d76 0x1ec43928a37146a) (w 0x28bc09d89b90866 0x26f449c806b0f2a 0x26dc2fe83091642 0x2c944da8117063e)) (q (w 0x2502475c345132e 0x4da557ca37146a 0x8945578b058f62 0x29a439b87251372) (w 0x14c4398896711d6 0x26dc2fe83091642 0x2c944da8117063e 0xc7e1a88345132e))))))) (q (q (q (q (q (q (w 0x10e409c8a451191 0x191a475c11700d6 0x234c4db85b70a1e 0x6dc0e48b210a6e) (w 0x29fc19881370db6 0x219c430881d0f76 0x45c391851911ea 0x10540db89c494d3)) (q (w 0x120432285b700b2 0x26dc286863d0912 0x32d421985f50bfa 0x26c44e68a691192) (w 0x259c184822511d6 0x265c08b851906a2 0x29a618f89b3068a 0x28d446484331615))) (q (q (w 0x26c403581390f62 0x1c9439b89cd0b1e 0x146408b8a691372 0x265c4de89390aa2) (w 0xd444b3831f1366 0xc745de4a69868a 0x1054329865b0dea 0x26c434d806b1392)) (q (w 0x2a1c39b89b7139a 0x259c53489b50e4e 0x23d418f89b306a2 0x12dc42443098612) (w 0x15724e6c655063f 0x1c7c21c85210216 0x190c286859094d3 0x29145144b0b8c82)))) (q (q (q (w 0x45c5354b3b826e 0x2bc6578866496ff 0x285a150c2a30542 0x198a151c7150e3e) (w 0x45c09c4b8b8872 0x1a8c1d3875a9743 0x14342c3863c9823 0x311e085855a982b)) (q (w 0x314e38f84390ab9 0xcc207cc0f918d9 0x82a636c11b05f6 0x2ec43ce4ca584f6) (w 0x1c5c4d04bb192d6 0x1c8c5034cd18e2a 0x23a2668ccd11352 0x23120e7c8c7039e))) (q (q (w 0x7160e781bd038a 0x4c00680171131 0x354432041cf91c6 0x141c2f1864291c7) (w 0x34062bd893c99a7 0x3426023804b0ae1 0x3446395844b1729 0x345e1e6811f0655)) (q (w 0x156a68dc1e30359 0x110a694c1110c0e 0x182454a48399072 0xc426a8c1d10c0a) (w 0x1bec2a64d5785ea 0x4440e0813a9ab3 0x2960e880a49ab7 0x2e725c8c1d11721))))) (q (q (q (q (w 0x74444e4b9d83a2 0x20460e88810913b 0x123c1c1d10f05 0x7443c2400583a2) (w 0x266e0e8899a8f0b 0x1e1a3c7c1d10f1d 0x7443c6478783a2 0x1fe60e887f88f1b)) (q (w 0x1fea053c1d1014d 0x7443fa47fb83a2 0x1e6e0e8879a8feb 0x9a23d5c1d10f55) (w 0x74449f426983a2 0x48e0e88122927f 0xb3a54ac1d11529 0x7444e842cf83a2))) (q (q (w 0x32260e88c8893a3 0x2faa65fc1d1197d 0x74444d4beb83a2 0x7460e88cf09137) (w 0x33c63c687e50459 0xcc0178165031d 0xa1c36741658012 0x1e343ee4d5d8526)) (q (w 0x45c59d4d5f8412 0x4c4494d618e46 0x358e5078017001a 0x359635085050d95) (w 0x10026b3c78f0929 0x4a42b94d6983ce 0x1b526b5c52b0e5e 0x35be2868d6d8d36)))) (q (q (q (w 0x17ba19ac4b70669 0x35c63aa875b0e7a 0x1d4a6b9c7170e69 0x7244744d758df2) (w 0x7f45a34d77837e 0x293c22c8570968f 0x35ee0888b3a9af3 0x9c41d64d7d8382)) (q (w 0xa6404f427184d6 0xa663868a5a813f 0x120a52dc4171acd 0x120e212854f004e) (w 0x35fe37a86fd06e9 0xbcc3918117065d 0x1834088855a9b03 0x29fc59c4d838e36))) (q (q (w 0x361645488a10f32 0x361e34786950ea9 0x19c26c4c21b0ce5 0x110a6c5c67300ae) (w 0x2c0a418c8471062 0x6fc09e4d8d844a 0x2dae1128b6a9b1f 0x194c32a834f18c1)) (q (w 0x1a4e349868f04de 0x28726c8c1bf0275 0xfec6c38a210ed6 0x1eec09c46938d26) (w 0x36563738b8a9b27 0x33ba6cbc225049d 0xba43494d998f72 0x366e0f686468d27)))))) (q (q (q (q (q (w 0x15626cec117155d 0x1e3c41c4d9f822e 0x368601a84309073 0x1a5634786950ea5) (w 0x368e32a8c610ca5 0xf826d2c11b0ab5 0x23226d3c05500a2 0x163422b4aef95de)) (q (w 0x148c6804da98b06 0x17742918ce49a03 0x1a4c3b989bc9b57 0x36be3ba8a0e9b5b) (w 0x36c60c6802d0315 0x1a546c385e50759 0x1dbc5078a2106a2 0x26f413b826f0eea))) (q (q (w 0x9de3498dad143a 0x1a4436585131b5d 0x9bc17789bd0d1e 0x2042137c2730d26) (w 0x9ba139c2f505ee 0x1e1c2fc426f84ee 0x7040888a2e84ef 0x1a5603582508d27)) (q (w 0x9bc34786910d99 0x1a3e51a8c5284df 0x1162348c2030619 0x27443fa49bd80a2) (w 0x28760198218941f 0x4da510c5fd1b3d 0x30ac2374d878212 0x22363cd888c9857)))) (q (q (q (w 0x13da408c8110ccd 0x49442f47ff8ffe 0x2002183c527060e 0xb34031805d0f0a) (w 0x1fd41118786859b 0x217e3958c189003 0x306608581150f1d 0x16426cfc5bf1529)) (q (w 0x36b632186410a1e 0x36be11687ab0fc1 0x22726d9c72d067d 0x17946964db5840a) (w 0x2d7e07a8b5e9b6f 0x1b426dcc5b70ea5 0x45409c4dbb8a26 0x1eb444a4dbd80b6))) (q (q (w 0x1732133c68d04ce 0x17323d6c7f310d6 0x1a2c13347f38922 0x26ac1a089c084cf) (w 0x2aac30c8bf29b7f 0xe746614dc19616 0x94414f822e9987 0x178c5f94dc3849a)) (q (w 0x143c3214dc58ba6 0x267446889a31b8f 0x33ec60c86789b93 0x14dc38a86250bf6) (w 0x228453f85190e0a 0x16c09c4dcb8f3a 0x1cc42ca8dc09b9b 0x16dc4db87ad0aa2))))) (q (w 0x1dc447a87451376 0x10fc3c08c07036e 0x22a43dd85310872 0x155c20381150216) (w 0x12ac44f8a350e2a 0x146438285370a72 0x24543ce88a114fe 0x6e0cbb10222)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(18,515044718053547161499015979150),(33,124824173590529663033212935),(55,62871559003799854343397511),(58,62871559003799854209179781),(79,1067465272343003277),(82,389300641935207681905832873525591345864708),(83,3189150858733424164177580376726053472253952017),(85,14462598659849064669190),(92,1491011),(108,12544308438262509395987),(109,15384953880132746133523),(113,1130525566757953671),(115,100067639189659),(117,968373436358566035),(124,7859209291242790887558),(127,116560313417877),(129,130857387475110),(145,212945636025492529259076435972),(160,1135024764445753439),(161,16711868617),(169,136905708282071),(174,1032478869355459468289500438581),(176,9076798002144061571207),(177,981889732597473426),(178,544759510679549850211432243333),(186,7969930301278451712136),(188,120960709206217),(190,62871706577752443885592712),(209,7563957791726800871560),(210,67405731727066671241920652),(211,8302034753247350743241),(226,711654512695975969),(227,1387172460931506229),(231,981897982155816976),(232,28317910111547137614676465219986985602716404957188),(248,1139534415213011092),(249,139101979811997),(250,5111776354931606614421562975297691),(251,27112816739),(252,26643054691),(260,1315075283132653572),(261,1315079681447600132),(268,810742502202318980),(271,89464347790448513903558663),(278,10847144907794660253702),(279,10847144912193109417990),(286,819750800968704134),(287,1035923583082487942),(293,129757808558254),(307,8377625554007159994497039079997458),(308,1806001728584532012),(310,105565935476894),(311,235),(312,864795044384989340),(313,2150190453584401461496005454520324),(315,262472608284849956897687650308),(325,66800826099900788803485832),(326,76473192157747075364536482),(332,11363577191111095369757),(336,7261870196598804012843447135625254),(337,136354877857879),(343,126941269622481847775969294),(349,549707643026093256057979797638),(358,1480779323962796200058799742124041),(359,32038895664264827462058000),(365,8633945523490613698722),(368,8633945523490613641361),(382,14905230450026009223186),(387,959367336615452819),(388,1139547607808778304),(390,169328817643556),(394,2352987313126665153439488146645004),(395,16980345020),(396,2793753),(399,995412079304810661),(405,1396149973036613654),(409,1121513960731312182),(410,139101979844796),(411,1387177408733831221),(434,1270082716897075218),(438,8634089656273023344775),(440,200118431744044),(441,9076770979996205965462),(454,8633945525140149616802),(457,8633927506343123763357),(460,1135012671898681500),(463,8633945525139679756445),(471,9298023808193998979227),(472,1400683259813601330),(473,1135011022027219100),(474,136905708282057),(496,549703412597448901392638066830),(497,136904701427878),(506,8523368653936427344068),(513,8302034751047723122833),(517,27381252195),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(525,1459208065542299652),(526,1459212463857246212),(536,954875284611965060),(545,12027736546106405347334),(553,74357129229057803783684231),(555,963883583378350214),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(565,15839387824),(571,819741999438938135),(577,66498890031625530464845957),(586,15053020595190753755202),(588,923326993851793540),(590,932334193106534532),(592,986377388634980484),(593,119860593524899),(613,108203214755541699263078479),(663,981902380739747986),(665,1139528917520589001),(666,186923151433796),(669,118211795869897),(670,130875555151805764021444661),(671,11437512780696078565398),(674,66801010733996155004666020),(684,1540282755446259734),(687,1860038328989564950),(688,129756265054383),(690,124259109470341),(693,1878064822462619730),(696,999917878962077846),(699,1013428127551529110),(718,1531287651356467285),(720,1040449725718405270),(764,14610298741271156064322),(768,995342251456725000),(783,1008928926440472731),(791,972894631460675782),(805,1121518367436087446),(807,16980082875),(808,139102516584605),(821,26297162157928486757777430),(826,7564052382712339865754),(828,123314344747336099095494722),(839,15237474523479968129046),(840,169335864131637),(841,3468379737512246239240),(842,10920940906132697063460),(844,1648378493358686254),(854,138552692973652),(859,1387175209375014948),(864,131407076245678),(875,1396180210076278806),(885,129359564235807841105625138),(929,123709353959560),(931,130857387352239),(943,9076798003793396162710),(960,22972247214609227875139588),(961,1751936540138848260),(962,1769950938648330244),(963,1787965337157812228),(964,27917549576),(965,15237379927543069720595),(966,1823994134176776196),(967,1842008532686258180),(968,7748447747163028619411),(969,9076811516241478590614),(970,31133308234815862091358230),(971,15237542059880044871702),(972,3547445),(973,1751958533056086060),(974,1693419987324821589),(977,89464348038150891455676424),(978,3318031),(979,3481873),(980,3547409),(981,1769972931565568044),(982,2515281263158786803703400460992540),(983,11437512784544503349267),(986,3449113),(988,3514649),(989,3547417),(992,3318043),(994,3416349),(996,3514653),(997,3547421),(998,3383583),(999,3514655),(1000,8302034753247350349981),(1004,3219749),(1005,3252517),(1007,3186983),(1009,3252519),(1013,3481897),(1015,3547433),(1016,14352044320389790793794),(1017,105181121531399714988720156),(1018,1783483730447679532),(1019,14942340130748496445506),(1020,1819512527466643500),(1021,1842030525603495980),(1022,1139529467276435661),(1023,262472305868950137102397882384),(1024,17613609726801645310645872814238875652),(1025,16980336853),(1026,126035018231867610875183154),(1028,1013430876733325513),(1029,3449141),(1032,32702415023542671729326757736682564768141433520132),(1033,1108009767241474203),(1035,3449143),(1038,3547447),(1045,3547457),(1046,3252549),(1047,113260906021007),(1048,2150187984958800258232302042628102),(1049,3285317),(1050,3318087),(1051,3318109),(1052,252563344724350999821138575364),(1055,3481929),(1056,3514697),(1057,990910679572709523),(1058,130568490055422470280331314),(1059,14610298737421724516418),(1060,954875284611965093),(1061,80273342496875),(1062,756685010740740136),(1063,8523395679932775022793),(1066,153938137980950),(1067,3449173),(1069,10367601642015057035286),(1071,130857387614409),(1074,3514711),(1078,900800198816596040),(1080,954843394345042004),(1082,3514721),(1083,864771401797632064),(1085,1134987379439861884),(1086,963850593599782998),(1087,819735405523927094),(1088,102762974694719633668759561),(1090,13245293721362373451798),(1094,1643872141999194156),(1096,1035908187637710950),(1097,1008886589873487968),(1098,124826092412252981700476978),(1099,810728206269186100),(1100,657604719426961424),(1101,51177630859696522518938014279056539652),(1102,51177630859696522518938014279056826374),(1105,9224227824150620070042),(1109,1117012568181407864),(1110,1040455772025577638),(1111,3416445),(1112,4990044759108665685488665401540742),(1113,103065538357668497993728060),(1115,3383679),(1116,12654997893409333985302),(1124,1540278906820018231),(1125,76472675594872015193186460),(1130,15839420612),(1131,1017921280006226052),(1137,1013430876934627488),(1141,3800421137436625002537),(1142,950367285595668612),(1147,1126036811544150194),(1148,4464643547772372820018),(1157,1391676062706606162),(1163,7932955736241568268438),(1164,711649014467035166),(1173,139103322087600),(1175,1013430876867518665),(1177,1878047778421571637),(1179,124825649627337670324174870),(1181,8486403092793753395252),(1182,9335065929974743187652),(1183,8052963399303364416785811996065796),(1184,103374594981762691779313686),(1186,139103321890973),(1188,8634058124478226407589),(1190,1035937876733272169),(1192,36574359943365023043649589),(1194,1022661787384861841762177138738),(1196,122407650373614628820762655),(1197,139102180974737),(1199,626473226449514000504806875172),(1205,12618117933655130808342),(1216,810740302977540228),(1217,1013431976714764495),(1224,8302039248048467902494),(1228,864791189852258327),(1229,262468981064678267941168398340),(1239,186922681524277),(1246,1035941177416278159),(1250,414377899525931016),(1252,436895897662758920),(1254,8707881137816957681861),(1256,1787965339640979460),(1257,9335065932722111774748),(1258,9261373529272213880982),(1259,139102919237789),(1260,1139531116677685405),(1262,1116972980930379896),(1264,9150454357554480742416),(1276,981901280825409620),(1282,981902380337037398),(1287,262463237744594295481530769412),(1294,810742502202318997),(1296,1540284404713701431),(1298,12618036868861838114889),(1299,12618036870511105556559),(1300,12618104422856248696854),(1301,6383316631413488566420),(1302,1265563178176659478),(1303,3468379737510031573000),(1304,11474406286437630132246),(1305,1387155418501275701),(1306,3383639),(1307,3383607),(1308,2547993),(1309,4353710854812477947926),(1310,421967748591690496340042733038596064854020),(1311,153937466810400),(1312,16980590812),(1313,16980345051),(1314,2810137),(1315,10367601645863683375126),(1316,292182262238213492791027351569),(1317,3481959),(1318,1540282755446104086),(1319,69823657410009289765077124),(1320,11437512784544503603222),(1321,11437373172956055117855),(1322,1531287651155107925),(1323,56826191963905616159858828),(1324,7969952822025367494789),(1325,17614096571487847391846150224063021060),(1326,1387154319325175837),(1327,130304208502836),(1328,130306355986516),(1329,139104798736604),(1330,9297884160865784561694),(1331,8633945526239057166495),(1332,1540287703248609299),(1333,35062649212482430412857366),(1334,9150310206077084893214),(1335,2531613),(1336,11400380605617169367072),(1337,626468995135876361187879043229),(1338,1544798449567416388),(1339,4464535452037144952900),(1340,9335065929974743187604),(1341,103669742931986839857840166),(1342,2548021),(1343,3416405),(1344,16980394180),(1345,9076838540038265970854),(1346,2352987320683521518265183074754572),(1347,16711950551),(1348,8302007727800893153481),(1349,1013428676904665224),(1350,12986944727088527310875),(1351,7969952819276588228756),(1352,1387155418165714980),(1353,139104060145843),(1354,262470492037476332793191841836),(1355,62870636653085369849487502),(1356,1139548159443738805),(1357,139104998891581),(1358,1396180759832092691),(1359,1013430876867567764),(1360,16980082852),(1361,1116998822607650870),(1362,9335025395928627650708),(1363,3416373),(1364,139103322087612),(1365,139101979771037),(1366,1265575270992486450),(1367,15237433991081509568534),(1368,35061985084649333087158308),(1369,3514709),(1370,3136315825087020679204),(1371,1697920837367799890),(1372,3383655),(1373,16980492496),(1374,9335065933273479381197),(1375,16980492464),(1376,35062243352573865502179359),(1377,68010194790009567702106260),(1378,1139548159779184797),(1379,131407076188334),(1380,1265576920259928114),(1381,70730462455180858096132256),(1382,139102180974761),(1383,4464391319254735290390),(1384,85838345315539250143535116),(1385,102770058384057175516815396),(1386,3121461),(1387,972894631594893460),(1388,16711999704),(1389,10367484533577982648346),(1390,15168315597),(1391,139104999710901),(1392,2531625),(1393,180871810433032),(1394,139104060408019),(1395,124259109773476),(1396,9076816018191502762162),(1397,1387172462475051061),(1398,136905708183753),(1399,846844682976043694842144284694),(1400,7261870196599025378302320429162534),(1401,102767402548323564393242706),(1402,9335106447525834768546),(1403,391859901523484704),(1404,1540284404713799750),(1405,2793801),(1406,139102986404027),(1407,139103389196484),(1408,139103389196452),(1409,11437512784544503603238),(1410,27649114134),(1411,9335106447525364908189),(1412,2150158270771006118234128973406212),(1413,74961702850860256048349344),(1414,9224412492627606724791),(1415,2810167),(1416,262470492037476336092465086468),(1417,972891332455989384),(1418,15168208933),(1419,12544222866021097578525),(1420,4280059003001081430038),(1421,864791192402665526),(1422,15168282820),(1423,869299193499615293),(1424,105563586043937),(1425,15973613741),(1426,16711868629),(1427,1400671166997774358),(1428,7674624745369370738828),(1429,100067437764742),(1430,12654997889560707645462),(1431,72241804197143180798927044),(1432,136904701649097),(1433,29058400264),(1434,15839297573),(1435,4280081524847844958278),(1436,102770058384061024948363300),(1437,4353854987594887331862),(1438,869298093920936096),(1439,67102393593621030745907350),(1440,1261030437799772177),(1441,9076816018191838306482),(1442,32947139699609123953328172),(1443,8634116660276118233255),(1444,12101532526851584983081),(1445,7084401004151520624668),(1446,116561118240852),(1447,75566055071195379098968221),(1448,16980394148),(1449,2531609),(1450,62870636590033324993511560),(1451,1387155418031472676),(1452,531454996156514335),(1453,30240126795807),(1454,1693419988264484949),(1455,990910679572783237),(1456,1481748054784229444),(1457,53330005368863),(1458,92368641007625),(1459,139103388934308),(1460,12544803873806019633234),(1461,11437445230550092947487),(1462,15503753380),(1463,1135044007576961088),(1464,170427993604127),(1465,9224480046622621188243),(1466,2810165),(1467,12544781373949824639058),(1468,31433842382079912250097672),(1469,124258572869796),(1470,15168282788),(1471,35062649212482430412857399),(1472,1265575270522699812),(1473,15973589168),(1474,19931594760),(1475,10920940906132697063462),(1476,1540287703248609311),(1477,886400735498763035597200875593),(1478,1531292598621872157),(1479,1531292598487629853),(1480,2150128559605231334346751075393563),(1481,74357239914028594649227462),(1482,9076811514592278274246),(1483,9150553435095270719608),(1484,35667591746645609616678934),(1485,109960826789897),(1486,33551491928950896100589612),(1487,1013428676904648840),(1488,153937466810376),(1489,9335065929974206242976),(1490,1013431976446255264),(1491,8302007728900270194847),(1492,1013428677844263072),(1493,8302021240249377882269),(1494,7084274891259944075280),(1495,1108012517093335079),(1496,4464580491881843695638),(1497,130856984846512),(1498,75564874335441879278280861),(1499,66497856896837421320347796),(1500,1035937873579024425),(1501,138552693170293),(1502,16980590780),(1503,138552693170260),(1504,138550679904310),(1505,13872496543863465910313),(1506,124255820914821),(1507,8338883196601329025156),(1508,67102393539577835217404049),(1509,1531345377126162514),(1510,136352327770232),(1511,129757473218736),(1512,138551350992960),(1513,139103389122724),(1514,287233524321834031972079927304),(1515,9076816013242291151026),(1516,15168282825),(1517,9335106449725394895010),(1518,138550545686580),(1519,129757875830948),(1520,12544348966810663952413),(1521,135255904018630),(1522,71939609680760917881831558),(1523,138004548583588),(1524,1139540462862368932),(1525,262470492037476332793527459884),(1526,1139548160517480621),(1527,136905708282069),(1528,9150589481488032718968),(1529,981897982156210240),(1530,93696104699460626541625351),(1531,1261048030589878294),(1532,869283249304879120),(1533,11437512784544503578655),(1534,9150553421901131186296),(1535,139102986444981),(1536,1139542110049312935),(1537,153933574184968),(1538,108203214755541699262603271),(1539,153934379614213),(1540,869298644079050780),(1541,1693419988130267219),(1542,3088665),(1543,36574359997418661516328968),(1544,139102986346669),(1545,47193029763943742325923400148406370308),(1546,1013431976714739913),(1547,9335043399330074755220),(1548,1842020080779714564),(1549,12101532530700077023273),(1550,108312969494662),(1551,153936527171616),(1552,12101532540045925842961),(1553,74357461157846294518423702),(1554,767558489697981452630001631241),(1555,15680200863405396246536),(1556,3837138962656105070600),(1557,13909313449923613081608),(1558,74356870862035935812698271),(1559,869294795519344656),(1560,11437512780695877238815),(1561,7637744768021773295756),(1562,579421832775745762476176982148),(1563,76471494859125663271723153),(1564,1108012517094252719),(1565,614085362838499057492575682680),(1566,886400735277397600362400391175),(1567,9335169515514481582200),(1568,869299194304913553),(1569,1040453574143418569),(1570,247718872374042632),(1571,12618104422856248672275),(1572,9150661547879103561848),(1573,1117012568382709880),(1574,76473708657583836319948920),(1575,139104060145851),(1576,76473782516606729610182818),(1577,12618036865013211799574),(1578,139102516781244),(1579,2941239),(1580,2287643984012358369288),(1581,1121517267924459668),(1582,139101979713693),(1583,8228216242957416915008),(1584,887308094182588581),(1585,1053948428160475298),(1586,74357461301979076122427542),(1587,9297978721614351212598),(1588,108202698242201285109932073),(1589,7674633752568625479820),(1590,11437512798288398827539),(1591,66195625320336024197562508),(1592,74357461319984127709347974),(1593,972891882211819653),(1594,1860020734655774742),(1595,7969952822025031950483),(1596,8191327264457543311495),(1597,8707881120222623891621),(1598,2941209),(1599,1062973769558425768),(1600,7674633752569565028492),(1601,963857187447693335),(1602,139102986338472),(1603,11437445232199360462895),(1604,421967749342159459622661963987299036446724),(1605,7674638256168252850309),(1606,8302034751047723458720),(1607,8302007724501753921695),(1608,1035950524204638342),(1609,12618577314011262107718),(1610,11437512784544503603231),(1611,138549740380200),(1612,13758922916),(1613,13960323248),(1614,139102986404013),(1615,131404995559591),(1616,4990042280206309504225034221305990),(1617,1531289302033203285),(1618,1315079681783144452),(1619,16577495204),(1620,15168086189),(1621,15839584420),(1622,15237542081323005001750),(1623,15839584452),(1624,15503753325),(1625,9076770979996407218326),(1626,12618036868861838139414),(1627,1013430876733251732),(1628,1121523314097315975),(1629,12618036868861838041110),(1630,136905171460193),(1631,465525886210949823445525536671426889138180),(1632,10810269458237556883522),(1633,1139514621720789020),(1634,4280068014048962846742),(1635,1035925232349929606),(1636,1139540463198052540),(1637,8302025743849005637833),(1638,1013431976446206112),(1639,1013431976379097248),(1640,136353804632183),(1641,1013431975707672733),(1642,139103321989277),(1643,129756332302505),(1644,3088695),(1645,1126035162276708530),(1646,16711876823),(1647,436895897662758934),(1648,127006882062505),(1649,11437512786193771020310),(1650,990910679573217413),(1651,959366236768223379),(1652,1693419988264484917),(1653,846844682976075229385384714262),(1654,1860038328989499447),(1655,153933708501014),(1656,252559716987521837668862312452),(1657,153938137686038),(1658,1535791248634716210),(1659,139102516682909),(1660,1531277205324726301),(1661,4464643554372395204630),(1662,35062243352573865502171165),(1663,9076870067985174880457),(1664,1139534415213011140),(1665,8117540287063193264261),(1666,1013431976714756297),(1667,12544348983854101094485),(1668,999917878961578119),(1669,1121518367436087431),(1670,1396180759362314271),(1671,1013431976714305681),(1672,8523409192380991725769),(1673,1071983720075550921),(1674,25300303880),(1675,1396163716931960863),(1676,1076477972109123718),(1677,68010268423848631332905102),(1678,153934379614225),(1679,557140121031335525053537443990),(1680,16980435108),(1681,1062976520485282005),(1682,8523368657784919343254),(1683,609136323133382041686701817990),(1684,12618104421206981230623),(1685,12618104435501102194710),(1686,1139540462862344349),(1687,139102986444957),(1688,139103322153148),(1689,1139548159443738781),(1690,8302034753246813757597),(1691,4353679326865300652054),(1692,8302007727800557535380),(1693,15975272215088604815391),(1694,72241804197143181134528713),(1695,139103388999853),(1696,129757540229301),(1697,1139548160517750965),(1698,1067469673342738564),(1699,126039777491838627939500082),(1700,1261048029985816593),(1701,1013427027637182621),(1702,153936527171606),(1703,139102516641949),(1704,262472003526792244406432153644),(1705,1013430876733251744),(1706,16980344893),(1707,1387172460931538997),(1708,1022438075987951764),(1709,1261055728781877256),(1710,130855843766437),(1711,19948899517284195091136516),(1712,423386199433338912),(1713,1008926177124515936),(1714,139104194502857),(1715,262470492037476332790507159556),(1716,7121298999746992775313),(1717,999917878961954963),(1718,16980246704),(1719,139103322054832),(1720,76473265962750964663812252),(1721,1693419988130267191),(1722,139104060407987),(1723,86871887847441),(1724,4503229787095005882048728666259588),(1725,4353854987594887331871),(1726,4353854987594887602207),(1727,1022421581635739802),(1728,1396163717401862197),(1729,188022327492639),(1730,13909367499717016461348),(1731,153935319138323),(1732,1108016365720846375),(1733,1108016365720846471),(1734,93696104915640006664953897),(1735,153933708402696),(1736,1261024939570503688),(1737,29058318344),(1738,886400735498763035596462563379),(1739,89464348038150891925479432),(1740,235847324770326),(1741,8302025743848535761041),(1742,1860038328989442086),(1743,17614238568165740802326436309092384812),(1744,954875284611965077),(1745,1062973768954380456),(1746,103367511432038389123571731),(1747,549705528586604144961552375943),(1748,9187491977934352736390),(1749,9335065929974877429893),(1750,614086269754247217548077826193),(1751,262474118076930293647676858374),(1752,8117414157133615939717),(1753,8523251546600273920150),(1754,51177630859696522518938014278855467014),(1755,1139540463197888669),(1756,139105000063069),(1757,1071986468787191953),(1758,153937466695687),(1759,1135006620221702198),(1760,2821305635711231438174434578143208501269569564),(1761,6004321182859828938078344638955526),(1762,8302030241949530955840),(1763,8302034753246343725201),(1764,549711875078123118211866476560),(1765,2454434036765831028136353276116996),(1766,153934379532295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2254105826105f9 0x1f843ee85991b86 0x102c0358435197e 0x30643c087850f1a) (w 0x101c08a810b022e 0x82e2558a350aae 0x8c126821b0ced 0x1cb4326820b0042)) (q (w 0x14642ab84331372 0x45c4cb89bb146a 0xbf46618dc085fb 0x29fc28c85370a72) (w 0x22a43f78bb11142 0x1c54185879d113e 0x143c6b64dc18e0a 0x170c0e489b711a6))) (q (q (w 0x1eec60389b11b82 0x8401182510586 0x1fbc17e84390f02 0x454085830b1152) (w 0x155c20385370956 0x14e444f8a350e2a 0x1e744508a7f0a32 0xbf65e88bb10e0a)) (q (w 0x8c60383ef04a1 0x10e43c08dc18042 0x99c1054dcf880e 0x4540858117000a) (w 0x82e51a8557080e 0x82a6e7c4ab1b9d 0x14e417e8dcf1b82 0x1eec18587050a6e)))) (q (q (q (w 0x228453f88a90fde 0x28d428c87150aae 0x454085879d113e 0x16dc18b42fd9762) (w 0x14dc6e7c39d1b83 0x228453f85190e0a 0x10e43c04dd18f3a 0x101c08a810b0416)) (q (w 0x82e2558a350aae 0x36fe1f2876b1b7d 0xbf45d881171ba2 0x306c264849485fb) (w 0x3064002878104ce 0x15540858117080a 0x374630487f084cf 0x173443483ef1376))) (q (q (w 0xfbc5e886250e8a 0x26c46e388d29ba7 0x374c0e581c9136e 0x106420285b70bea) (w 0x843f7802304a2 0x99c6038625036e 0x14e42ce8dbd0956 0xc2c44f88a71082)) (q (w 0x14dc45487bb0e2a 0x228453f85190e0a 0x21a26e9c2fd0f3a 0xd042e689a71ba2) (w 0x36fe3128dbf0e8a 0x36fc0e483411b91 0x301c0db86251ba6 0x1c5408b82670832))))) (q (q (q (q (w 0x229c420889f0616 0x36f417e859d0bea 0x10142db88a90f76 0x1c1429b85390956) (w 0x1e744508a7f0a32 0x28346e388e09b7f 0x6dc3128b1113d6 0x1334035806100ca)) (q (w 0x36fc2ae813919f6 0x16742db84050956 0x1c5438285370a72 0x29fc45487bb0a32) (w 0x1e7444f8a351142 0x248217ec2fd0bea 0x28326dfc1dd03d6 0x3294127463f8c7e))) (q (q (w 0x118c3c04ca5849a 0x118c5884dc78042 0x157409c84cd0042 0x1894010813c88c7) (w 0x14dc45487bb1b96 0x228453f85190a72 0x2592312c7050f3a 0x118a588c1170682)) (q (w 0x14e42558a290b3a 0x2c446e4c5190a6e 0x1c54382877312ce 0x22a43dd897712d2) (w 0x227c51a88a114fe 0x208217ec2fd0f3a 0xd72410c38b04d2 0x225a588c73105fa)))) (q (q (q (w 0xa9c0644dcb802e 0xbd43fc82c7049e 0x7642498599112a 0x1da2043c5cd010e) (w 0x1a34132868907a2 0x16f40b58cbf1aae 0x7dc6e18205010e 0x4f421c8461086a)) (q (w 0x1eec1058dc70f02 0x22a43d487990fde 0xf940888117116e 0x1f4c60c886f0f1a) (w 0x1e7c3c288250fc2 0x155c203810b0f06 0x45444f8a350e2a 0x14dc29c84ab1762))) (q (q (w 0x228453f85190e0a 0x372a043c76b0f3a 0x190c27080af0c26 0x233c353850f004a) (w 0x23c410c81c917d2 0xf6420083a30742 0x24444c58985132a 0x32613781b712fa)) (q (w 0x1e6c41b84930b99 0x9f41c5881f1046 0x2d5c18682f502d6 0xb0c2db83e50192) (w 0x934128829f0ed6 0x105425584190046 0x18460385370a72 0x44458880870036)))))) (q (q (q (q (q (w 0x14643828bb1022e 0x22a43cc87ef0f76 0xbf43ce88a114fe 0x263c1338462810f) (w 0x7de2028dbd146a 0x1a3434582f71129 0x157409c8dc91b8e 0x6dc31f84948417)) (q (w 0x164409e84e70992 0x1e0422f806b1836 0x154408585551832 0x82c2028dbd0bea) (w 0x36f451a853103ee 0x12ac20285b70b3a 0x1c1428c85370a72 0x29fc45487bb0e2a))) (q (q (w 0x229c420889f1142 0x21c39882fd0f3a 0x82e1f7897e83ef 0x6c105876b0191) (w 0x21c60381971742 0x106429b84150b6e 0x94416187bb0272 0x29fc28c85390046)) (q (w 0x22a43f787051142 0x7dc03082fd0f3a 0x1f843318dc28193 0xa7c54a87ab099e) (w 0x2852105c24d04a2 0x249433183d91b66 0xd741058689134e 0xbc437382f504fa)))) (q (q (q (w 0x86c0648b57061a 0x4142aa824d04a2 0x4e40cb84ab0046 0x14dc29c859d1742) (w 0xc0008061180e 0x1c54382808703ee 0x1e643f787bb0a32 0x2ae44508a7f1152)) (q (w 0x1cc417e879d113e 0x1e0421a84948007 0x101c08a810b1832 0x371c314813c810f) (w 0x14dc29c85bf0193 0x155c0858115080e 0x146438a87051762 0x228453f88a90f76))) (q (q (w 0x17f43ce889f146a 0x33544bd40038006 0x21c2de85bb11de 0x21e4b984ab12ee) (w 0x1bb41468b3d067d 0x7de13787570802 0xddc0fb874912f5 0x8c5ab830d05e2)) (q (w 0x2c440f283d9010e 0x45c0888965121e 0x1c545d88557020a 0x227c51a88a90f32) (w 0x14dc29c85b7125a 0x29fc28c870512c6 0x25cc17e879d1142 0x79458540878006))))) (q (q (q (q (w 0x2c446e48111121e 0x14c44b980870bea 0x22a43dd87150aa2 0x25dc4b4889f146a) (w 0x1c1400185370b6e 0x1e744508a7f0a32 0x45406440878e62 0x18945d885570216)) (q (w 0x14dc29c84ab010e 0x28d4001896912ee 0x228444f87bb14fe 0x1c54382879d1152) (w 0x143424040038a32 0x106421a8d66810f 0x7de11d86768193 0x82e346868b1129))) (q (q (w 0xc32126c77317a1 0xc42128c20506fe 0x1a6c36842659aaa 0xa7e35d867a84cf) (w 0xa9e17982051479 0x102a17ec6a90cb1 0x10d420d438b8f1e 0x21a443587f11066)) (q (w 0x211a1e8c4ab0b9a 0x23ea1f7c5c70b76 0x196a205c9e70bca 0x274c4db44638d36) (w 0x123624687f28927 0x14dc29c84ab0f01 0x2b615580ac899f 0xc5c1bb869117d1)))) (q (q (q (w 0x10ec06442ab8d36 0xbc4c040c9882e 0x8141c2830c8b33 0x8943b389548b7f) (w 0x1b2a2e6c331065e 0x1bd4329462589b6 0x1d9e37786528c7f 0x32ba08dc11b0f5d)) (q (w 0x9e23d4c98d14be 0x9bc565427984de 0x1fc61378a668f5f 0xe4a3f9c26f160d) (w 0x9bc1c6439384de 0xe7e137839e871b 0x2bd240fc26f17b5 0x9bc006482384de))) (q (q (w 0xa36137828c801b 0x4a170c26f05c1 0x9bc00b401384de 0x20961378c50802f) (w 0x30d2419c26f18c5 0x9bc16d483784de 0x21a61378a7285b7 0x25221b6c26f06d9)) (q (w 0x9bc5a3486b84de 0x252613d82ce84df 0x1e724aac2410005 0x225a4c0ca7f1142) (w 0x323c5f949d3801a 0x3400b887e94cf 0x2b2e00b887a94e7 0x140c27c836d001a))))))) (q (q (q (q (q (q (w 0x5c009889095eb 0x7744624b07801a 0x1b4a588cbad03c2 0x2adc6744b478d5e) (w 0x24040f288e8956f 0x4c4e94bad9b7e 0x1a7c32a49d3802e 0x3400b884c9763)) (q (w 0x2f461a18002909b 0x2b2e00680131595 0x2f6e090843b0ab9 0x2db261ac34d132d) (w 0xb7c13c4c51841e 0x32fe12f8c6385a6 0x1c5438281171b91 0x359e0888cee99ab))) (q (q (w 0x36ce0ef81eb1229 0x33ea6e1c1e51225 0x371e38a81110372 0x372e1ef83dd04f1) (w 0x1eec53f8a3519a9 0x1e7445488a1113e 0x2f465e88c348f3b 0x2f444be834712fd)) (q (w 0x2ade3828ab697a3 0x6261ac5d917e5 0x374600680170026 0x21326e9c28f0eb5) (w 0x4c539484d8026 0x37561e9827894e7 0x268a116c2a50459 0x2cbc5d94dc39b86)))) (q (q (q (w 0xedc0d94dd785d2 0xc9c05c879c9bb3 0x2f460018bd10f3b 0x1b326eac3d71ba9) (w 0x1dc44c54ddb94be 0x296e20c8a5a9bbb 0x377e309861913a5 0x14e25e8c77317a1)) (q (w 0x13f432149819302 0x372c59f82789bc3 0x7ec23189609bc7 0x1c1428c89809bcb) (w 0x379e34d863e9303 0x37ae1268de99482 0x1fcc49582b31ac9 0x16dc1a38dea9acb))) (q (q (w 0x37a26f5c981082a 0x26ac4c084150b6e 0x1b024c0c76b1bd6 0x260455b4deb89f6) (w 0x260628c871517a2 0xa55bc2810411 0x1d946c040039302 0x20cc2004981903a)) (q (w 0xe3ce800297a3 0xd343cec7731375 0xc4c7895512ee 0x35cc105889e9bdb) (w 0xe244594def85e6 0x1e72459cbe10b96 0x37b46f789a7068e 0x1c544aa800312ee))))) (q (q (q (q (w 0x2772001c5190e0a 0x19da3cec12b024a 0x12ac3d649559a4e 0x349e1068b668f5b) (w 0xad615b82b50361 0x22aa6f6c6bb0ce5 0x334c27e8def8ba6 0x22aa6f8c6450c82)) (q (w 0x28fa6f9c4ff0a12 0x37d628c85390632 0x23226fbc2e711c9 0x144c3234a7b94f6) (w 0x1cf430c8c4c9bf3 0x37ee30c88aa989b 0xea45628c4d1615 0x3782562c1df1446))) (q (q (w 0x12d43214c4d8c32 0x1cf435088aa896b 0x1af43684dfd8eb6 0x241c0e58b189bff) (w 0x380e4328dc89c03 0x205440d8a7f0f72 0x381e35482789c0b 0x1952704c4b70861)) (q (w 0x2c042184e0b9a8a 0x383e6c988669c1b 0x3512708c1cb1be9 0x351632b8655006a) (w 0x384e38485c11631 0x385647883a312fd 0x2eca70bc77512fd 0x318c13c88ab0d7a)))) (q (q (q (w 0x1d6c39f873d0d42 0x1434566895d0eae 0x386e2f28ac49c33 0x285a70ec1511155) (w 0x74c5244e1f8206 0x219c40e86d69c43 0x1ec451b86d69c47 0x389e10884309c4b)) (q (w 0x24ea714c83f08dd 0x232410d843307c6 0x214c40e8a350656 0x1f4249dc11710ba) (w 0xd0c4d44e2b8bca 0x3862716c3510006 0x386651183a90bca 0x196a6f7c5e31bdd))) (q (q (w 0x2f32717c69d0842 0x2392718c003069a 0x6dc0f4860d1492 0x22ac56288e3124e) (w 0xea44eb85e51556 0x15442c889ed1446 0x83c6908a16958b 0x241c0e58af70872)) (q (w 0x1c8c28c8531158a 0x27b451181171422 0x105436b8e10958b 0x1ec41078463146e) (w 0x386448381cb147e 0x288c08b8a11077e 0xd344df8e31158a 0x26fa562c0031c5a)))))) (q (q (q (q (q (w 0x1dd45624e19869a 0x17be2d185ee958b 0xd440018ac51c31 0x38660e48b18958b) (w 0x1dbc716c35312fd 0x672718c0031326 0x38c44ca419d827e 0x9bc6f64e31958a)) (q (w 0x9be37a873f04f2 0x376c1758e21119d 0xcba3b0c6af0ec2 0x218c40e8a4b1b2a) (w 0x36563918c5310ce 0x95c108892b0861 0x26343d4864d16a2 0x14644c287611b2a))) (q (q (w 0x45c29887230e8a 0x264c1a5897d077e 0x95c5e747618006 0x1cdc377869b16a2) (w 0xc4c987610b1a 0x262a3b0cac51c62 0x2b143b08d958eea 0xc56289931c5a)) (q (w 0x17442f089d28ec3 0x376e02e8138958b 0x121c24584d108b9 0x45c7028d809c43) (w 0x196a719c3bf1c63 0x277271ac211084e 0x140c4554e37829a 0x38ee3048a5a9c73)))) (q (q (q (w 0x28d43dc8ab31b91 0x28cc6e4c807101e 0x24cc3d981389c7b 0x38f271fc023003e) (w 0x38cc4d54e41822e 0xc345a981369c67 0x391610d83309c87 0x496092812b10f5)) (q (w 0x2a5271ec70d1c79 0x285a723c5c70b76 0x22341b84ce199c2 0x22363b78a2286e3) (w 0x141c2184e498006 0xc72489be9c97 0x393634f86d09c93 0x191a727c3df067d))) (q (q (w 0x22ac6f78e518a0e 0x37c66f886130c32 0x241c5f0838919e9 0xd1c4d482f31be2) (w 0x2392729c70d03ca 0x144c59d8e55837e 0x172c48381eb0c8e 0x4443068cc50b6e)) (q (w 0x146438d8e53124e 0x117c2c8870d0006 0x2842729c5310aa2 0x1d847298e578eda) (w 0x1a744554e538006 0x217272cc6130c32 0x16dc29b8cc51302 0x26a408b8e591616))))) (q (q (q (q (w 0x7ac2a88531068e 0x1a5c39d88b3120e 0x26a24c0c5190e1a 0x1da41e68e59868e) (w 0x18345148865117e 0x1cec4c089270222 0x2ecc5e786af0e36 0x141436a498185d2)) (q (w 0x288c4c08e569cb7 0xc5118e5313da 0x34ea4c0c7611c92 0x2e6458c885d0332) (w 0x44438685190a6e 0x34ee1a589808333 0x19dc6d384331925 0x1c942a88ded12aa))) (q (q (w 0x219c0338d929927 0x1f4c59d8a2903b2 0xe1c1e587ab1aa2 0x38145198d8106fa) (w 0x1c342e385cb1b92 0x86c64947ab8e36 0x28d444a83310c92 0x26e442e8853103a)) (q (w 0xbcc3d58b7f0a6e 0x117c3b789971332 0x64c311870d0a32 0x260439d871b0172) (w 0x33123d5cd3b0ec2 0x191432385f50b6e 0x265c2c6850d022e 0x1c343d5876f1362)))) (q (q (q (w 0x1eae69d89810ec2 0x183440d88651451 0x225608b83cd14a6 0x1c6c3b78997122a) (w 0x1d843d58c939a76 0x33362c68ccc8f57 0x354608b87231c79 0x333271ec1c1026d)) (q (w 0x34ec4cb4e498bea 0x2f8442e87bb147e 0x14640ef876f11ea 0x324c3d581b70ec2) (w 0x2ccc42e47ab8ec2 0x324e5a98a329667 0x1c3438d834b1c65 0x38ce3b0898113be))) (q (q (w 0x27022b5c5b70ad5 0x26923d5c7ab1c66 0x3902719c71f0e46 0xef451d4e418e1a) (w 0x1a7c36a43bd8382 0x384c3138b989ca7 0x26dc39185c1022e 0x146469d876f132e)) (q (w 0x189e3d587610e1a 0xdfc1bc83bb1b3d 0x28ec58c84cd0bee 0x45c57b8d611c82) (w 0xd2c4d583798e46 0x284c4ef89c103ae 0x1c3428c87ab0c4e 0x2552313c9810ec2)))))))) (q (q (q (q (q (q (q (w 0x17d465a47ab8e4a 0x26041a986269a77 0x260601185388c4f 0x3226cfc0b301a1) (w 0x8c1e845b98b72 0xc4c29c85370aba 0x2a9c53f88650532 0x146419788151036)) (q (w 0x28a21e8c2f30e1a 0x10cc67048b99172 0x6ba670c55d18a6 0x72c09e4e139c3a) (w 0x17442f088aa9c3b 0x8ac220866a9cbb 0x338e1798ce29cbf 0xf4233dc4570cf5))) (q (q (w 0xf463918605077e 0x1b2c6e584e30365 0x398634d84fd159a 0x398e52086f516a1) (w 0x1794483890b0531 0x1582485c70d0b6e 0x39961cb87f318c6 0x39943278c6308d5)) (q (w 0x35945554e658d36 0x2c2c2c886131156 0x17944ae8c4d1be2 0x18346be4d6583be) (w 0x182c3d64d7d8e36 0x37b413c46078c0e 0xcfc37e83050c17 0x3592733c72d1b96)))) (q (q (q (w 0x284431385510a62 0x35f44934e698006 0x39a60018e691cd7 0x38fc4168ce10835) (w 0xc344238933146a 0x37242e487b30f62 0x1c3428c8e01026e 0x241c0e5838113b6)) (q (w 0x13f4283886a8837 0x398c4658de90e7a 0xf941858ce19482 0x39a450886271c7f) (w 0x1ef2736c0030ec2 0x5c400e814b0f0e 0x1eec3e5813d02e6 0x242c29b82f510ba))) (q (q (w 0x42c08a8e6d0b6e 0x146430486050836 0x1d841c089db0e1a 0x64c73489070396) (w 0x26a450886270e36 0x18fc3a9441b8006 0x284231fc6a70842 0xa0c6af4e3f9c7e)) (q (w 0x4f41868173003e 0x21743dd87990f96 0x45471f85b70a6e 0x1c6c20d8b3b0216) (w 0x189c38682410a32 0x72c3b0838113b6 0x39ac0018e69120e 0x1eb2141c7750006))))) (q (q (q (q (w 0x2bdc58c8595099a 0x13e40e988ab1bea 0x190c2c888e50a06 0x14c42fa8e2b1b5a) (w 0x276c3a285190aa2 0x28440ef8167022e 0x219c3cc8a328837 0x358451488b907ce)) (q (w 0xf9e08b82f30e46 0x72c14c8b53147d 0x242c20d47ad85e6 0xbcc38685191422) (w 0x45c39183bd124e 0x106e3d6890707ce 0x2a9c3fd837f1465 0x1ecc33c83b90776))) (q (q (w 0x21542fd8a3b1632 0xf9c20d837f83ae 0x14641418723022e 0xc4ed86270e1a) (w 0xd1c4df42838ec2 0x34ca1dcc0030506 0xe1451943bb8e7a 0x13345538beb0bf7)) (q (w 0x28ec58c87b30956 0x72451f8df515ee 0x22ac2ca83bb120e 0x1644472850309f2) (w 0x14c43208dad0c86 0x276c38685190aa2 0x28440f285f5022e 0x16561db8b1e8777)))) (q (q (q (w 0x23946c08a3305ce 0x21740e4881d0f32 0x179458c8537120e 0x14640f283bb0b6e) (w 0xeee08b8a110e1a 0x181c6d68e551be9 0x1544298816703d6 0x16dc2fa8a1113b6)) (q (w 0x2a9c2fd87f88c0f 0x1ecc4ac83c50792 0x6e467785c91476 0x249c0cc8607120e) (w 0x276c3a2870d0776 0xa044104199822e 0xa940b5835f0777 0x1e641988a331522))) (q (q (w 0x2e6445c8867103a 0x45c0cc8d611452 0xee44d48cd105e6 0x189c3a2870d0aa2) (w 0xc14189bf0ec2 0x170c0e68b1882d7 0xedc6fb84008773 0x358445c81b703aa)) (q (w 0xee448383a30bfa 0x26a466882f3022e 0xa0c4df816b068e 0x1c3400185190aa2) (w 0x2d5a0b5c6270ec2 0x5240d042838406 0x6861a589a48293 0x10541e2c5b70555)))))) (q (q (q (q (q (w 0x29fc1e4c5390a6e 0x21842fdc70d154e 0x96c5a846078aae 0xed44ce46279516) (w 0x6841a587251346 0x1e643488b508343 0x16dc1c0853710ba 0x17d4715863d11e6)) (q (w 0x35f4489870d0a32 0x163439b86ef0a1a 0x2cbc12e86d28cf3 0x29fc29c84150916) (w 0x10cc33c855710c2 0x163439b86ef0c4e 0x19744d1899d0a1a 0x1c3428c85510342))) (q (q (w 0x38f20d0c34b0e36 0x2a6c18846798222 0x1c3428c837e8d23 0xf9c19380b90e46) (w 0x17b461a437f822e 0x35843148b988f5b 0x1c8c38688218bfa 0x16dc29e886690ab)) (q (w 0x1c3428c8b990ab6 0x1c8c410453d8e46 0xd2c1a98999132e 0x6dc64748218e1a) (w 0x17842e88b1917e6 0x324c51f49598b6e 0x19043ab81b706ee 0x17d4306891512b2)))) (q (q (q (w 0x163439b86ed0a7a 0x2da229ec70d0a32 0x2a4453f86f50406 0x16dc6e488610eae) (w 0x1c3428c8b7f18a6 0x26c46a883770e46 0x20844db89990a7a 0xd4c1a58997135a)) (q (w 0x1c21849598ec2 0x86c5b68b010f56 0x2a6e54883310406 0x26e46e48e050c9a) (w 0x1544298853d12b2 0x26b441089b70e1a 0x265c17987231332 0x20863b083530696))) (q (q (w 0x156a153c207054d 0x48472f4959965a 0x1c343488a6a9603 0x14dc2dc85388d23) (w 0x203c51a8ab315f2 0x6ba2dcc519100e 0x163c39b4a6b8fe2 0x1364268864295f3)) (q (w 0x2cb61bb8dc0963f 0x31c25b4c30912fd 0x18a46624c359a32 0x17f408b8d610c53) (w 0x7545a04c938e1a 0x4440e18b3a9683 0x318417186d49a33 0x1934329865508f6))))) (q (q (q (q (w 0x1cdc4108d5f8d36 0x15442988af9069e 0xb842004dad8c46 0x1c6c3148b3a9bef) (w 0x3472314c70d0bfa 0x144436a4d1d83aa 0x234461787370b1e 0x14dc42e87bb1a3a)) (q (w 0x38f634d8c850b6e 0x188c28c85510a62 0x38fe4b2870d0616 0x38fa72ac7f10801) (w 0x38fe1a48c931042 0x19941768511168d 0x1b9c4c28b41119e 0x2abc4ac87950f62))) (q (q (w 0x258c5a3c117044a 0x45c51488631496 0x14641a7898d12fa 0x38fc1a485fd0e36) (w 0x357a525c8211b5a 0x17844244d5f8616 0x1a6c6428caf0caa 0x163c71fc64d1b5b)) (q (w 0xc2c2a885311abe 0x38c63868e309abf 0x4e26afcd5f0e6d 0x219c54887bb0486) (w 0xbcc5148dc912b2 0x397e3868519022e 0x1ec2734ce0f1451 0x90c3fd81390b9a)))) (q (q (q (w 0xf2c1988a91040a 0x38c47028dc9078e 0x1c6c28c811705e6 0x268c2e6ce5f0e1a) (w 0x1fee1da80b90e36 0x181a2e6c71b0b99 0x267421c871b0a32 0x397e7078c528c0f)) (q (w 0x181e05c85cd0c0d 0x39b6304860514b5 0x4540858bd50c0e 0x267421c806b1cbe) (w 0x14643fd85cd134a 0x181e05c8d5f0e1a 0x37da3fdc5d11099 0x3604466873f076e))) (q (q (w 0x38140338757036e 0x397c2db8af706ee 0x25b45bf84391aa2 0x25cc4b28117076a) (w 0x2e43038975125a 0x357c386871b0a32 0x35461bb830c8c0f 0x1c6c088860d1cd1)) (q (w 0x37de2028a5a9abf 0x262a303c3490c0d 0x181c1da8e6f869e 0x13c6ec832a9ce3) (w 0xf8c638821b00a6 0x28dc51a855d0866 0x24442fa87b103ca 0x19346af8e690272))))))) (q (q (q (q (q (q (w 0x25f44c2811700d6 0x37661a7871b0a32 0x26344be88eb1309 0x39bc6ec834f1ce7) (w 0x39c630385191ce2 0x39c473ac34f12c5 0x208452583490c0e 0x19541d08c608c0f)) (q (w 0x292e34d8bbd0ca6 0x181c18586ef0dda 0x22145a34e719042 0x14644c6897d022e) (w 0x2562442c5fd0e36 0x45c1128b990db6 0x2b7c4424b478a32 0x181c39487250dda))) (q (q (w 0x20847388e751ce2 0x18340dc8b3a910b 0x191273bc71b0222 0x2c6427c85f5036e) (w 0x1d5c2db8ac5168e 0x2d1e2c681170a32 0x377c6478ac50c81 0x7942c68ddf9746)) (q (w 0x23c473b89111cf3 0x2d1e38d8b470746 0x39ee30683cd1171 0x39e45a389110db6) (w 0x45c38d834f131a 0x2b7c28c8e72968f 0x1c943768e6f168e 0xd3c4be4adf8e52)))) (q (q (q (w 0x2214303872915be 0x20847388e751ce2 0x22162ff8d188c0f 0x1e6456fc5bf1139) (w 0x25f25a3c11510ba 0xcc268cc34f0692 0x1c34737c2f31c0a 0x17344b34e71822e)) (q (w 0x39ce4108607135a 0x2cc145814d1455 0x11fc6308c1d03b6 0x35c45f9858f08f6) (w 0x32e425b87370caa 0x1d3439e86f5195e 0xa441438b549457 0x11fc25b8c611ae2))) (q (q (w 0x1cdc329865508f6 0x28ac4dc84391362 0x21743dd8d1d11a6 0x1d3459b85370866) (w 0x14642a885310b6e 0x188c386830b12ce 0x1bd438d8885122a 0x28ae5de830b190a)) (q (w 0x181c4108e73132e 0xc2c3a78c8496ab 0x23d4609862a9973 0x1e8414e87f31642) (w 0x21cc3c38d1d113a 0x81c3dd87990f96 0x29fc08a810b040a 0x14dc5cc895f10ba))))) (q (q (q (q (w 0x26b428c85b70ea2 0x17f438d870d1272 0x32e46428c1386ee 0x2084185896716aa) (w 0x16343234b558c0e 0x6dc46989b10a1e 0x2cec2db806500d6 0x32e638d8cc51cd2)) (q (w 0x32458a82f716ad 0x193429c855d082a 0x1ec44dc8a7f146a 0x181409c8e5f0f66) (w 0x26b428c8dc91972 0x32e6035871b0e1a 0x2cc1f183390365 0x10cc21c88d31372))) (q (q (w 0x4f42ab81b70392 0x214c30c87bb146a 0x174429b8bf310ba 0x14642db85e10926) (w 0x32144db83b51362 0x265c38d870d0616 0x32e408289ad0b9a 0x26c40358d5f122a)) (q (w 0x259c5aa89b7076a 0x2f526b8c6071042 0x1824302855514b6 0x32e408a810b1ae2) (w 0x14641da89b100d6 0x208438689ad12ce 0x2da43038b55136e 0x39c45b44a5b8c0e)))) (q (q (q (w 0x1ca44dc8997044a 0x26b452d870f0e4a 0x181e410860712ce 0x45c410c349134d) (w 0x2d5638f8b8a94b7 0x205409c8c251521 0x82c40287b1100e 0xd244bb89a705e6)) (q (w 0x1c34345868d06a6 0x1c8c4104b8b8a32 0x296c1a7898f1716 0x181e30388219376) (w 0xc4a0aec70d02b9 0x38f44b24a5b854e 0x1544298870d1926 0xd4c1a786230a32))) (q (q (w 0x1b6c2674b8b8692 0x91c030895918da 0x1eec53f8e691b7a 0x28a44338861103a) (w 0x2e2c4b18d19022e 0xd3c28c871b0bfa 0x117c1a480b906a6 0x154429887370b1e)) (q (w 0x304a267c6070c46 0x26643144b8b8e9e 0x2e2c51546298696 0xc2c4b38355190a) (w 0x2da42678629099e 0x16344ce44cf899e 0x16346ec46299346 0x28ae4c58963131a)))))) (q (q (q (q (q (w 0x268c4d2858d1c7d 0x2e2e05c85310b9a 0x3724548820316a1 0x25d44b281170c9a) (w 0x1cdc515870d1716 0xd2405c8353069e 0x2612515c71b099e 0x18a42e6898b0b1a)) (q (w 0x5722e6c0b90d02 0xcc443087390cbe 0x38146e48c530d22 0x1c34179811712da) (w 0x25cc4b189650b1a 0x146438d8a2b0b9a 0x2e41a9834f0e6e 0x173630384cf0692))) (q (q (w 0x36b239ccb530271 0x28ae32682410612 0x14c47028dc91535 0xbcc386864d0aa2) (w 0x25fc4cb89990e46 0x28ac4b383510696 0x26dc2c689ad0a62 0x28ae2e684cf0e6e)) (q (w 0x1c347208b2d16fd 0xd441a5897f132e 0x26e438f868112ce 0x26dc2c689b11456) (w 0x133c39b85cd135a 0xd4c52544cf8c0e 0x133c37786ed069e 0x181e0f2890e8b9b)))) (q (q (q (w 0xd52515c28f0431 0x26c2525c2410612 0x37244db86910a7a 0x25fc38682f310aa) (w 0x1bb4525896706a2 0x1c944dc80b90e1e 0x1ca42e68997022e 0x198446444cf899e)) (q (w 0x57440a88610662 0x45c38f851905e6 0x133e41084ce8a7b 0x20cc2e6c6b90da5) (w 0x1cf439f88ab1896 0x1ae4365469192ba 0x215605b82789043 0x1084630869117d9))) (q (q (w 0x193434d86530caa 0x292e08f8e7a8d23 0x318421883a10669 0x1a6c3298655006e) (w 0x1d945144a9b8c9a 0xac40814b2d865e 0x109c10b86569717 0x304e029867697db)) (q (w 0x85c612c3350861 0x2db45bb828c98c3 0x95e200825705a2 0x108443584fb0da9) (w 0x1954329873d1066 0xb4635d8abe851b 0x193c4194b77903e 0x7ec1008b509927))))) (q (q (q (q (w 0xb4641982d09973 0x2ef432786f50519 0x1dc4505428d8d36 0xa341c88833179e) (w 0xa326b8c9530d36 0x372654d8dad9972 0xe4465c883316ed 0x254c1464b779b92)) (q (w 0x194c1ce8c609b93 0x193434d8a9b0caa 0x30943294c61929a 0x19345a8869b0422) (w 0x27b44ae828c984b 0x24b41464dd9899e 0x35bc4b94e3d92da 0x1bd45794e3f92da))) (q (q (w 0x1a6c18b8bbd0b6e 0x2844442892695e7 0x3472442c1eb03ba 0x2c5c472885d0f76) (w 0x39dc4938a6d03c2 0x1c6c28c8885120e 0x286c2fe8198910b 0x29fc12b41998e36)) (q (w 0x22e40db8861076e 0xbcc0cc8d611452 0x14641a389a9022e 0x95e38d870d12ba) (w 0x22e62fa85b71615 0x1a42738c00f18e1 0xe7450b89ed0482 0x26a2348c4cf1bb2)))) (q (q (q (w 0x286c4ed83471c82 0x1c6c34889791ce7 0x37641bb839d1326 0x25746494691899e) (w 0x39d649383d90802 0x1cfc6ea89e10801 0x16dc3ad87570d52 0x25747348b9900ca)) (q (w 0x39d24f0c9930e1a 0x221438f89e10222 0x133c120899306b2 0x197c6a3875693c3) (w 0x32d44ac85b710c2 0x146408b82f3198a 0x5ac72c870d0e3e 0x39620b5c4cf1436))) (q (q (w 0x5ae267816b0332 0x14641dc8b47162d 0x20cc6b741998e1a 0x664508839112ba) (w 0x264c4ae881f053a 0xddc1ce83a3120e 0x27b46ec8a1b13b6 0xddc7394199899e)) (q (w 0xee6267839d1326 0x1a4438f819912f2 0x26720ccc4cf1bb2 0x279a32fc935051a) (w 0x2a6c4f44691851a 0x37225a3c67f0482 0x14c41858b4716ee 0x2dde001867f0482))))))))) (q (q (q (q (q (q (q (q (w 0x32d665c828d1309 0x29fc382851915e5 0x197c08b896b10c2 0x197e5bb8cb50682) (w 0x794579c7f117a1 0x246c3268d3f0c9e 0x36b465c867f13d2 0x32e430685fd0d22)) (q (w 0xc5bb8cb50cbe 0xe441688d708cbf 0x197c1ce8b47103e 0xc298867f1972) (w 0x100232fce3d05a3 0x4c4364b47836e 0x13f45bbc017001a 0xc5c36a85d1196b))) (q (q (w 0x1a44146892b0d36 0x197e3b8865f05d2 0x351e08b81111b85 0x2ade5488ab71465) (w 0x32e432f4d718fae 0x20cc71f465f8332 0x35bc4c54dc98ee2 0x1e645198dd9930a)) (q (w 0x45c4b5877110ce 0x26746b789a29c7b 0x38f43b88e3f868e 0x282c6b789e89c7b) (w 0x3904345853c9ce7 0xc9c05c80030e2a 0x1b3435d8e731bb2 0x38fc2fe875d0d36)))) (q (q (q (w 0xc3229ece3d0bfa 0xb6c29e4dd996a6 0xe441bb881f1b92 0xb461688cb9073a) (w 0x82c3dc8ab319a9 0x28cc403880f146a 0x1c1438a851905e6 0x664168865e8417)) (q (w 0x16e41e28b368333 0xa7456f42d18e1a 0x219c1bb881f0f32 0x257438d855713c2) (w 0x28446f88907022a 0x1c345ea841505a2 0x10e472f810b0d02 0x14641208a9b142e))) (q (q (w 0x357c4938a1b13b6 0x16444c9888500d6 0x1544298819908be 0x4540858e6d099e) (w 0x10e472f868117aa 0x117c2988a9b142e 0x90438689db1436 0x14640cc899300d6)) (q (w 0x186468f42d1899e 0x5ac12b8a1685b7 0x25e438d84cf0772 0x5ae267899305a2) (w 0x39a4234846514ed 0x201212bc1170006 0x360440a8e050d16 0xbcc12b87650eba))))) (q (q (q (q (w 0x45c382871b0a32 0x207a12bc3270172 0x3094168c6cd0d76 0x263452f82e90773) (w 0xee229ec7451262 0xd1c17489a50d36 0x38346f243b98a62 0x1d1400581fb0402)) (q (w 0x16e433e83b88b73 0x14c422f800318c2 0x19f4630853d04ae 0x117c298816b0006) (w 0x1c6c734416b8332 0xee608b806b04af 0x28d429b86db1659 0x1ecc3d88a7f146e))) (q (q (w 0x29b432081390b6e 0x17d430685fd1422 0x117c2c885190772 0x133c38d85510a62) (w 0x2a8c08b819900d6 0x25e21dcc4cf02d6 0x133c0b583b9069a 0x14c41a68c608773)) (q (w 0x5ac1dc800308be 0x2e4105416b8332 0x1ae45f94199864e 0xcd45de86cd0e7a) (w 0x368c329828f050e 0x26e434d864d0caa 0x2fca105c2410cfe 0x26da1dcc5d10bc2)))) (q (q (q (w 0x193c63187711ade 0xc10589671272 0x5ac26789bf1362 0x19f461289b88a7b) (w 0x259c298853d08be 0x133c4df80030416 0xbac36a453d82d6 0x197e08281b48b73)) (q (w 0x137c27189151632 0x16dc1dc8e770392 0xd9c1b48a4111ea 0x1b2c469873f072e) (w 0x35bc28682eb18c6 0x146434d8771136e 0x5ac4df87051272 0x82c4b389b1099e))) (q (q (w 0x5ac26789bf0006 0x21a446543b98a7a 0x84421884b1096e 0x1a6c3268b510ca6) (w 0x24e422f867d1372 0xc1dc820b12ce 0x5ac29884cf137e 0xee62108afe8417)) (q (w 0x1b5229ec4fb0b99 0x13ec36545cd8d42 0x1cf413c8bf30d76 0x1a6c49c8bbd0c9e) (w 0x1b342398b8a910b 0x221441186bb0d96 0x193469f86530842 0x1a0c33f89b11372)))))) (q (q (q (q (q (w 0x32fa442c69b1272 0x1b3436a8c0108fa 0xe5433e82d31362 0x19345de89b91046) (w 0x83c23186550dea 0x24e434d888512ce 0x133c0b589bf0006 0x17643ab416b8416)) (q (w 0x11f635c8cfe8417 0x1b2a267c2b10d99 0xae426748858d7a 0x232e14386d4899f) (w 0x27866d1865508f6 0x2b644e6864d195e 0x19524e6c64d195e 0x31fc5de4a77851e))) (q (q (w 0x2bfe34d86ed0dde 0x194a596c77502d5 0x72c48049e193c2 0xf043f983f1166f) (w 0xddc44e829d058a 0x28344f086f5177a 0x1a6c1da89cf129e 0x9461288aff0e6e)) (q (w 0x138c0828d1b1735 0x4f409f829d0d82 0x5c456f86cb026e 0x18d431683810396) (w 0x270c4f3840b1236 0x19e46de825113d6 0x1eec3cc87cb165a 0x146429b885d1056)))) (q (q (q (w 0x1a6c64289cd0b6e 0x1c3457f87370a62 0x36540b5425182d6 0x2bfc1288985076a) (w 0x368c465865484a3 0x368c14386548783 0x5ac1f2835c8cf3 0x2e8c3fd425184a2)) (q (w 0x1cdc39483548ff7 0x20ae0b583e50b1a 0x25b4415877512e5 0x9460b5825112f2) (w 0x2042415c72915f1 0x40a465c2f705ea 0x30e413c4af98436 0x2f5637a873f1717))) (q (q (w 0x15742ab81151c75 0x3096064871b0a32 0x1d4431a88211589 0x195419a88489043) (w 0x1a6c5de86f50ca6 0x3427180cc98ff 0x196c21880310056 0x257c14482ef0406)) (q (w 0x18dc13886cb0daa 0x17842e885e50c6a 0xf9428c85511056 0x2bfc39b869b02d6) (w 0x32142988c7f0e9e 0xf94177c3550e1a 0x6ca65fc45f02d6 0xa2408289111b96))))) (q (q (q (q (w 0x1b5472f8d5f09c6 0x18dc316806b0d96 0x14c44158ac50c6a 0x1cdc22f85190aa2) (w 0x32fc4c683551262 0x321457f89cd18fe 0x5ac1f285310d36 0x258a65fc25108be)) (q (w 0x5ac1f28cbf05de 0x2842177c25108be 0x33561778cbf965a 0x1e6418682030ca9) (w 0x241c1c0853710ba 0xc5c37a85b70bca 0x5ac3868519177a 0x123427b4cff8d36))) (q (q (w 0x290437a8da2891b 0x1a6c2f283ab09ef 0xbbc4c98cd519fe 0x1a0421c88109a3f) (w 0x81c55c8cab142e 0x257c4298203040a 0x14dc37382f705ea 0x14642db890b0e9e)) (q (w 0x5ac38689db1436 0xeb217bccff0d36 0x290437a873f14ee 0x1a6c0b583e505ee) (w 0x347c38d899319fe 0x944177897919aa 0xbbe39f8e0684a3 0x1d4a17bc7b31a39)))) (q (q (q (w 0x156a408c6a70bda 0xbbc3ad490b961e 0x257e3f982ef8eae 0x393a1b3c3670759) (w 0x374c5b343ad846e 0xbcc14c4a778d52 0x2d9e2cf8146961f 0xc3a66acced0f61)) (q (w 0x1cb41d64cff840a 0x3a42d8852e875b 0xc14586837501d3 0x2dc15f867a8b63) (w 0x130404f467b8176 0x13062c08d10813f 0x31b2688c57b1b55 0x1c1c6b94c6d8e46))) (q (q (w 0x46e391811a9a3f 0x71a671c71d19c5 0x1cb461c41c78e0e 0x266e204899a9873) (w 0x1e02694c51f1a51 0x19fc6cb4781880a 0x31963958c649abf 0x36325e1c7071785)) (q (w 0x1d143d44d738e42 0x20e620388388f53 0x36125edc72317b5 0x101c4184d858e1a) (w 0x32620380c89063 0xef2459c70b1165 0x1c8c52543bd821e 0x225638d88949497))))))) (q (q (q (q (q (q (w 0xa8233dc2b70cf5 0x1c8c4ac42a18452 0x29e0dd80a692b3 0xa820ddc72303a1) (w 0x1c4467441d18e42 0x36361a282508543 0x12026cac06b1741 0x1a6c6a14d978866)) (q (w 0xed437686ef1a87 0x267459689a31b57 0x1cf4210886a9b93 0x350c23e8caf1956) (w 0x21ae32687250d36 0x9e26e9c1b71c91 0x193c36a86cb0566 0x1a6c288895b0752))) (q (q (w 0x74c0e588df1202 0xcac40d87b9147e 0xefc505894f044a 0x36ac0b581170eea) (w 0x2dda435cdc910d6 0x77c4eb8c5d189a 0x35f448d88fb0816 0x275e0b5877513ce)) (q (w 0x89411184ab1061 0x1b5c1958e111632 0x13343d88605146e 0x72c57b8a3f1ac2) (w 0x45c43589eb13ae 0x5ac6e483bf0a32 0x25ca435c2511b1a 0x25b40b587751b56)))) (q (q (q (w 0x2692435c25110d6 0x28d4512834515b2 0x17f40eb813d0f62 0xd144d149d78a32) (w 0x1544298858f13ae 0x32aa4ebc45f02d6 0x313634d8c7f063a 0x271262ec45f0a62)) (q (w 0x72c37a84151b72 0xc7447986550cb6 0xd1434d8c7f128a 0x5ac22f853113ae) (w 0xf8c50a49d780d6 0x86c29c84330192 0xcac08d86d71192 0x181453f8a37146a))) (q (q (w 0x23ac73487b30f62 0x275c1df81171b2a 0x1c6c0b5851900d6 0x3241a289648193) (w 0x72c4a288ee8237 0x10e40b5811b15ee 0x2cb44b98c5d12ea 0x326128886b0192)) (q (w 0x46e27d86bd0da5 0xd2c4be8b2d0341 0x21120d0c0c902d6 0xf4440e868d0d16) (w 0xbcc38683e71b02 0x2e41df871b0a32 0xf4608b8775064e 0x2bdc3d8866118e9))))) (q (q (q (q (w 0x26346ef81b7147e 0x2444598858d0ec2 0x35f41e8898b130a 0xefc3a281170eea) (w 0xd4406481a102d6 0x19c09e41a18192 0x144c2dc43e783a6 0x1ecc1f388d10b73)) (q (w 0x2cb44d185fb0d36 0x5ac28c834b12fa 0x20844348ce08bf7 0x14e2346c93115b2) (w 0x219c234881d0dae 0x45c28c8c531cbe 0x297c3468c7e9043 0x24ec410898d0e8a))) (q (q (w 0xefc70b87611316 0x14c43a285fb07a2 0x5ac22f83e50a32 0x3241a880c90342) (w 0x68653e8d728193 0x32fa1e8caff0e6d 0xda40da45fb8192 0x1e7427184df0c9e)) (q (w 0x38d43658c631156 0x1a6c6b785d10bc2 0x249c6b28dcb19c2 0x25742a885311afa) (w 0x26a42868acd07ca 0x188c50d816b0836 0x3244c982510bf6 0x1bb437c833e8d1b)))) (q (q (q (w 0x20863098dfa8ec3 0x1eec0f183e711c9 0x22ac082885d1cc2 0x17847008a551042) (w 0x359467085b70ba2 0x14642a885310bf6 0x264c1f2870d12ba 0x1a344f6816b04a2)) (q (w 0xdfc20d42518192 0xdfe0b580c91436 0x26a40b582511cd5 0x946064899306fe) (w 0x9e21bfc7751421 0x208c5ea8dcb0b62 0x193439683ad1a7e 0x1a3650b841b85fe))) (q (q (w 0x249c48387451c35 0x34fa434c1c10396 0x193c5de82790dea 0x1a6c36582b31046) (w 0x3244ae850d1ade 0x25e2435c5fb04a2 0x1a32475c869183e 0x15442ad8a25020a)) (q (w 0x1a364ae85190a62 0x1a045348c2508d9 0x106a236c06b0872 0x285c65582170f3a) (w 0x20fc346860508da 0x1ec43db8927146a 0x15444bc88eb1afa 0x25744ed8a1b0a62)))))) (q (q (q (q (q (w 0x26a438d825102d6 0x1a6c43589ed0bf6 0x26a412883430192 0x2f246f1441b8192) (w 0x21a46b0446d9b96 0x284412885310aa2 0x32420d816b0eea 0x2a746128df48d1b)) (q (w 0x1ec451b8a350dae 0x21a408b8605147e 0x286c29885510d1a 0xefc38d825113b6) (w 0x21ac4f6816b0836 0x208a064c5fb0192 0x141c19a86cb0d76 0x32ac32982170862))) (q (q (w 0x199a128c69b0c9a 0x72c09b441b98ae 0x1a363cb87b08bf7 0x19aa3cbc6bd04f1) (w 0x45c3918a7b0dce 0x47c4858d1690d3 0x190a435c7230c1a 0x141c41048eb83be)) (q (w 0x77c41086429217 0x25cc33f8a0a9277 0x3243b9816a93af 0x11cc25884308193) (w 0x193463d8caa82d7 0x29a63be898a88e7 0x29ee4118afd04f1 0x104a566c0171231)))) (q (q (q (w 0x2bf60098017001a 0x4da596c6f50ead 0x291e290810b148e 0x27ca516ca2d026d) (w 0x1d4a5e4c9fb1662 0x1a6c4f04c258e7a 0x163a4f0c64d15b2 0x2b6434d8c851a46)) (q (w 0x315c5f789cc98af 0x2736392869b190a 0x315e2ea85e71099 0x2a9607785271549) (w 0x1b4a62ec5eb1a59 0x10a46244c758d76 0x194c33c86cd1006 0x153a401c64d0d36))) (q (q (w 0x312621785650066 0x6ca63dc0b1103d 0x27e265fc6190166 0x2b9a670c5d10bc2) (w 0x134c0684d178c9a 0x1962696c0b30366 0x22aa6b2c6a70852 0x22c26b9c5d50bce)) (q (w 0x1eda458c2350e5a 0x179447e4d7d9c52 0x184c5854d8d8bba 0xdec1c287f89b57) (w 0x37261018e629b73 0x33c26efc305067d 0x2abc2ad83cb0a42 0x2e43918a3519da))))) (q (q (q (q (w 0x338a6f1c117064e 0x379608b87b1146e 0x156c36c852114b5 0xc9c05c85fd078e) (w 0xbcc39183310446 0x296e2c48ad88447 0x1b4a6fac72515d9 0x36cc47a4dfb85da)) (q (w 0x38060f18d0e9b67 0x1032703c1e91a1d 0x38362518013002e 0x2d3a70dc42f0852) (w 0x2d3e2f5873d0a4a 0x28820ddc2050375 0x28d45578de30082 0x1562714c5fd022e))) (q (q (w 0x45c5578de30082 0x74c6a44de3946a 0x2e417981ba9c77 0x45c23b41bb864e) (w 0x181428f855a88ef 0x1e1c08e893e9c7b 0x36962908da4823b 0x38fe1e5821d1605)) (q (w 0x4a066c0af0199 0x2fd2720c4b109aa 0x1a8c5794bf58242 0x2bce3ab875b0e7e) (w 0x13da724c11b1ae5 0x1a6c1468e4f8742 0xe44419881f1c92 0x2b5a724c95d051a)))) (q (q (q (w 0x235634d842311aa 0x397e2ea85250a8d 0x45c17982251a6d 0x398626986d09a6f) (w 0x39a609b8b53038d 0x47c0e18ced1609 0x392672489ec960b 0x249c582c3cd1609)) (q (w 0x34ac1884e6b8bfa 0x1ecc3d88aa7146a 0xbcc08b81cd026e 0xddc1d189071a57) (w 0x31a736c5fd0e36 0x17c04084f3015a 0x36e46448a950f4a 0xf2c115843f0a3e))) (q (q (w 0x2abc3d385590ab6 0x1edc51b8a3519da 0xdec52381370f62 0x241c4728d2b070a) (w 0x276c0db81dd03c2 0x64c17985fd1436 0x1ec4679405f822e 0xedc2f58ced120e)) (q (w 0x45c02f840115e6 0x17e2fe895d05d2 0xc9c056c30b06b1 0x1c6c7358e6d00be) (w 0x1b64188405f942e 0x2a9c51a855b149a 0x33bc063c7b30f62 0xe8c483822b8222)))))))) (q (q (q (q (q (q (w 0x10fe49385fd06ee 0x1ec451a8b891c91 0x241c088830b19de 0x249c21f83471a9e) (w 0x4da21fca170e36 0x1b6451240c7818e 0x1ec45538a3515be 0x734035813d0f66)) (q (w 0xbde17b88e489e7 0x31c08a84f31c91 0x286c4ed830b039a 0xa741d1890706ee) (w 0xd1c4bc895d103e 0x18ac27a8e4889e7 0xc2c68e87bb10f2 0x241c0e685b712f2))) (q (q (w 0x310447283170bd6 0x10fc1ec84f3068e 0x1c6c50b805f1352 0x34ac4d4405f8bfa) (w 0xc2c401443f868e 0x11ca3d2c43f09e7 0x1e9448344738d36 0x17f438d83770746)) (q (w 0x39642fe8b048f4b 0x36ba3d3c4f3124e 0x33b455780010796 0xdec09b87b11c52) (w 0x286c21f81cd070a 0x45c120865d0bfa 0x2bca21fc3471352 0x13ca401c5eb03ba)))) (q (q (q (w 0x1e9c4018907087e 0x1c6c4ae805f0f4a 0x10fe3838dc680bf 0x17a279cc930801) (w 0x1dd44df405f8ee2 0x17e02f87a58ee2 0x34da3d3cd991035 0x2c9c5294a47839a)) (q (w 0x6ca08fc3cd023e 0x2c469681ab0c3e 0x29ec376829e8c3f 0xe7454c8c11165a) (w 0x207451a8cea853f 0x1c5439a88a9113e 0x15162a2865894a7 0x2bce472806713d9))) (q (q (w 0x67c35986b10155 0x1f3c46087690f0a 0x1484030805b00ca 0x311440d881d0dc2) (w 0xf341128b6b10d6 0x249c4ed8aa30222 0x1aec53d40ab92f2 0x14f4369895b1ae6)) (q (w 0x1ac17689ed0a22 0x1ec45a0813b11ca 0x17fc4ae83cd19da 0x4443288907037a) (w 0x25e40558a171546 0x241c49381bd0bfe 0x37f454c40ab8ca2 0x2aa0cfc39d1ae6))))) (q (q (q (q (w 0x264c38d87a5069a 0x367a055c05f0ee2 0x239402c81e105da 0x1ec46258b410276) (w 0x8943ca8aaf13da 0xa7a0dec49f022e 0x21e410d862b0b6e 0x4ec3d887bb155e)) (q (w 0x13ec28084d11736 0x2aba14fc11709ce 0x28bc3d8843315f2 0xbb447280651682) (w 0x285c35c829f04ce 0xd044d48117037a 0x67c2fe8979039a 0x241c05587a5069a))) (q (q (w 0x1dc44ae89930ca2 0x1b7c564405f80be 0x34aa055c0c7026e 0x3ec2a640c78e46) (w 0x5c00680130822 0x67e3538e1b0946 0x28dc51a822319d9 0x6f63d987b1154e)) (q (w 0x32111cd7d0279 0x86436a86cd09aa 0x1bd45de83a107f6 0x1cdc2a086530cb6) (w 0x1a6c57f85d50bce 0x17fe02f829f990a 0x26e236fc77512cd 0x1dd44cb47958eea)))) (q (q (q (w 0x17fc193835492b7 0x17f459080aa9593 0x1c11f833f020a 0x9c414783670432) (w 0x1bd437e8bbd06ee 0x1cdc2a086530cb6 0x1974642869b0bd6 0x17c564895b0e52)) (q (w 0x376409e4af98bfe 0x1e52593c381160b 0x1ca45768af9139a 0x17c2a88ac912b6) (w 0x17fe2ff8e170bfe 0x194a4e6c5eb1a65 0x2b8c2374ac98a82 0x108c3b38aec95c7))) (q (q (w 0x2be659081368ecf 0x29046f4873d1c35 0x2be42f58e65165b 0x10e451088670f76) (w 0x1d9c3ba89b1022e 0xd4c4ad869b1972 0x256e02f85ff0696 0x1ae42a08a431c35)) (q (w 0x2b6434d8cbd195e 0xd4c4ad87951443 0x106a2ffc05f0bfe 0x106e33583310dca) (w 0x36523cace450ced 0x6f608b85fd037a 0x31643db83e9184d 0x1ba420d43e98276)))))) (q (q (q (q (q (w 0x1a6c3b3441b90d2 0x21a61a783088ecf 0x17e2ff805f0eea 0x8aa2ffc6f70a8d) (w 0x1a6c27b422b8c1a 0x30ac39a44f78742 0x279c46f843900d2 0x1b4427384fb0a02)) (q (w 0x17542f38d630d7a 0x207c50589d709ee 0x253c34d847307f6 0x1a64c5870712e6) (w 0x248409e83d9168d 0x1eec1ac8dc700d6 0x324c34187351152 0x253c38d80690d22))) (q (q (w 0x1a6c62e890112e6 0x1a64c58a110e0e 0x37fa1acc4df0da1 0x13de1c8881f1066) (w 0x1a42ee8e4f1991 0x26da034c05f0d36 0x1a41ae46918ee6 0x256e2b0827880d3)) (q (w 0x358c2a28213129e 0x1bd437c873d0bce 0x2ef4649864f062e 0x2be634d894f073a) (w 0x1a425a0c50111bd 0x1a402f8a1115f2 0x386c27e888495f3 0x7ba5a3c6f70a9a)))) (q (q (q (w 0x18f4368861905b2 0x150c27e86bd11c6 0xc8c6b28be917e6 0x1dcc49c8a7b168e) (w 0x1bd434d8c110ca2 0x290418b839d0e7a 0x30ae57c85dd00d2 0x29ec5a383230ca9)) (q (w 0x1bd439e8c2b12ba 0x304434d8a41062e 0x1a60348af90bba 0x8aa177c81f05dd) (w 0x13ec244422b8e2a 0x17542f38d628647 0x256a5a3cb2d15f3 0x1bd439f8d2718c6))) (q (q (w 0x158440f495b8d36 0x2ef4348856185d2 0x284434d8b4712b6 0x30ae034805f129e) (w 0x47a625c1c91a91 0x1b0c321411f8c1a 0x33ae08880aa98bb 0x2cb222dc45b09c9)) (q (w 0x177465c8a4112b6 0x1a60348c2b19e7 0x89421c81170835 0x69e2c381a68837) (w 0x18f2615c0dd01f5 0x3602695c5870a06 0x1ec46ad43b18762 0x379409b4d2d99da))))) (w 0x699c1170396 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,515044718053547161499015979150),(33,124824173590529663033212935),(47,139102515896407),(52,139104865656919),(55,62871559003799854343397511),(58,62871559003799854209179781),(67,1013428676904665284),(79,130302598054029),(82,389300641935207681905832873525591345864708),(83,389300641935232441916208542080267184160785),(85,3468379732013882802198),(86,136351657033781),(92,1491011),(99,29319919505386771503816733),(100,16979255381),(102,62870046294216368882516103),(108,12544308438262509395987),(109,15384953880132746133523),(113,1130525566757953671),(115,100067639189659),(116,117661972979867),(117,968373436358566035),(124,7859209291242790887558),(127,116560313417877),(129,130857387475110),(141,113812943798447),(142,65969876167093161302309371872375095300),(143,391851654179627039),(145,212945636025492529259076435972),(146,9297983259302731743356),(160,1135024764445753439),(161,16711868617),(164,389329884951174371177438964367626783047694),(169,136905708282071),(174,1032478869355378396349382189109),(176,9076798002144061571207),(177,981889732597473426),(178,544759510679549850211432243333),(181,954878033323925636),(186,7969930301278451712136),(188,120960709206217),(190,62871706577752443885592712),(204,4464503925738563887157),(206,86443915016481287933517846),(207,626469296850763880140341936284),(208,11400551742402673942569),(209,7563957791726800871560),(210,67405731727066671241920652),(211,8302034753247149416649),(221,421967749017621098016838501415330152333316),(222,32040113279991276229795881),(226,711654512695975969),(227,1387175209710575669),(231,981897982155816976),(232,108210298305266000844955695),(248,1139534415213011092),(249,139101979811997),(250,5111776354931606614421562975297691),(251,9076838540037124972679),(252,26643054691),(260,1315075283132653572),(261,1139548159376588957),(268,810742502202318980),(271,89464347790448513903558663),(273,3837283095438648672264),(277,4464503911994198581277),(278,10847144917140509089798),(279,10847144912193109417990),(286,819750800968704134),(287,1035923583082487942),(293,129757808558254),(294,16913006713),(296,76473081499813826927173794),(299,423386199433068552),(306,11364333881064872648754),(307,139104194527408),(308,1806001728584532012),(310,105565935476894),(311,76473819464162810965336226),(312,864795044384989340),(313,2150190453584401461496005454520324),(315,262472608284849956897687650308),(316,102266259734690),(321,1387199400644091954),(325,66800826099900788803485832),(326,1139521219596877986),(332,11363577191111095369757),(335,9335174014715190214824),(336,206716307046453),(337,136354877857879),(339,51509734935509093791522631834990166022),(341,1387247788216582197),(343,126941269622481847775969294),(346,8191142590481790394522),(349,549707643026093256057979797638),(358,1480779323962796200058799742124041),(359,32038895664264827462058000),(360,76473265994265715688210594),(365,68010047279112320812572822),(368,869296994543485073),(375,1139531664957227170),(379,15348808041206825885737),(382,1139534963693428900),(387,959367336615452819),(388,1139547607808778304),(390,169328817643556),(394,2352987313126665153439488146645004),(395,16980345020),(396,2793753),(399,995412079304810661),(401,972891332456005768),(405,1396149973036613654),(409,1121513960731312182),(410,139101979844796),(411,1387177408733831221),(428,1062972121566273712),(434,1270082716897075218),(435,7084410015749225414812),(438,1013429776953188487),(440,4021867631414518071340),(441,9076770979996205965462),(444,157908632489868755996068710694876541788192),(447,136354475212865),(453,3763581683684949934084),(454,869298644079460514),(457,851279847053607069),(460,1135012671898681500),(463,869298643609600157),(470,8523220018653901873302),(471,9298023808193998979227),(472,35062058781549237465686066),(473,1135011022027219100),(474,136905708282057),(476,139103389196489),(477,307041168638452088749129244700),(478,531460493849042975),(480,1062973770833494184),(482,1387247786605125685),(484,102770059001067368037892149),(488,1139547609419382952),(496,549703412597448901392638066830),(497,136904701427878),(499,153936527368209),(500,257511175245254351488748273672),(503,119688268305299409180672066),(506,8523368653936427344068),(513,8302034751047723122833),(517,9335047906772287815708),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(525,35667149065317487514935337),(526,1459212463857246212),(536,954875284611965060),(543,4464580488031270854685),(545,12027736546106405347334),(553,74357129229057803783684231),(555,963883583378350214),(556,1035941177416278150),(557,4827783005190447967763901656973446),(558,1035945575865442438),(561,16980148388),(565,15839387824),(566,4503148070054836992469201363058833),(569,1139537712002793640),(571,100066162040855),(574,1108012517094449353),(577,66498890031625530464845957),(582,7059110475257423684873332975697936),(585,9335047902374241239068),(586,15053020595190753755202),(588,923326993851793540),(590,932334193106534532),(592,986377388634980484),(593,119860593524899),(602,8744770122915042140320),(608,1040455223679312073),(613,108203214755541699263078479),(615,15839125671),(633,9334921800491338055840),(635,76473265890690621108625570),(663,981902380739747986),(665,1139528917520589001),(666,186923151433796),(669,118211795869897),(670,127007486189744),(671,11437512780696078565398),(674,584376011005927966967250436260),(684,1540282755446259734),(687,1860038328989564950),(688,76473265886179324631261346),(690,124259109470341),(693,1878122548433690706),(696,999917878962077846),(699,1013428127551529110),(714,869291495843684413),(716,98967322140813),(718,1531287651356467285),(720,1040449725718405270),(728,5071174397523272421231499501068471),(732,129757472956561),(735,1387137825308483613),(742,139102181236912),(759,8265145769249046364316),(764,14610298741271156064322),(765,153935990202390),(767,1130524467246309572),(768,995342251456725000),(771,8301904120267162320926),(773,74357461319977529968476322),(783,37222724788103240020365959704943403144),(786,129756332417223),(787,76472897032375288922161321),(788,9187455929888497270838),(791,972894631460675782),(799,139102986543305),(805,1121518367436087446),(807,16980082875),(808,139102516584605),(815,8191210140077751648279),(821,26297162157928486757777430),(826,7564052382712339865754),(828,1062973768954421416),(829,609136323133382041685091147919),(838,10367601624420723245078),(839,15237474523479968129046),(840,123158188204128),(841,3468379737512246239240),(842,10920940906132697063460),(844,1648378493358686254),(854,138552692973652),(859,1387175209375014948),(864,131407076245678),(875,1396180210076278806),(879,105564391350312),(885,129359564235807841105625138),(924,20736819208),(929,123709353959560),(931,130857387352239),(943,9076798003793396162710),(944,1130507972356915350),(947,139104932765897),(960,2804229396311381688324),(961,1751936540138848260),(962,1769950938648330244),(963,1787965337157812228),(964,27917549576),(965,15237379927543069720595),(966,1823994134176776196),(967,1842008532686258180),(968,7748447747163028619411),(969,9076811516241478590614),(970,6288156113455151141362650921189398),(971,1076474122878681250),(972,3547445),(973,1751958533056086060),(974,9150409306713055330424),(977,89464348038150891455676424),(978,16644571233),(979,170976138731542),(980,1139518469944688692),(981,75264155684703896891342982),(982,9335047910077265846336),(983,8302007725051375820960),(986,3449113),(988,3514649),(989,3547417),(992,3318043),(994,3416349),(996,3514653),(997,3547421),(998,3383583),(999,3514655),(1000,8302034753247350349981),(1004,3219749),(1005,3252517),(1007,3186983),(1009,3252519),(1013,3481897),(1015,3547433),(1016,869299742987010207),(1017,1139514621251829917),(1018,1783483730447679532),(1019,14942340130748496445506),(1020,1819512527466643500),(1021,5132006769542672493382499042590760),(1022,1139529467276435661),(1023,262472305868950137102397882384),(1024,17613609726801645310645872814238875652),(1025,76472417272898788617609373),(1026,126035018231867610875183154),(1028,1013430876733325513),(1029,3449141),(1032,139104999809181),(1033,1108009767241474203),(1035,3449143),(1038,3547447),(1039,1139516821281816738),(1040,9150598493085333971064),(1041,1139514621721690274),(1042,9335178503470605254818),(1045,9187487472685860585655),(1046,3252549),(1047,113260906021007),(1048,262474119257666047147497807878),(1049,106115355779234),(1050,3318087),(1051,65894390187793823386845316),(1052,30830486416546749686530052),(1055,3481929),(1056,3514697),(1057,990910679572709523),(1058,130568490055422470280331314),(1059,14610298737421724516418),(1060,954875284611965093),(1061,80273342496875),(1062,981897982156013608),(1063,8523395679932775022793),(1066,6862963503626974257287),(1067,3449173),(1069,10367601642015057035286),(1071,130857387614409),(1074,3514711),(1076,139104932503616),(1077,391858251249270815),(1078,900800198816596040),(1080,954843394345042004),(1082,3514721),(1083,864771401797632064),(1085,1134987379439861884),(1086,963850593599782998),(1087,819735405523927094),(1088,102762974694719633668759561),(1090,129756332417199),(1094,138555109081153),(1096,1035908187637710950),(1097,1008886589873487968),(1098,391859900516835359),(1099,810728206269186100),(1100,657604719426961424),(1101,51177630859696522518938014279056539652),(1102,51177630859696522518938014279056826374),(1105,9224227824150620070042),(1109,1117012568181407864),(1110,1040455772025577638),(1111,3416445),(1112,69823804974946435258982534),(1113,37783433354946641343717405),(1115,3383679),(1116,74961702814827057358037085),(1124,1540278906820018231),(1125,32702415023542671729326757736682542253991788879876),(1130,1139529467276370068),(1131,1017921280006226052),(1137,1013430876934627488),(1141,8302034753246813479069),(1142,950367285595668612),(1147,1126036811544150194),(1148,4464643547772372820018),(1157,9150598493085669515384),(1163,7932955736241568268438),(1164,711649014467035166),(1173,139103322087600),(1175,1013430876867518665),(1177,1878047778421571637),(1179,124825649627337670324174870),(1181,614086269680406192556596240504),(1182,9335065929974743187652),(1183,8052963399303364416785811996065796),(1184,103374594981762691779313686),(1186,139103321890973),(1188,32038895664264827462000656),(1190,1035937876733272169),(1192,36574359943365023043649589),(1194,74357461319992925010313350),(1196,28412966863738020437475350),(1197,1139548708326940834),(1199,1139531663682060445),(1205,12618117933655130808342),(1216,12544308434414017486853),(1217,1013431976714764495),(1224,8302039248048467902494),(1228,864791189852258327),(1229,32039670540121858879045636),(1239,186922681524277),(1246,1035941177416278159),(1250,414377899525931016),(1252,436895897662758920),(1254,1139548158973976733),(1256,1787965339640979460),(1257,981897982156111924),(1258,9261373529272213880982),(1259,8486511172590022500448),(1260,1139531116677685405),(1262,1116972980930379896),(1264,9335174024611331735720),(1276,981901280825409620),(1282,981902380337037398),(1287,262463237744594295481530769412),(1294,810742502202318997),(1296,1139547610426286177),(1298,12618036868861838114889),(1299,12618036870511105556559),(1300,12618104422856248696854),(1301,851279296895164548),(1302,423386198426517526),(1303,3468379737510031573000),(1304,11474406286437630132246),(1305,1387155418501275701),(1306,3383639),(1307,3383607),(1308,2547993),(1309,4353710854812477947926),(1310,421967748591690496340042733038596064854020),(1311,153937466810400),(1312,16980590812),(1313,16980345051),(1314,2810137),(1315,292184982690265015284803117085),(1316,292182262238213492791027351569),(1317,391859900516810783),(1318,1540282755446104086),(1319,69823657410009289765077124),(1320,11437512784544503603222),(1321,299616552193177004301131112470),(1322,1531287651155107925),(1323,56826191963905616159858828),(1324,7969952822025367494789),(1325,136904701649109),(1326,1387154319325175837),(1327,130304208502836),(1328,130306355986516),(1329,139104798736604),(1330,9297884160865784561694),(1331,4564081967968275707289125445165120),(1332,1008905280698196020),(1333,549703714459914880380212297878),(1334,9150310206077084893214),(1335,2531613),(1336,11400380605617169367072),(1337,981897982156128310),(1338,1544798449567416388),(1339,139103389319341),(1340,9335065929974743187604),(1341,9335043392732535292066),(1342,2548021),(1343,3416405),(1344,16980394180),(1345,9076838540038265970854),(1346,2352987320683521518265183074754572),(1347,16711950551),(1348,8302007727800893153481),(1349,1013428676904665224),(1350,12986944727088527310875),(1351,7969952819276588228756),(1352,1387155418165714980),(1353,139104060145843),(1354,262470492037476332793191841836),(1355,62870636653085369849487502),(1356,1139548159443738805),(1357,76473081441260434231820456),(1358,1396180759832092691),(1359,1013430876867567764),(1360,16980082852),(1361,1116998822607650870),(1362,1139529467276009619),(1363,3416373),(1364,139103322087612),(1365,139101979771037),(1366,1265575270992486450),(1367,15237433991081509568534),(1368,35061985084649333087158308),(1369,3514709),(1370,3136315825087020679204),(1371,93098061391701701283872772),(1372,3383655),(1373,16980492496),(1374,9335065933273479381197),(1375,16980492464),(1376,35062243352573865502179359),(1377,68010194790009567702106260),(1378,9335065932723052249140),(1379,131407076188334),(1380,1062973771706212565),(1381,1135026966690889852),(1382,65894058146376852752597022),(1383,4464391319254735290390),(1384,85838345315539250143535116),(1385,102770058384057175516815396),(1386,3121461),(1387,972894631594893460),(1388,16711999704),(1389,10367484533577982648346),(1390,15168315597),(1391,51177630859696522518938014278855401478),(1392,2531625),(1393,31435023117833409923301384),(1394,139104060408019),(1395,124259109773476),(1396,9076816018191502762162),(1397,1387172462475051061),(1398,136905708183753),(1399,846844682976043694842144284694),(1400,7261870196599025378302320429162534),(1401,1117002668415320073),(1402,9298172442926567202940),(1403,391859901523484704),(1404,9335061429123894853728),(1405,2793801),(1406,124809201172684),(1407,139104798277800),(1408,3800421137435417001991),(1409,11437512784544503603238),(1410,270245117116547080),(1411,1035947774888738918),(1412,2150158270771006118234128973406212),(1413,74961702850860256048349344),(1414,9224412492627606724791),(1415,11363577191111229612061),(1416,725166955476254736),(1417,972891332455989384),(1418,15168208933),(1419,12544222866021097578525),(1420,4280059003001081430038),(1421,864791192402665526),(1422,15168282820),(1423,1013430876330582176),(1424,105563586043937),(1425,15973613741),(1426,16711868629),(1427,2398315440155849367560),(1428,7674624745369370738828),(1429,100067437764742),(1430,139102986608846),(1431,72241804197143180798927044),(1432,136904701649097),(1433,22884384776),(1434,15839297573),(1435,1008892084880941089),(1436,102770058384061024948363300),(1437,4353854987594887331862),(1438,869298093920936096),(1439,67102393593621030745907350),(1440,1008921229388414992),(1441,9076816018191838306482),(1442,32947139699609123953328172),(1443,1139533865322922080),(1444,12101532526851584983081),(1445,7084401004151520624668),(1446,116561118240852),(1447,9335052420825128099997),(1448,16980394148),(1449,2531609),(1450,108202919607636519910301769),(1451,1387155418031472676),(1452,531454996156514335),(1453,30240126795807),(1454,1693419988264484949),(1455,990910679572783237),(1456,1481748054784229444),(1457,53330005368863),(1458,92368641007625),(1459,10404391531424638009371),(1460,1139547607807819828),(1461,11437445230550092947487),(1462,15503753380),(1463,1135044007576961088),(1464,170427993604127),(1465,9224480046622621188243),(1466,2810165),(1467,981897982156275784),(1468,31433842382079912250097672),(1469,124258572869796),(1470,15168282788),(1471,35062649212482430412857399),(1472,1265575270522699812),(1473,15973589168),(1474,19931594760),(1475,10920940906132697063462),(1476,1540287703248609311),(1477,74357461319977530706722978),(1478,1531292598621872157),(1479,1531292598487629853),(1480,2150128559605231334346751075393563),(1481,74357239914028594649227462),(1482,9076811514592278274246),(1483,9150553435095270719608),(1484,35667591746645609616678934),(1485,109960826789897),(1486,33551491928950896100589612),(1487,1013428676904648840),(1488,153937466810376),(1489,9335065929974206242976),(1490,1013431976446255264),(1491,8302007728900270194847),(1492,1013428677844263072),(1493,8302021240249377882269),(1494,869283245211238428),(1495,1108012517093335079),(1496,15168020644),(1497,130856984846512),(1498,75564874335441879278280861),(1499,66497856896837421320347796),(1500,1035937873579024425),(1501,138552693170293),(1502,16980590780),(1503,138552693170260),(1504,138550679904310),(1505,13872496543860580065321),(1506,124255820914821),(1507,8338883196601329025156),(1508,8523350635683787833428),(1509,1531345377126162514),(1510,136352327770232),(1511,129757473218736),(1512,7121298999747663904928),(1513,139103389122724),(1514,76473819464162811703558306),(1515,9076816013242291151026),(1516,15168282825),(1517,12617964804669790674951),(1518,138550545686580),(1519,129757875830948),(1520,12544348966810663952413),(1521,135255904018630),(1522,71939609680760917881831558),(1523,138004548583588),(1524,1139540462862368932),(1525,262470492037476332793527459884),(1526,124258304303237),(1527,136905708282069),(1528,9150589481488032718968),(1529,981897982156210240),(1530,93696104843578564000686087),(1531,1261048030589878294),(1532,869283249304879120),(1533,11437512784544503578655),(1534,9150553421901131186296),(1535,139102986444981),(1536,1139542110049312935),(1537,153933574184968),(1538,108203214755541699262603271),(1539,153934379614213),(1540,869298644079050780),(1541,1693419988130267219),(1542,3088665),(1543,36574359997418661516328968),(1544,139102986346669),(1545,9076838540037124710535),(1546,1013431976714739913),(1547,9335043399330074755220),(1548,1842020080779714564),(1549,12101532530700077023273),(1550,108312969494662),(1551,153936527171616),(1552,12101532540045925842961),(1553,74357461157846294518423702),(1554,139104060408027),(1555,15680200863405396246536),(1556,3837138962656105070600),(1557,810733704968315012),(1558,74356870862035935812698271),(1559,869294795519344656),(1560,11437512780695877238815),(1561,7637744768021773295756),(1562,4990064567660894311008860789604486),(1563,76471494859125663271723153),(1564,127008761110703),(1565,614085362838499057492575682680),(1566,886400735277397600362400391175),(1567,9335169515514481582200),(1568,869299194304913553),(1569,1040453574143418569),(1570,247718872374042632),(1571,12618104422856248672275),(1572,1017934476562047109),(1573,1261048029784490001),(1574,1139537713546461365),(1575,139104060145851),(1576,127006747828393),(1577,12618036865013211799574),(1578,139102516781244),(1579,9335047913926496157736),(1580,2287643984012358369288),(1581,1121517267924459668),(1582,8818611144054810575008),(1583,8228216242957416915008),(1584,76472380410938587771510889),(1585,102266461036706),(1586,8523395679381877997718),(1587,9297978721614351212598),(1588,108202698242201285109932073),(1589,7674633752568625479820),(1590,1396163716931960851),(1591,66195625320336024197562508),(1592,74357461319984127709347974),(1593,972891882211819653),(1594,127007553093807),(1595,7969952822025031950483),(1596,8191327264457543311495),(1597,76471679385107147873460367),(1598,2941209),(1599,139102449631420),(1600,7674633752569565028492),(1601,963857187447693335),(1602,139102986338472),(1603,11437445232199360462895),(1604,421967749342159459622661963987299036446724),(1605,7674638256168252850309),(1606,8302034751047723458720),(1607,8302007724501753921695),(1608,1035950524204638342),(1609,1139516821214732450),(1610,11437512784544503603231),(1611,138549740380200),(1612,13758922916),(1613,13960323248),(1614,139102986404013),(1615,131404995559591),(1616,4990042280206309504225034221305990),(1617,1531289302033203285),(1618,732948758678933967724783665156),(1619,16577495204),(1620,15168086189),(1621,15839584420),(1622,15237542081323005001750),(1623,15839584452),(1624,15503753325),(1625,9076770979996407218326),(1626,8302016732800721944648),(1627,1013430876733251732),(1628,2072739),(1629,12618036868861838041110),(1630,136905171460193),(1631,68009715161141307633746065),(1632,10810269458237556883522),(1633,1139514621720789020),(1634,4280068014048962846742),(1635,1035925232349929606),(1636,1139540463198052540),(1637,8302025743849005637833),(1638,1121520017173192864),(1639,1013431976379097248),(1640,136353804632183),(1641,1013431975707672733),(1642,1265563178176593975),(1643,129756332302505),(1644,3088695),(1645,1126035162276708530),(1646,16711876823),(1647,436895897662758934),(1648,9335065932723455115348),(1649,1396151622304178198),(1650,990910679573217413),(1651,959366236768223379),(1652,1693419988264484917),(1653,3468379732013882802207),(1654,1860038328989499447),(1655,153933708501014),(1656,252559716987521837668862312452),(1657,139103322153129),(1658,1535791248634716210),(1659,139102516682909),(1660,1531277205324726301),(1661,4464643554372395204630),(1662,35062243352573865502171165),(1663,93091568025196665124528169),(1664,1139534415213011140),(1665,8117540287063193264261),(1666,1013431976714756297),(1667,12544348983854101094485),(1668,999917878961578119),(1669,1121518367436087431),(1670,1396180759362314271),(1671,1013431976714305681),(1672,1139534415213011077),(1673,1071983720075550921),(1674,25300303880),(1675,127007888842916),(1676,136902150111284),(1677,68010268423848631332905102),(1678,153938137784337),(1679,1693419987324559413),(1680,16980435108),(1681,1062976520485282005),(1682,8523368657784919343254),(1683,139103388934313),(1684,1540295949854367775),(1685,8302034753247149400265),(1686,28412966787180675398361096),(1687,139102986444957),(1688,139103322153148),(1689,391848905400557597),(1690,8302034753246813757597),(1692,8302007727800557535380),(1693,12618577305764924923926),(1694,72241804197143181134528713),(1695,139103388999853),(1696,129757540229301),(1697,139104999981237),(1698,1017930077441392789),(1699,7121262956101197553687),(1701,1013427027637182621),(1702,153936527171606),(1704,169337474687012),(1705,1013430876733251744),(1706,16980344893),(1707,1387172460931538997),(1708,1022438075987951764),(1710,130855843766437),(1711,89464975227449398050234376),(1712,423386199433338912),(1713,1008926177124515936),(1715,153937466613789),(1716,7121298999746992775313),(1717,999917878961954963),(1718,16980246704),(1719,139103322054832),(1720,117277168079804643483648004),(1721,9335169515514951745656),(1722,139104060407987),(1723,86871887847441),(1724,4503229787095005882048728666259588),(1725,4353854987594887331871),(1727,1022421581635739802),(1728,1396163717401862197),(1729,188022327492639),(1730,1697907642758242340),(1731,153935319138323),(1732,1108016365720846375),(1733,1108016365720846471),(1734,1139534415614607388),(1735,153933708402696),(1736,1261024939570503688),(1737,29058318344),(1738,1261055729318944809),(1739,972891882211803207),(1741,8302025743848535761041),(1742,1860038328989442086),(1744,954875284611965077),(1745,1062973768954380456),(1746,12618104422856248451091),(1747,549705528586604144961552375943),(1748,9187491977934352736390),(1749,614086269680455737653612249247),(1750,139101711376572),(1751,262474118076930293647676858374),(1752,8117414157133615939717),(1753,8301899612812734611484),(1754,51177630859696522518938014278855467014),(1755,1139540463197888669),(1756,14905446626656480772125),(1757,1071986468787191953),(1758,153937466695687),(1759,869283249305419806),(1760,16980082781),(1761,7121262956101197283358),(1762,8302030241949530955840),(1763,4464634540574929838109),(1764,16980344869),(1765,860288145685758111),(1766,153934379532295),(1767,139101174407261),(1768,981897982155915292),(1769,1121520015763038241),(1770,869299743725289634),(1771,4665511347147453021144332090482857),(1773,153936527015943),(1774,123157382897716),(1775,9076653871010919268502),(1776,1013431976714690720),(1777,124825354434387696456892420),(1779,16980598980),(1780,16980345028),(1781,1076486768806142126),(1782,1108012517094187174),(1783,9150598491985956544632),(1784,74961702823805669243854968),(1785,9150598490336890331256),(1786,136904701550793),(1787,262470492295739760873408970758),(1788,1013430876934242449),(1789,130855843930257),(1792,1013431976714297489),(1793,71286747986513444844024435672711970838),(1794,770034372027307217043486949398),(1795,1013431976714281105),(1796,995412079304810628),(1797,8338883194402104443012),(1798,981897982156251268),(1799,23018520584),(1800,35062058885136427612823581),(1801,41210571074357361143712565876545994872),(1802,9334903780586948034588),(1803,105565196656692),(1804,35062243352584858873544721),(1805,119861063303365),(1806,153935990202376),(1807,9150657026134043983974),(1808,69521204585161854402232454),(1809,1544798997779505174),(1810,1265575820882534422),(1811,7822338331541218074789),(1813,9335065933273478979741),(1814,1121495274603675700),(1815,13758963876),(1816,292185889015685843631156420661),(1817,126456051982423),(1818,129755862343813),(1819,74959267587872811111186552),(1820,74961702832839809687953528),(1821,1261048032200409105),(1822,1540295949854367766),(1823,11437512780696078639145),(1824,1076480171736342663),(1825,270245117116547094),(1827,2535563671855448907461402672087084),(1829,8301989711202689261700),(1830,130855843791021),(1831,76473265944726119787167912),(1832,1013430876934611104),(1833,13960085677),(1834,58337607564905675761123487),(1835,136354475253880),(1837,129756131041456),(1838,9335169517714511872120),(1839,1139531116745236676),(1840,1071986468653228208),(1841,16980344996),(1842,1139524516520935581),(1843,69822218365786218780942486),(1844,4464382312055480516630),(1847,19608465959811118320421328829605527574),(1848,74357461319984127709347987),(1851,47834460315677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32125c0cb811b29 0xa7a69bc34f06a6 0x15845de429f90d2 0x34dc57c829f12b6) (w 0xa7e34d894f136e 0xc5c64286f51a81 0x2c9a434c69b1482 0x72c035865b0406)) (q (w 0x262c57f87370a82 0x24044b9829f0d36 0x2b626a0c8690bd6 0xfa41128a0b1a46) (w 0x268c0e5806b022e 0x17ac4808d41068a 0x1a6c4f3897310d2 0xfa602f8069053e))) (q (q (w 0x240469983511315 0x2d1c4d18e651a67 0x1a414f83e90696 0x1a43b3805f129e) (w 0x1a6c691886887d3 0x25cc3408a0b15b2 0x253c7328b469a47 0x268c14f8d331a46)) (q (w 0x1a402f8d230696 0x1d9c4f3429f87d2 0x17e034805f053e 0x177452086ed17dd) (w 0x67c572893c853f 0x10420cfc5dd1c36 0x204400983e98946 0x24f45528b5f0dee)))) (q (q (q (w 0x67e2ee8e1b033e 0x17e034829f00bd 0x1912034c58f15b1 0x106a14fc4fd0c32) (w 0x183469647678e46 0x10cc5774811877e 0x1ec40818a37146a 0x1c8c62c813b0436)) (q (w 0x304453d493d822e 0x1a4e306869294f7 0x27d43b3c6810ecd 0x3244f1855100d2) (w 0x27ec2a8882b133e 0x17c4f9896f0ee2 0xd4c4fd40698192 0x32402f89f30ee2))) (q (q (w 0x27cc5a680691057 0x106a034c05f0192 0x25bc4f186830e2a 0x2a6a20dc05f0192) (w 0x3384323425184a2 0x306c08284e705b6 0x21040f283d90272 0x22a4453891d0f76)) (q (w 0x1a43838bc31b8e 0x278c03586830e2a 0x2a9602f80c912de 0x16445528341130d) (w 0x27d421c841b133e 0x1a6c6db88fd04a2 0x1a44f189470aa2 0x106e064805f13f6))))) (q (q (q (q (w 0x106c552c7731365 0x106e064805f13f6 0x3384572c4fd09ed 0x251c34d886918fe) (w 0x2d1e02f80c900d2 0x6c403586931239 0xd9c1b487370c6e 0x208c13c843915fe)) (q (w 0xacc27184df13ea 0x1b5436582890d72 0x31fc2f28ce109fa 0x278c4a3869b10d2) (w 0x26cc20d806912de 0xa2602f80c9168e 0x13f46708c2513f1 0x1a6c174892b0daa))) (q (q (w 0xa2403480c90837 0x17c0648aa500be 0xc3c6c68dc88d27 0xf8a552c6d914ba) (w 0x10cc6558b4784a6 0x2a94629855d13ea 0x31fc553886506ee 0x338c53088151036)) (q (w 0x1c8c08b83531366 0xd2c4c3899f05e6 0xa2434989fb06a2 0x3243a289e300d2) (w 0x1dc44f9406980be 0x23f452389868513 0xd241d1839d133e 0x27ec4b78947051a)))) (q (q (q (w 0x1c7c03480c900be 0x27d41a789e08d27 0x1a414489fb0d26 0x2d3402f80c913e6) (w 0xa2602f80c913e6 0xa22349c37711f1 0x17c4f98b4d1056 0xb5c40f42898192)) (q (w 0x251c415c28d1ade 0xa2403480c900be 0x1bbc6a18afe948f 0x1dcc4fd83b50dda) (w 0x17c0648a471366 0x189a523c28900d2 0xed42c68ac70dde 0xb4c3b989fb1792))) (q (q (w 0x1a6c6b789b30d96 0x291c311850d0836 0x32402f80690512 0x1a61d1880280bf) (w 0xa2613582d90049 0x200e06782950049 0x1bd41d0839d1b45 0x291e34d8a41062e)) (q (w 0x155a16cc2d904f1 0x3852203c4070812 0x17fc3ab44099986 0x46408e45ff8846) (w 0x18460c4119927e 0xa260588288823b 0x155621985550f29 0x12123cac8350fc9)))))) (q (q (q (q (q (w 0x19842ac47e58846 0x104241aca35155e 0x19f44c24aa5801a 0x10e45a44aaf931a) (w 0x181e3038966958f 0x2fa25a4c02f0431 0x45c6714b4d882a 0x304626e80d09793)) (q (w 0x3166245804b0901 0x32095c12b067d 0x311a661c4fb0a0a 0xca43344c478a42) (w 0x6c2194cab9126e 0x6e409d466989ba 0x228e1e988a299c7 0x1962095c23b0255))) (q (q (w 0x212a691c217085e 0x34b6009800d002e 0x34ce291857b0add 0x26ea0a9c72f02a5) (w 0x28343ba8d418692 0x345439a415382a6 0x6cc63d8c409a2b 0x2494470861707b2)) (q (w 0x36dc48281b90392 0x4e40db81050d36 0x1ac45487bb027a 0xd1c4c789771786) (w 0x23864ab89eb0682 0x333c5d486111a59 0x1d6a492c5811746 0x34b4350895787fa)))) (q (q (q (w 0x31ee30a86310c22 0x212c696844518e5 0x18f46b585d10bc2 0x16044928c7b18f2) (w 0x26ec50688e10a1a 0x1dac3b98771143e 0x54e0a98a1b0e22 0x2f8a470c12f197d)) (q (w 0x7ac32049258d72 0x17442f08d2c98f7 0x350e70d85469a5b 0x54e4d381531405) (w 0x20026a4caeb0a6d 0x12bc0424801843a 0x27f43a189ee895f 0x1b942ab4d4f9426))) (q (q (w 0x8f2265c4cb0992 0x356e339867100ae 0x359637686f31769 0x172c1888ad50e95) (w 0x343256ac3890e16 0x2acc7014d0d8e3a 0x33d45f04d7d8f72 0x10645584be18e12)) (q (w 0x17445214ab1840e 0x36660878cfa99eb 0x34526cfc05f13e1 0x8043804dc78392) (w 0xd1c4b14dc983fe 0x6e43888d1500d6 0x37664c2891111e2 0x308e6ea8c2304f1))))) (q (q (q (q (w 0x379635183a10eb5 0x278a6fec6831a29 0x2b926ffc8db00ce 0x120a572cbbd0d36) (w 0x11142b7448389b2 0x344407d8a789c07 0x128a53cc5230af6 0xe8c0f5833511c6)) (q (w 0x15ec6808a790bba 0xcd600a894b128e 0x2d2253cc6151bc1 0x130c3ad8be90742) (w 0x2d2628184210d4e 0x16045a48ccb13f1 0x15bc37b8ae49693 0x2d246708615088a))) (q (q (w 0x2b963978cf50b02 0x236c48e83d9197d 0x6dc0e481b9020a 0x36346708d150272) (w 0x1c1c39a88a90f76 0x1c1c0db8d149693 0x301461189f497d3 0x1b9c09c8adf020a)) (q (w 0xe8440f8693053a 0x1d6c39f88fd06ee 0x1a9c3a98d751b6e 0x2d245f48a7913f2) (w 0x227c3dd87991572 0x1a0c03587351152 0x1c1c3888ae513c6 0x261c4b789c719ea)))) (q (q (q (w 0xd244fd46938e5e 0xc9c0a989f10d26 0x33d402f8341066a 0xcd42ee8a46866b) (w 0xcd420d8cf3066b 0x106e26d86d0866b 0x279450084730519 0x1c4439a8bc30cfe)) (q (w 0x25c44a587b9114e 0x1a4e06489890e1a 0x368a4e3c2ed1ad9 0xb8253cc6550522) (w 0x271a572c3fb189e 0x237403589e50a1e 0xd04349813d00ca 0xd1c4b88349140e))) (q (q (w 0x271a349c3350192 0x23fc0e488dd0a26 0x1a4c19a80c91b6e 0xd2449346938d36) (w 0x37524e3c3d9037e 0x2d261eb881f193a 0x2fa630a85811c05 0x264c101870d1671)) (q (w 0x1d5437a83410cb2 0x16dc4e284150d52 0x1ecc5538a7f1692 0xcd44e38349027a) (w 0x1941eb881f1baa 0x2a54163821e938f 0xdec4f684171bee 0x147428d831117d2))))))) (q (q (q (q (q (q (w 0x16fc29b86e90a2e 0x1edc5538a7f0fd6 0x72409e89c50f66 0x179472e8907098a) (w 0x1c3403289db0b6e 0x2a9c3868264843f 0x14e420a82aa84cb 0x2a9c38682650dd2)) (q (w 0xd044c9821f14fe 0x54c349872f0692 0x99619a83270192 0x1d5c26b882f0ec1) (w 0x185c1d186430366 0x7240828927120e 0x4f409c81b7037e 0x264c10f82650f66))) (q (q (w 0xcd406481530682 0x271c032872f064e 0x87e349834911ca 0xfcc3b082b90da1) (w 0x1d6c5728753103e 0x18542b488ab0d4e 0x37cc0f686430c8e 0xd244ae821f19ea)) (q (w 0x230c3bf42658d26 0x29fc29b851b0fee 0x4f44e287b3082e 0x238215cc06b0e1a) (w 0xae40dc892707b2 0x1854322858113da 0x179472e8907098a 0xd044c982650b6e)))) (q (q (q (w 0x188c10f81ed1be6 0x54c67a83e50e8a 0x276c19383350192 0x25e4349834912ba) (w 0x104210fc349068e 0x2fa463c8d6b18e6 0x1cbc2c084f9088a 0xd0454d42658c2a)) (q (w 0x9944f68681142e 0xcd42988a471cba 0xd1c4bc821f12ba 0x190a10fc6930692) (w 0x33bc46342b98c2e 0x1eec67d8d77118a 0x25b226bc7351152 0x1dfe68a8b651736))) (q (q (w 0xd0434d8e4f0eb5 0x32fc46747f7868e 0x7941ec812f0392 0x1a0c0358dd91a2a) (w 0x2b144c288f10e22 0x87c382869312c6 0xd1c1a087f70bca 0x302c29b48c3866a)) (q (w 0x1fa43f58a7f114a 0xb8446248a58e0a 0x372418281b9037e 0xf43b0833f0246) (w 0x345409c824f0436 0x1cd445487bb064e 0xbb45cd47618586 0x23e41bb84010ec2))))) (q (q (q (q (w 0x14dc37485170a3a 0x361453f8207135e 0x1c1438887351142 0xe141044761914a) (w 0x146c42388f90fb6 0x14dc20c84170dd2 0x22846c28a7f0a6a 0x131438887db8e6a)) (q (w 0x2134477896d12d2 0x6e448d48a58e0a 0x1eec09c806b11f6 0x231639a8cfb1152) (w 0x1c14082812f0e22 0x13fc608857891c3 0x1ac1fb8b770c2a 0x145c68a877f00b2))) (q (q (w 0x1cd44508a7f0a6e 0x1cbc47087610e22 0x54c2f088c3114a 0x1c143498cf5064e) (w 0xd1c3fb85e50b6e 0x271e19a821f0192 0x30143548bdf1245 0xc9c48681231baa)) (q (w 0x13146fb4a9b87b2 0x6e4086840b1ba2 0x1b9428d89c71536 0x14d429b80d9082a) (w 0x2ae41018207135e 0x228444f8d8514fe 0xf643888735118a 0x188c45288e10ec2)))) (q (q (q (w 0x1cbc193815319ea 0x16dc10f87050d26 0xd1c3fb85e50bc2 0x102e46183350192) (w 0x94665c82511299 0x6dc0f687110efd 0xd1c29882510816 0x87e19a821f0e0a)) (q (w 0x9462c086151919 0x21a19ac0651b21 0x5c006840d106e 0x18fa205c5810026) (w 0x32e4132840b0bc2 0x1a4c10f876199ea 0x281406489f8843f 0x1dfe66c8b028d27))) (q (q (w 0x1fde268801308b1 0x100a452c50713a5 0x79466744038c2a 0x185c09948c38c2e) (w 0x23862c08086918b 0x271e67a8837081a 0x2a6e3828707130d 0x4c30a8d090911)) (q (w 0x33d441b89c706da 0x79409949c78b02 0x4425182510aee 0x271e67a821f138e) (w 0x1604281804702e9 0x1bb44ea4175889a 0x5d4353875313ab 0x5d62c085e1089a)))))) (q (q (q (q (q (w 0x2d5c5198281014d 0x205440d8aa70f9e 0x305c44b82f31a1a 0x640fd810f079a) (w 0x212c43889191132 0x3f40ba849910fe 0x7940f681eb0bea 0x14cc5d185030c7a)) (q (w 0x2e44e384a50bc2 0x3400cc581043e 0x1c09940a7802e 0x11363b68a2282eb) (w 0x4a4206484b80be 0x1c945f148998262 0x386c2ed85469233 0x33fa572cb77138f))) (q (q (w 0x844cd4b39870e 0x4f429a85370076 0x3dc54f4b49826e 0x103c208856e953f) (w 0x2f7e2c18ad896cb 0x2f8e4d080c9133d 0x2892605c76d13e5 0xec228fc51f0c0a)) (q (w 0x297462943b185e6 0x1ecc3d88aa7146a 0x80433b45fb8bf6 0x1cac2258a5d83fa) (w 0x17c4c44c119296 0x24e400c8960982f 0x1dc43b9876b129e 0x3332611c00b002a)))) (q (q (q (w 0x444aa4c4f836e 0x19624aac20103fa 0x7ec5e94c798d4e 0x147429b4bd38402) (w 0x327633f8734991b 0x332e10081fb15cd 0x80610081fb16f9 0x23225becc1112a5)) (q (w 0x7945d34b7596ea 0x333e25986409823 0x1844670c5cf0c81 0x2a7e2ef8a9e99df) (w 0x128a58fcb1f08ad 0xcfa67fc5db0b9e 0x3446397812f07b2 0x24626b5c12f08d9))) (q (q (w 0x15fc2a54d6d8d5e 0x36362bd85469aef 0x5826dbc5df0a8d 0x18440b04dc98c2a) (w 0x3243848a2282c3 0x380e02f8a229bb3 0x28ca6cdc5131b35 0x2b5a5bac51916ea)) (q (w 0xe245f04e1581f2 0x38a6228892497c3 0x9ac14382930495 0x2c9e0e58b26850f) (w 0x2e02722c2250a7d 0x108c4764b8185e6 0x393e5a9813a9c93 0x35da724ce4915ad))))) (q (q (q (q (w 0x136470d4d778a46 0x148c52785750b46 0x137c2b745758e56 0x15c2527c72b0ce2) (w 0x1e8a72cc4db09be 0x1ac68a47a380d6 0x304e6098c709ccb 0x39ae2f485d70019)) (q (w 0x2e4e39584511725 0x22b2736c5db1ca1 0xe241864e738c9a 0x31de2938c769ceb) (w 0x1b4a35bc7990d6d 0x1adc4544be597ca 0x20c626688308d6f 0x64273cc6830d29))) (q (q (w 0x10720c4c189075e 0x389c65743af894e 0x1c341e4441d9a42 0x1d7e308875e8793) (w 0x21a713c61b1c35 0x175c2a44e7b8896 0x1b8c37488b29cfb 0x1ac25687809cff)) (q (w 0x5cc29a80d900b6 0x2acc09b8c07027a 0x31fa02dc7b90f92 0x1a9472d40d9851a) (w 0x301e2838c9a8d4b 0x396e24b849f0be1 0x20de41b84450019 0x28d46ce8baf0ab1)))) (q (q (q (w 0x10a469c4baf822e 0x3a0602f89949a73 0x272205fc2bf017d 0x50c4c24e8380d6) (w 0x3202742c995182e 0x142c2e64e878a16 0x3a2613886c08b9b 0x1ea2716c7751c59)) (q (w 0x26545998cf9082a 0x38b44b18e8500d6 0x1ac59947a9839a 0x2cce7428e2d12c6) (w 0x1b5468c84d51d11 0x1fac16187a30d9a 0x4f410187b71852 0x33e420a8c7f0cb6))) (q (q (w 0x19743408a5f1666 0x1ac22f89950f52 0x73471689631d0a 0x3ea3d4c8f10a62) (w 0x15fc1e84a5f800e 0x26244ca87a9130e 0x3623d4ce2d1d02 0x26543d483a31262)) (q (w 0x385c7408989164a 0x2b1472889d281b3 0x22923d4ccf51752 0x305c4ca48a589fa) (w 0x385e0dc8c449667 0x3644c58a871665 0x2b5c5918a1c81b3 0x1da44c386af15ce)))))))) (q (q (q (q (q (q (q (w 0x207443288c11452 0xf343068b711036 0x2f644c84a1d822e 0x287448881e5199a) (w 0x346406c873b0a1a 0xed437886ef0b1a 0x1d9c4c282250e32 0x26244c689631a32)) (q (w 0x2f724c6c353150e 0x264c2a88991982e 0xb5c3604a1d931a 0x1db406c4b338d96) (w 0x17f43848cc49c5b 0x3a161cf84009d03 0x3462744c0e91025 0x2ccc36a4e8b822e))) (q (q (w 0x389e30e8e269667 0x2c7a716ce2d1325 0x193448c867300ae 0x2caa746c725076a) (w 0x15e338867300ae 0xd4c68c8d9512c5 0x1eec56c858d130a 0x261c38d8a2910ce)) (q (w 0x264c4c6872517de 0x264c7458e2d1316 0x262c5ef898c9657 0x7d2745c9931c5a) (w 0xc646ca4e8f81d2 0x2952748c8f1171a 0x632749cd950632 0x1aec361839f14f2)))) (q (q (q (w 0x3a4c2db8e8d0c86 0xd244b18e911d1e 0x1c2432683531a32 0x33345f78985130e) (w 0x17d4306891103ca 0x1c9474589891656 0x1d14716898b131a 0x2626498899301b2)) (q (w 0x377a4c6c5051935 0x324a53cc72f07a6 0x274a595c2d7103e 0x16b43804c93938e) (w 0x38606e80e10ae6 0x169c2ba80e50e01 0x148c07085490a96 0x38a2070c64d0e56))) (q (q (w 0x1a7465740e58e56 0x15e22bace1b0ae7 0x2fa2d3c12f0e5e 0x1743c340bf89c6) (w 0x18e43d445ad80c6 0x305c3b8898b0c6a 0x1a6c20e89628c73 0x377e4c28aaf0d06)) (q (w 0x38a609781dd035d 0x25fa31cc63917b9 0x3644c4c9890ede 0x3a2e31c89931c5b) (w 0x1c9c2bf85230add 0x3a4640f828c9d1f 0x262a534cd6f14d1 0x1df44c94e9599ea))))) (q (q (q (q (w 0x225a74bc74501b2 0x15dc0f78d09024e 0x20dc4e9848909be 0x225e2c0850d1262) (w 0x3a5c4c58be91589 0x19e437d86ef182e 0x24c4595897f0d36 0x1a6c33c86f51482)) (q (w 0x178444b86ca9d2f 0x3a542c087a90bca 0x264c31c8c171316 0x29043be874501b2) (w 0x38d41758c630e7e 0x24c4595897f1d2e 0x1d1406c89930d36 0x3644c98a690c73))) (q (q (w 0x3a2c61247a98e8a 0x263436a811b13a6 0x18e43d4897f1d22 0x200a31cc9310d36) (w 0x1ea616a81e10162 0x18f2401c2ed1ad1 0x76c6b54897914a 0xa5614a80a09263)) (q (w 0x1f92534c4551a49 0x36ea3f2c0710892 0x1dac4c44c1785da 0x2f724c4c639132a) (w 0xbb406946398c72 0x318e3988e2c984b 0x342c32580dd081d 0x1dc44c9464b9d1e)))) (q (q (q (w 0x37744c94d0b98c6 0x324c6b4cc631a4b 0x324e24d84970a46 0x274a52fc00f14bd) (w 0x225a4e9c6110c2a 0x225e3b589950bba 0x1dac44b8cf51329 0x324c685898b13a6)) (q (w 0x349244bcc631326 0x225e44b857f0af6 0x15fc672864b18b5 0x2bac58b464b8a46) (w 0x29fc43c87991317 0x19346934aeb90e6 0xc425d84309927 0x12ee26384ca8063))) (q (q (w 0x53c19f882f0355 0x312c46744c7860a 0x233e3098aca8997 0x236215808d0985) (w 0x41e083810d0f0d 0x18bc37884491c29 0x12ac3c0442b876a 0x7da685c5390a6e)) (q (w 0x32a2692c72d089e 0x14b45744d278c9a 0x11f461c8acb04f2 0x1e42574c72d12c2) (w 0x1a745744791867a 0x34945f6887b05fe 0xcfa574cd270c9a 0x1cb411b8747057a)))))) (q (q (q (q (q (w 0x5c5ec84569ad7 0x193445684db1b77 0x3856296852b001e 0x10c4716c47d002d) (w 0xc7432b86550972 0x24326872d0b62 0x14b429585270dee 0xce470a86728a5b)) (q (w 0x14b6326872d0a5a 0xcfc26d81291b75 0x1d0400788ad0ce6 0xbfc296870106de) (w 0x38b26ddc72d0c9a 0x351432b86550972 0x36ec3c880f10642 0x14b438088130e82))) (q (q (w 0x3c617f864d0e5a 0x193411b8ca904f1 0x2ec225cc0f1002a 0x3746b582790642) (w 0x1934078801505fe 0x195414b832481bb 0x37430582978426 0x1cb400a80f10972)) (q (w 0x288a06ec2ff0c9a 0x14bc5eb40f1849a 0x1a7c24f832504f2 0x2fb432a84571a8a) (w 0x194a25cc007042e 0x1a6c5ea87571c12 0x22b402a8d6b1046 0xbfc3968d250476)))) (q (q (q (w 0x21f2296c64d1a7e 0x37429688710192 0x182e0fd8d208a5b 0x26da3c8c76b13b9) (w 0x9325d8c76f0eda 0x2f5e1a08e570e8a 0x22b269fc60b12c1 0x8dc3a386bf08ae)) (q (w 0x2fb46a283251046 0x19342968007042e 0x34fc078852d85fe 0x103a5ebc34117ae) (w 0x1d1c0fe823b0972 0x193439686730ce2 0x103225cc0dd05fe 0x195c01a8d451a4a))) (q (q (w 0xbfc3268213052e 0x1b0c31e429781ba 0x169424d84310ca6 0xdbc380852f0b56) (w 0xd1419f859117ae 0x349411d88ad00aa 0x37417f864d0e5a 0xd143c847478972)) (q (w 0x3743a38dbb90f6 0x14b614b82790a5a 0x342d585a50c79 0xdac35c86c30e02) (w 0x10b41928bd70b22 0x195c32a8d45068a 0x9e4296821717da 0x12e417f864d0e5a))))) (q (q (q (q (w 0x2fb422b452d852e 0x35ac4568055081e 0x193429682370d7e 0x12e625c80dd05fe) (w 0x34fc1a2876b12b9 0x255225cc4b90a5b 0x2c7400945ab9996 0xdbc38085251c36)) (q (w 0x19bc22b8055067e 0x30e4654827905fe 0x1cb425c85ab0c9a 0x1e4443d40558d72) (w 0x1d1e11d82170cdf 0x22b632b85650819 0x22b434d83450e8d 0x37402a86770476))) (q (q (w 0x1cb425c85ab0c9a 0x8ec4568c1d0ca6 0x37432680550cee 0x15639684b90b56) (w 0x8ec20782171159 0x37432686730ce2 0x8ee39684b90b56 0x12042c3876d1125)) (q (w 0x194c34d86c315d2 0x34945f68423081e 0x12e42d5823b00aa 0x15606e864d0e5a) (w 0x85c1098bd51b75 0x148c38080dd115a 0x1cb432682ff00aa 0x11540fb423b8a5a)))) (q (q (q (w 0x1ae400641f78e5a 0x36ea25cc40d085a 0x195c32982170d36 0xa5c13c8b430972) (w 0x19dc3388a5d046e 0x8ec06e82ff0e5a 0x12e6326805503ee 0x10b40068b431715)) (q (w 0xa5c20782170cae 0x8ec06e82ff0e5a 0x12e4228864d03ee 0x8045e340dd80aa) (w 0x112c06e800b03f6 0x1540fb823b0972 0x10b463c40558c9a 0xc9206ec217001a))) (q (q (w 0x4aa11dc213074e 0x3244b8412b8e5a 0x84c17e429792de 0x12e670d865285fb) (w 0x281a296c51917c1 0x297a2d5c9fb0192 0x14942a585470bae 0x173c2ed884c8e8f)) (q (w 0x110c3ca822c915b 0x100e0f684028887 0x1a6c657831f1a41 0x22a43dd8a3e863f) (w 0xcbc11683308f2b 0x173c2ed88aa94bb 0x45c518832a95d3 0xadc11e4a318a32))))))) (q (q (q (q (q (q (w 0x40c272872d009e 0x53c0d844e58ce2 0x2e2e3828dd8963b 0x12ba57cc5dd15f1) (w 0x78c65f4285850a 0x2f1e2ed8d2a895f 0x2a225eac7231b49 0x14a40b04a898b0e)) (q (w 0x2f5e2c48db682c3 0x39ea317c58b0c5d 0x1cbc6164c798b02 0x256e65c895a985b) (w 0x32725fac72317e9 0x1c2c59c4c9d8e26 0x9be376826e9673 0x2b1a527c451149d))) (q (q (w 0xf647144ac78d02 0x110e0208442997f 0x102a236c1db08d9 0x1c7c25d440b8946) (w 0x107634d841c8977 0x24fa3d1c6810f45 0x101c08c493f880e 0xca639083288233)) (q (w 0x33ea203c7051a29 0x154c2aa4d2b8e0a 0x27bc33e8a188aa7 0x267433e89a48aab) (w 0x91c26684429a7f 0x21845d088c912d6 0x45c28c80030f66 0x6241478190848f)))) (q (q (q (w 0xd3412644438b32 0x3245ee4d6b8192 0x1d941238d9c9b4b 0x2a445678807154e) (w 0x36945e08247822e 0x932567c65d0192 0x3245e04db7868e 0x47028a5c9b77)) (q (w 0xa043b58209143e 0x1c5408b819905e6 0x2f043988b8b0192 0x32405c8da5159e) (w 0x22243ef888b0fb2 0x117c00182410d0a 0x3246db8d6b0cba 0x29945e58b0a8003))) (q (q (w 0x154431185f50c1a 0x14645c580c90a62 0x9246a884008503 0x4145168139036e) (w 0x9e46ea8305067e 0x1054329869f0d8a 0x155c43387bb0a72 0x2e2c5538a7f0502)) (q (w 0x26544bd89610a32 0xb8c72942498192 0x155c08281411cce 0x258412488610aba) (w 0x10cc12687730ed6 0x15443988e730ce6 0x143428c80c90e2a 0xc61c80550002))))) (q (q (q (q (w 0x24a20a0c64d0e5a 0x4e44848111098e 0x1cb41ff80651806 0x1ecc19e80c911ce) (w 0x1e2124c1fd1baa 0x1054242865b0052 0x20cc1248a7f0a72 0x1b5464f82e305da)) (q (w 0x1cc45c5824d0d96 0x11f4692850d0a32 0x5040fe864d0e5a 0x926064800112f6) (w 0x24a2140c0c90499 0x1a163118a651b56 0x1d041cf81551145 0xddc58a830c8fb3))) (q (q (w 0x1054553874106ea 0x1f7e53f85190a72 0x1f7c0ad8e771251 0xa046ea87d91212) (w 0x1544ca87311716 0x11f4064869d1596 0x1a7c13c83050e5a 0x7f43268c390492)) (q (w 0x169458642818282 0x1f644848d670d0a 0xa043d9824d0ee6 0x1a7c56582790e82) (w 0x14c42a882490d3a 0x11f461c87310192 0x5040fe864d0e5a 0x91419841418ed6)))) (q (q (q (w 0x1c5408b82471c0a 0xbcc3988b8b0006 0x25ec50f89ab132a 0x197422f80c90ed6) (w 0x9160a080b90002 0x91e35782ed1765 0x22fc19a876911ce 0x1b8c67688650f62)) (q (w 0x292c1e689c112d6 0x32438a87730c1a 0xe6c1444249822e 0xbb4620898d071a) (w 0x186422384e48503 0x15ca144c50d0d72 0x78c15a44e58842 0x21ec03c823d02b2))) (q (q (w 0x184c08184850092 0xa0416b80bc856b 0x7943f881b11766 0x113c20780f102b2) (w 0x25842868731056a 0xa242728acb0c26 0x32a45f682491252 0x5044d582450c9a)) (q (w 0x3c6064800112f6 0x113c207866d16e5 0x14dc18c8ba08503 0x14643988b8b0b6e) (w 0xad43b98684856b 0x1d04140848500b2 0x3c435d82790602 0x143439885310aa2)))))) (q (q (q (q (q (w 0xa242728acb12c2 0x32a45f682491252 0x5044d582450c9a 0x3c6064800112f6) (w 0x16423f82b50c79 0x384448442818a1a 0x1544321868503be 0x24a43098b8b0a62)) (q (w 0x299461243198192 0x19470888e71382 0x174c15a89090142 0x2e2c31182810632) (w 0x24a4309850d0e62 0x2b2c07884150192 0x26ac12489290512 0x50400080c912f6))) (q (q (w 0x13943268bed1952 0x356a000c76b048a 0x28636786730562 0x23aa078ce7f17c1) (w 0x25ea0a0c5d30c26 0x9244ca824d069a 0x916064876b112a 0x381419787651989)) (q (w 0x287434282f30b6e 0x15441268773069a 0x1cc45c585310e2a 0x25ec1228a1f022e) (w 0xc0008a190cfe 0x2e46dd876b0192 0xa062e98d348493 0x1dcc06483471381)))) (q (q (q (w 0xa2650c867f12f6 0x400180c90ed6 0x414442498492 0x2b2a144c0c90006) (w 0xba469a898d0c32 0x16dc1228929049a 0x14643988b8b0a6e 0x19fc4bd82490a1a)) (q (w 0x26ac00180011432 0xcc2158c0c90512 0x45c46482f30cc2 0x28d4126834d132a) (w 0xac442e8853103a 0x19fc4bd85190e2a 0x26ac00180011432 0x190a158c0c90512))) (q (q (w 0x2b2c2f984df14ca 0xba44c68bb3048a 0x14c4311824d0ee6 0x19fc4bd82490a1a) (w 0x26ac00180011432 0x1dac15880c90512 0x38142ca832e8003 0x66608b82f30332)) (q (w 0x382a122c7791361 0x9263268c51041e 0x3245e080c91b6d 0x299417481988513) (w 0x1dac50f8773049a 0x32438a8623112a 0xc9c05c87311716 0x14c41248bdd0512))))) (q (q (q (q (w 0x92600380010192 0xa264f7868312f5 0x32400082490ed6 0x1c540cc42498006) (w 0x225453287311716 0x9341a682e9132a 0xa2445889ab0ee6 0x19343b58a1f13be)) (q (w 0x3242a886230492 0x15520ccc0010006 0x40cc82498ed6 0x102a001c0030192) (w 0x31e407284c10842 0x1746c3878e8333 0x26d2158c13d00c6 0xad64df89b30006))) (q (q (w 0xc6638583890621 0xd7e1b0835f065d 0xd86395864d1505 0x1a6c205cbe71779) (w 0x113e07788428843 0x85c107816b0141 0x32ac326872b0ce2 0x146458c40a1995e)) (q (w 0x156c2668bea82d7 0x28dc51a88c91b02 0x20c223fc1170e46 0x156c2e385bb044a) (w 0x14dc5fa83311192 0x1ec453f8a37146a 0x45c39185190f66 0x27a2242c2f30e12)))) (q (q (q (w 0x86c112843307c6 0x28dc51a83311192 0x45c17987230a32 0x90c7028c6c8983) (w 0x201c4298a911a16 0x36f409c80610982 0x14644e189eb090a 0x27bc38481170e46)) (q (w 0x20c42ad44c18192 0x198608b87231192 0x4e2336c76f1361 0xd3c4c2406180c2) (w 0x25b400189ed0982 0x333c5d346859362 0x144c63546cf8c2e 0x20c60f989b88fbf))) (q (q (w 0x2a1c421c05f1401 0x222e30a89829113 0x38c2b7850308b1 0x1bdc37684970c7a) (w 0x141c6f08b0688b3 0x17943218a430bca 0x22243b98a169147 0x20c2458c1eb1372)) (q (w 0x18543088b070ee6 0x222450b88b11146 0x4c448b48319086 0x228e02f897a9113) (w 0x24a2458c61319c1 0x2f246868a090c2e 0x25ae286862e91d7 0x25ac648804b0e85))))))))) (q (q (q (q (q (q (q (q (w 0x260e2c48ad90aa2 0x28644c18cbb13dd 0x28a44fe858915b2 0x21942fa871d022e) (w 0xf941268a231036 0x27ba475c99511d6 0x38945604983876a 0x27ae56c8a189387)) (q (w 0x287628c8a7518a5 0x28d45d785531191 0x29763868e04945b 0x1f4253ac06711cd) (w 0x2e2448489290bbe 0x96c57347d18bf6 0x1f444f78d4f1507 0x23ac5e4881b10ca))) (q (q (w 0x2fbc56c86ef1432 0xd4c4e089fd0b12 0x282408b8351132a 0x188c1a589ab150e) (w 0x206c5e447d192f6 0x1c8c3e8870d1afa 0x26ac5438a09022e 0xd441a589c1132a)) (q (w 0x277c50f897b06a6 0x33b43d88d948fa3 0x23ae3e885f5077e 0x1902567c1cb1211) (w 0x1d9c4f54b158bbe 0x8e41f04b738fa2 0x31c460983e3015e 0x6dc0e9843311ce)))) (q (q (q (w 0x1ee4432813b1192 0x1c9408b83e5064e 0x6dc6d343e18c9a 0x219c3dd813b1bda) (w 0x10cc26d88c908ae 0xcac10d83e30ce6 0x154432683e11036 0x45c1df83e5064e)) (q (w 0x286440889290e4a 0x27f43b3806b0a32 0x1f441208b730b12 0x2b2a1f0c8eb08be) (w 0x2822408c5cf0bb6 0x2b2a475c3e1164a 0x2a2421588090b9e 0x2584576850d0de2))) (q (q (w 0x23ac4f783550b12 0x1f44120832707ca 0x17d4627813a8857 0x21942448a2900b2) (w 0x28c440d84330f72 0xefc11281170656 0x143450c8a090e3a 0x1f442c68ad9150e)) (q (w 0x2822215c42b13fa 0x27bc1f088eb950e 0x1d9c47543e18856 0xd3c06c442b8fa2) (w 0x260e215898291d7 0x270419882f311d5 0x1f44112872107c2 0x108c01388d69463))))) (q (q (q (q (w 0x27bc4fe8d4f15ae 0x28c41a7899514ba 0x28244c186ef0de2 0x188c4ef8a1f150e) (w 0xf844e087d10482 0x10ac4f7858d0e42 0x1d7c57a8c109307 0x43c50489290e4e)) (q (w 0x16344c18105022e 0xf844e0842b13de 0x10ac5988a188857 0x27ae21589ea9307) (w 0x38143d8864d1459 0x287c179870d1a9a 0x45c391872513be 0x28244fe88eb0a32))) (q (q (w 0x27bc4f585830b12 0x27042158a191306 0x3621f0c7d107c2 0x10ae1f089ab068a) (w 0x14646298a451a99 0x16742648df69307 0x20fc29c8a251836 0x1ec43db8a7f146a)) (q (w 0x10e434085190f66 0x14645b08ac68993 0x28b63048df693d7 0x28d452a8a250b2e) (w 0x146441e883b14fe 0x29fc2468a548b2f 0x1c3428c855710c2 0x28b2246c4390e3e)))) (q (q (q (w 0x306c24686058c0a 0x42c21c86810b2e 0x27ac20b8983022a 0x27041f381cb0e1a) (w 0x3064428886f0692 0x132409e89eb0832 0x28644c1810b022a 0x26ac31189df143e)) (q (w 0x28243e8806b07c2 0x16244fe870d0b06 0x2b2c34e83c0891b 0x1f4412085130282) (w 0x10ac246864d0616 0xcf423644c993de 0x1ca435c8b230ce6 0x24a426484ff0c32))) (q (q (w 0x72c0e088e71212 0xf844d5896103a6 0x27bc215848d0c9a 0x165e5b789aa8993) (w 0x77c47b85b302c9 0x63c22180e91026 0xbc448483770066 0xc4c593830d0432)) (q (w 0x32bc10185990526 0x295420a85b716da 0x1ecc5538a7f0a72 0x165c1f284c9027a) (w 0x1ca4120848d0c9a 0x27bc03583e11356 0x160c50485190fa2 0x27f4215870d0616)))))) (q (q (q (q (q (w 0x26ac39487370b12 0x1ebc5cf416587c2 0x26ac39483b48857 0x16d20b2c16507c2) (w 0x20221f0c1510ba6 0x24a2221c5250b9e 0x754473448d879a 0x5940018a228993)) (q (w 0x284c3b88a228b67 0x89473747d18b66 0x20ee386871f022e 0x20f62d987751425) (w 0x1e6409c82431521 0x28a44ac88670f76 0xbcc3918519022e 0x16cc2fe8a128487))) (q (q (w 0x21464bd89950486 0xd3c437c7751381 0x1f4442885b31426 0x25663868b1890a3) (w 0x1f4442883491355 0xde241ec83d1382 0xde60eb870d0a32 0x287c1bc834b1355)) (q (w 0x1f442d98a1313be 0xd4c4e04379907a 0xde641e87d106f2 0xde43e8835101b1) (w 0x1b6465640d9907a 0x156c36c87348b67 0xb023e8ca35114e 0x14611c810300a2)))) (q (q (q (w 0x284a11cc4bf019d 0x28240cc84bf8ee2 0xa2428684be907b 0x161c1fa8aca897f) (w 0x12fc3b88a130886 0x3644fe842309ca 0x25ec33f8a190512 0xa2433f8a19107a)) (q (w 0x14746fb428992f6 0xfd629a85370a36 0x47609b811d0279 0x1c8c51b8a3515dd) (w 0x20f612e8bce897f 0x2e7a16cc2e505b1 0x20f625b84bd107a 0x1bec476802915cd))) (q (q (w 0x3a4073870090a3 0x3a63418c1a81cf 0x2ca2380c1e51aa5 0xc7c18b4a2d811e) (w 0x1dcc4c94a3188e6 0x29564bf8a4598c6 0x1ba52ec0310535 0x1562037c2ed0a22)) (q (w 0x87c5ee4a898222 0x29144bf8c631326 0x25fe63189931bba 0x2442238c06308e1) (w 0x6dc0f28d2b021e 0x35a452a87170c86 0x25fc4be8c631326 0x305c26588f0948b))))) (q (q (q (q (w 0x1da435081f30d5e 0x2fec3b586e3132a 0x274c48883cd021e 0x22dc52285f50c2e) (w 0x22a444f881d0f76 0x1c5c44b898716ba 0x25fc4be8a551ad2 0x264c4c88c631326)) (q (w 0x290c5ee44cb98c6 0x35a44c284cb114a 0x264c31c8c631326 0x26444c944cb98c6) (w 0x10745ee463998c6 0xba46038639112e 0x2614557868312c6 0x318c4c98d6914aa))) (q (q (w 0x376a265c9890996 0x1b8e1fa86398226 0x22a445087bb14fe 0x17842628ddf0e6a) (w 0x35a438b898f158a 0x132c2db897f12fa 0x2a6c4c38989130a 0x264c5ee8c631326)) (q (w 0x17745ee489798c6 0x318c4c984cb112e 0x6fc60744cb9ad2 0x13744de489780ce) (w 0x23c63a08374914b 0x1d52488c76b1411 0x1dc44ff496389ee 0x25fe3b989b492fb)))) (q (q (q (w 0x132a4c2ccf51409 0x336464e438d871a 0x1dfc68f498796d6 0x301c2b089848eff) (w 0x252c1c888330d36 0x11cc4158bb88ac3 0x228439a856112e2 0x252c1bb81c7154e)) (q (w 0x87c4d087070616 0x2804112877e8ac3 0x279418f83b70d06 0x20ac18b8cc90802) (w 0x26844a5869b1656 0x26164b88561043e 0x2ef24c4c561062d 0x17442f0869312b6))) (q (q (w 0x33cc4c285611312 0xe746984561930a 0x1b4426f8644930b 0x1cf42f0869309fa) (w 0x20ac5de83170b22 0xe744c2869b1656 0x27fc50485610996 0x1dcc3b8876b136a)) (q (w 0x1586398894b0e22 0x2d6c5608dcf0995 0x247c0db8705079a 0x87c4d0856103ca) (w 0x132c3d38d0c930b 0x43c0f588ff17fe 0x26842b081e5123e 0x26144f885dd043e))))))) (q (q (q (q (q (q (w 0x1e9e5ff84ca8ac3 0x2b022b0c56112f9 0x132a381c7030b96 0x14346eb434d869a) (w 0x24462b0891092fb 0xbcc1c08a710621 0x17442f08a04930b 0x25fe488897e9313)) (q (w 0x1cd24c7c39d0995 0x1ee451b88a70dae 0x1d944c8c7170f62 0x5846e480129327) (w 0x26f617688e6932b 0x4ec60785b30f61 0x274e2bd8cee8b67 0x3202522c5c313f9))) (q (q (w 0x2c40ed81b102f6 0x29c61ed839e94ab 0x132a54dc05f13c9 0x3644fe4aaf80aa) (w 0x2bbe3b68ac59412 0x3a0257ac34f0995 0xa32591c5c1022e 0x2372593c0c91296)) (q (w 0x41448f80590c3e 0x4dc5ad813d1a3a 0x23fc40781cd0f72 0xfcc40f83a30622) (w 0x252c593837707f6 0x2f8c064829705e6 0x188c386876d158a 0x2bba30fc34906a6)))) (q (q (q (w 0xddc06388fd0746 0x2b12063c9f10bfa 0x251c063876d051a 0x31e1a4861f133e) (w 0x2b5c573803311ad 0x1bc42fec58b0846 0xc2c0638aed0dde 0x31e0a18af506a6)) (q (w 0x1fc41ed869f0495 0x1b1433c424b87ee 0xc645a98c028c3f 0x1b5426a8b7695df) (w 0x1a6c2ea85e70d9a 0x13044f18a471656 0x16a260c96d1286 0x28cc47d880f039a))) (q (q (w 0x31fc2db83770746 0x278c386896d148e 0x16e26089e5164a 0x26743b689ef06a6) (w 0x31e57a80c70692 0x2e7a593c4bd1665 0x14343d78c910096 0x1ebe1a4899c8097)) (q (w 0x29cc2ab84b71b2d 0x11dc4298c8f146a 0x1c6c28c8b990a6e 0x29ca2abc6470b6e) (w 0x14341288b31164e 0x155a593cccd0b46 0x176c0b2899f0e16 0x267a2abc6471746))))) (q (q (q (q (w 0x30bc0df8d7b0c5e 0x137c26c89130da6 0x1c6c2ab8a73191e 0x17d42d18b270666) (w 0x18a42868ccd0c8e 0x31c1a483e51346 0x12c317455795ea 0x33342c6850d1bea)) (q (w 0x6fc0ce83748c5f 0x236c37686f30f9e 0xfec41983b51036 0xf3468683f705da) (w 0x323c26f891d0da6 0x1c2c662894713f2 0x168c2db85f502ca 0x33342c6850d0c8e))) (q (q (w 0xc2c31783d1022e 0xc620cec58d06a6 0x236c47e81c91c9e 0x1c2c02c82ed198a) (w 0x12f40b28b9f0daa 0x2e8c2ed85e3096e 0x17d41798117033a 0x143432385b7199a)) (q (w 0x2b64599419d8b1a 0x14343238497097a 0x1ee46c843d18b1a 0xbb402c881b11ba) (w 0x1b4c244810f1a1a 0x323c26f84d9123e 0x168c0ce83d1140a 0x33342c6850d0c8e)))) (q (q (q (w 0x20ec4f9419d950e 0x1cdc37786f10bfa 0xf464b98a0d0616 0x27fc1e88ad91415) (w 0x1e121e8c0b919ba 0x1d43e9889301aa 0x764176851100de 0x36f409c806511be)) (q (w 0x12144808061147e 0x14644908a1317c2 0x27cc08b88950192 0xf442c2858b13fe) (w 0xbcc0ce8a0d12e6 0xd4c1a480b90aae 0x1be57a80c707ca 0x278c4f283530d09))) (q (q (w 0x1d61f285890b06 0x4d430981bf1235 0x238c46c8b9b15ca 0x23ec2ef8c7b1b36) (w 0x206c55387b90632 0x27bc1128331102a 0x2b6426086f113d2 0x45c34289e317de)) (q (w 0xd4c4b6871d05e6 0x31c03789e700ea 0x279203ac3e515ea 0x1bc4f38075150e) (w 0x1be03787af018e 0x279203ac1b716b5 0x2bba063c7370e4e 0x78447d88d91736)))))) (q (q (q (q (q (w 0xbcc03a891b03ba 0xd4c4b68349133a 0x16c4f3407580de 0xd4c26089e5150e) (w 0x16e3d7807513de 0x1d665c83fd0519 0x25c44b28b2312dd 0x121451f40d592e6)) (q (w 0x1db44f98a0d1346 0xed45768349036e 0x774618891e833b 0x23fc36e851d1002) (w 0x2ce429b837d040e 0x28dc19b8a910632 0x1ecc3d88aa714fe 0xf461798a030e16))) (q (q (w 0x43c46e81e1123d 0x17041e881371a3a 0x6744d089f113fe 0x1cdc2c28ac501aa) (w 0x2e40db8aed076a 0x1a5c56a40d58692 0x27fc0f58bcf11fe 0x27c4179873b0eda)) (q (w 0x2eb20cec7271342 0x2cec4ac85cb0c1a 0xf466a381b70a32 0x24741c483cd0761) (w 0x267c0f581e511fa 0x1db438583d113e6 0x17f4562870f033a 0x35437786f10e4e)))) (q (q (q (w 0x1d41a4830b07fe 0x1b3202dc06f00b6 0x16a037c6d51bd6 0xf8202dcaf506a6) (w 0x7ac58a40758c26 0xd7c15283ba81ab 0x12020cec331065e 0x13840d543bb8892)) (q (w 0xd0426543d1835e 0x12162258c7287c3 0x143413286c10da5 0x24bc69985f28983) (w 0x12f436844e18c2a 0x1d7c32386c1001a 0xf5c1fb83f90aee 0x1604242872f0676))) (q (q (w 0x2c260433b8a1a 0x13062868581090a 0x2ea432385e30019 0x33ea2abc1eb1756) (w 0x1c1c10f876b0512 0x1d7c08287110996 0xd1c397898d001a 0x300a144c1b70b02)) (q (w 0xa2420045fd80ca 0x14342c085570766 0xcec1a0821f0982 0x127c22284e08513) (w 0x15b4639433b892e 0x20cc663864514f2 0x1c005828907fe 0x155c19d8485068e))))) (q (q (q (q (w 0x87c397850d0b02 0xcee17186a48513 0xa24242c76b1589 0x1c0431044c1843e) (w 0x126c2608bc70bb6 0x2e7a260c289092e 0x342e7854f004e 0x21a270c4250b0e)) (q (w 0xffc5d94557888e 0x143464884db0c8a 0x10942708557000e 0x14342c38c730b0e) (w 0x19142d18646884b 0x155e10f848489c3 0xa2614484c1084a 0x64a380011295))) (q (q (w 0x109647f800311f9 0x87c260c76b1595 0x108c2c380868adb 0x161c286864509b2) (w 0x12042248078810f 0x161c28684230e86 0x14f469e444983da 0x143422482e91766)) (q (w 0x15b4043856d0b0e 0xa242ab84430aae 0x22642078480810f 0x1202098c1310252) (w 0x20dc0098017081a 0x160413281310ebe 0x100c03c41318e5e 0x16045ca84890946)))) (q (q (q (w 0x1c4c69544498022 0x6dc0828b7d0cfe 0x111425184e10ebe 0x4c449689470892) (w 0x16042a8850d068e 0x143409844498e5e 0x33fc3088d048263 0x11242918be90946)) (q (w 0xa24043872f0262 0xcec10c8e2e810f 0xa2404383470682 0x4c63b589ee810f) (w 0x132a144c087043e 0x2cac36a4341904a 0x1dc44f344498d36 0x20cc1cf8bb68aaf))) (q (q (w 0x155a2b6c1dd05ae 0x171447e45578512 0xf5c74846218b82 0x158602f85608c5f) (w 0x18be65c862f0aad 0x155a342c05f13fd 0x7144eb46a5851a 0x80c3838e4309ae)) (q (w 0x4a4209842708c6 0x4142b08c2d1112 0x1bbc37e8511067e 0x368c26786d50e22) (w 0x155c144869b08e6 0xddc31783e10616 0x207c16b83a30742 0x4a665c83470d4a)))))))) (q (q (q (q (q (q (w 0xcc10c83531635 0x32bc5b682930642 0x7162c485431346 0x94c080800f0f55) (w 0x268c2c68d450066 0x19341a989970ef6 0x11d422b4473838a 0x356c3298c7109b6)) (q (w 0x4041358293001e 0x193439280330432 0x11d47388100899f 0x133c5b68d45006a) (w 0x714326872508e6 0x117c3bd8628806b 0xd3c19089971a8a 0x7143268551006a))) (q (q (w 0x27140db8674806b 0xa4c32984150862 0x259410c8a2b00d6 0x1dec06f899706a6) (w 0xcc2e080ff0202 0x26746a289a30642 0xd44d085850b06 0xd632681c5133e)) (q (w 0x40622a8c1314d1 0x2b642bf805f1341 0xd4c1a78a30838b 0xc7c5204455838a) (w 0xd54137cc9304de 0x11560e28455126a 0x1152239c31f10d1 0x2f8a0e2c1c5189a)))) (q (q (q (w 0x2b640e2858b0b0a 0x115602b86d2838b 0x26ac267c76f132d 0x174c47944d7838a) (w 0x12f435c88b314e6 0x18d41e084550d2e 0x7ac0c545438c9a 0x29cc479838f02aa)) (q (w 0x1a7c34e88b304f2 0x392a0aac9350d2e 0x195436a838f806e 0x1aec30f81550ca6) (w 0x150c01a858d0d72 0x193439d834f1a32 0x267c2c189a10a32 0x2b640e289ab0b12))) (q (q (w 0x18ec22a40358e4a 0x150c01a8e8d02ab 0x1cec26b834f1a32 0x7144d5864d0e4a) (w 0x267c2c189a10a32 0xd656c89a30b12 0x26ac01a8353099d 0x2bec29a4035838a)) (q (w 0x10c425886d4899f 0x135e3298679006e 0xd40e2876d1355 0x16142bf8472806b) (w 0x1db44e0805f0666 0x2b6401a83490696 0xd2c51841c58eea 0x1c2c683454380aa))))) (q (q (q (q (w 0x10b6216800c8aaf 0x27fa2e9c1651425 0x2b242a146298192 0x1a6c56c886913c2) (w 0x26da2a1c0550c9a 0xd242c4862f8ede 0x95a33cc5430ba6 0x26d4088806b0c1a)) (q (w 0x259c4d989b1122a 0x19a449242578ede 0x53c0c48dc50c5a 0x146407888f51b66) (w 0x64c26589b3136a 0x16c63a085b08cd3 0x95c6e5876f0cd1 0x9e4317858d0b06))) (q (q (w 0x1a7c0fd85990066 0x32bc5b688d70d2e 0x30e41a480550e4a 0x19e42a185d30c9a) (w 0x19541c783c084af 0x18ec3618e8c871f 0x16c21e0c5830c6a 0x137c33b800d0672)) (q (w 0x190c7468b1f0732 0x15432687250312 0x18346754189800e 0x77c3b78915136a) (w 0x6dc26583770732 0x26d473b88f48733 0x6d43b789b3122a 0x1ae426e8673067a)))) (q (q (q (w 0x1d041b7842d124a 0x6d6392864d1d12 0xce424f8da907c5 0x6d447b83750a5e) (w 0x6243198399031e 0xc146d080310a86 0x1a7421880070012 0x1a7c13c8e890782)) (q (w 0x255461c8055071e 0x1c9432685830b1a 0x1d042d288f68313 0x2c341b58186831f) (w 0x18dc0c7852f0be6 0xc140048e890312 0x1a7413c8da10862 0xc44aa838f0d3e))) (q (q (w 0x154392858d0b06 0x18bc2a1864d1872 0x174c1a4867904ae 0x71401a8ad90a86) (w 0x191a01ac0350696 0x17943ad40558a12 0x62630b8e2a830f 0x334c2f180970349)) (q (w 0x25e03a81df001a 0x27ba0c7c50d0855 0x39ac67241a59536 0x1ae42288102836b) (w 0x32459180d8838b 0xc161a884ca84af 0x13342a982fb1071 0x2ebc6de80611192)))))) (q (q (q (q (w 0x217442987bb146a 0x2e432e8e050a72 0x1c2428c8723064e 0xbee08b80c901b2) (w 0x11fa19ec41516d9 0x1ec410285c70b76 0x2e46a68b811d26 0x3643848519064e)) (q (w 0x235a1b7c1170192 0xe66003838f8862 0x486090843b0ab1 0x121c0818e410911) (w 0x7e41f783f48783 0xc9c05c8a7f02ba 0x187c02b415d8e12 0x18d474640578c9a))) (q (q (w 0xd4193872508aa 0x27ca0fccad90c9a 0x1874747442b8c52 0x149473e443b88a2) (w 0x11fe5bd8b6c88ab 0x149466d831b0eb1 0x33a18dc73d0baa 0x45c64144cd857e)) (q (w 0x13e41b68aa48a5f 0x341f4436d8a06 0x11c02983c087d3 0x26c452488d2808f) (w 0x14e0db8db30c1a 0x351202ac1e900a9 0x172c74943c18642 0x1c940aa81f88a07)))) (q (q (q (w 0x5563268035064e 0x174a23fc64d08fd 0x150e02f85398ede 0x26cc4f9858313e2) (w 0x7a4029459995b2 0x23d45a58dc50316 0x1aec13c8e890a06 0x349c0aa83c10d72)) (q (w 0x259c2c689b10c9a 0x14643b78939136e 0xd42a88723022e 0x132c392835115b2) (w 0x26d2029c5990e12 0x14c3b789b70b06 0x1634239405395b2 0x1614239415593fe))) (q (q (w 0x14c2e9805f02aa 0x14e56c84cb06a2 0x26dc2bf854313fd 0xd3c56c80530b12) (w 0x1db44e040538996 0x7a640988f082ab 0x14c265830902a9 0x4c1f4430995ea)) (q (w 0x14c3ba83088783 0x2b142c289ee80a7 0xc242c589ee8613 0x16c3ba89b08613) (w 0xfa62c1858513ce 0x32bc129847507c5 0xc2c4f0869b1a42 0x25380a6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8301998720051278274681),(1,123703179010133),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,76472860093842898354847876),(18,515044718053547161499015979150),(24,116561655931021),(26,16711999542),(33,124824173590529663033212935),(35,69823509836049005923197063),(37,569520428376849001399881097376),(40,8781690615065086386311),(41,16711999540),(42,8302025743848334139537),(43,9076838515846661152936),(45,16711688264),(47,2072663),(48,153934379532293),(52,9335011874131408052381),(55,1062975969386954926),(58,9224385467181551575197),(67,1013420430030463097),(70,71334740884036637108084869),(75,5071159537406802331595579984085125),(79,130302598054029),(80,71939794170722952454521013),(82,389300641935207681905832873525591345864708),(83,626465669999504545310672756929),(85,3468379732013882802198),(86,136351657033781),(92,1491011),(95,131402243891334),(99,1121515067893530696),(100,16979255381),(102,62870046294216368882516103),(106,8302034751048126046365),(108,138546787311701),(109,15384953880132746133523),(110,9335070434673412186245),(112,571994494808431418821982707844),(113,1130525566757953671),(114,15503909071),(115,619044376919488645341228990619),(116,12101609091893742321705),(117,968373436358566035),(120,4612172453921891459101),(124,7859209291242790887558),(127,116560313417877),(128,4990044759108739540033798929711239),(129,130857387475110),(131,1787965338030366724),(140,983027758704023976658424029188),(141,113812943798447),(142,15090697708023262289952),(143,391851654179627039),(144,12617996332615961337863),(145,212945636025492529259076435972),(146,9297983259302731743356),(148,1139516820878729288),(149,8523251546600273862791),(152,138551887863880),(160,1013430326641549469),(161,16711868617),(164,389329884951174371177438964367626783047694),(169,7181353014),(170,138551350796352),(174,38091780385588968790173663062102872977572075315206),(176,9076811514592278274183),(177,981889732597473426),(178,138555177050236),(181,4280059004100794384406),(186,819742003734659205),(188,120960709206217),(190,62871706577752443885592712),(195,1139540463197847709),(196,9335065929974876987549),(199,8302007721203084820616),(204,127008694264009),(206,421970740409485156754903997205410333556758),(207,76472860107361944916836532),(208,11400551742402673942569),(209,7563957791726800871560),(210,117661166960712),(211,8302034753247149416649),(218,7969952822025702842501),(221,421967749017621098016838501415330152333316),(222,32040113279991276229795881),(226,127008023109798),(227,1387175209710575669),(231,981897982155816976),(232,108210298305266000844955695),(244,609134811717835086471494066354),(248,1139534415213011092),(249,139101979811997),(250,5111776354931606614421562975297691),(251,1040455773166428295),(252,9187550532427365138592),(256,1679523),(260,1315075283132653572),(261,1139548159376588957),(268,810742502202318980),(271,139103321989303),(273,3837283095438648672264),(277,4464503911994198581277),(278,10847144917140509089798),(279,10847144912193109417990),(284,66800826302577616448790670),(285,1139510223473844372),(286,819750800968704134),(287,1035923583082487942),(289,3468379745757912539177),(290,900825486979965000),(291,1013420430030151791),(292,1135033563357323369),(293,1035934029986414751),(294,16913006713),(296,1013428127551529120),(297,1139547610426319049),(299,53332153114679),(306,8302003220902126739618),(307,139104194527408),(308,1806001728584532012),(310,105565935476894),(311,9335092949372611403938),(312,864795044384989340),(313,2150190453584401461496005454520324),(315,262472608284849956897687650308),(316,102266259734690),(320,8302034752697057943709),(321,1387199400644091954),(322,1207024624592855044),(323,15436456101),(324,1013416031312355400),(325,66800826099900788803485832),(326,1139521219596877986),(330,918838238302544004),(331,1139528367697362984),(332,11363577191111095369757),(335,1013428677307007135),(336,206716307046453),(337,136354877857879),(339,51509734935509093791522631834990166022),(341,1387247788216582197),(343,126941269622481847775969294),(344,15090697700326681010208),(346,9150598488138068787264),(348,8302025743298779676831),(349,549707643026093256057979797638),(358,1480779323962796200058799742124041),(359,32038895664264827462058000),(360,76473265994265715688210594),(364,102266460979345),(365,68010047279112320812572822),(368,869296994543485073),(375,1139531664957227170),(379,15348808041206825885737),(381,40878446666585544128987985226972454953),(382,1139534963693494445),(386,16711491636),(387,959367336615452819),(388,1135044009858662472),(390,169328817643556),(394,2352987313126665153439488146645004),(395,16980345020),(396,1387177408264028189),(397,626472017524212373508851146917),(399,1139537714150539464),(401,972891332456005768),(404,1022571721747150195295640870967),(405,1396149973036613654),(409,1121513960731312182),(410,1261030437732663313),(411,1387177408733831221),(413,112713432309933),(414,15503491141),(416,9335178503470135394356),(422,12953395252),(428,1062972121566273712),(431,11437512783995016241174),(432,127008023060646),(434,1270082716897075218),(435,7084410015749225414812),(438,68010121084113462272213138),(439,32039744336102602784022569),(440,4021867631414518071340),(441,9076770979996205965462),(444,1134975281657454645),(447,136354475212865),(453,3763581683684949934084),(454,869298643609600052),(455,68312131146558088448114820),(457,851279847053607069),(460,68312131146558088448114823),(463,869298643609600157),(470,8523220018653901873302),(471,1459212464192790532),(472,4280036472357084651573),(473,1135011022027219100),(474,136905708282057),(476,139103389196489),(477,7969930302377963323527),(478,531460493849042975),(480,981900731069595794),(482,1387247786605125685),(484,12545173217901651050549),(488,7637807818416556556438),(496,12953509940),(497,136904701427878),(499,153936527368209),(500,136903762042952),(503,119688268305299409180672066),(506,841834289473951532704093249542),(513,8302007728900203356305),(515,4464643547774050369544),(516,1139514613868953628),(517,1139540461251690660),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(525,1062963875161890992),(526,9335092949372880093353),(528,139101375791268),(530,8301998720048258031644),(533,1139533865390080096),(534,119860593467525),(536,954875284611965060),(541,9187518998433075159199),(543,4464580488031270854685),(545,123709756711113),(548,139102181138594),(550,138555109081185),(551,990910679572783251),(553,74357129229057803783684231),(554,986407079945412756),(555,963883583378350214),(556,621515421257923492424256774349),(557,4827783005190447967763901656973446),(558,1035945575865442438),(561,16980148388),(565,15839387824),(566,549700692145365843257385468049),(568,12101532530700077006853),(569,1139537713546461352),(571,100066162040855),(574,1108012517094449353),(575,15503827108),(577,552187756411311228135876927621),(578,138552828133497),(582,1134993975837974583),(585,9335047902374241239068),(586,15053020595190753755202),(588,923326993851793540),(590,932334193106534532),(592,986377388634980484),(593,119860593524899),(599,8301967182756440096913),(602,8744770122915042140320),(604,1062973771504853198),(605,108211478896886720404004943),(607,15237402456538739040278),(608,1135026966690889849),(611,40877939517238254298639882952757133456),(612,1134986279256858657),(613,1474612),(614,72240992360238508785410188),(615,180875837481028),(619,71334962240457522271289509),(624,1013430327178821792),(626,15503827145),(633,9334921800491338055840),(635,76473265890690621108625570),(641,309520071880230207900501745693),(655,1540287703517159497),(662,4612077878327770497053),(663,117658347823127),(665,1139528917520589001),(666,186923151433796),(668,138555175993409),(669,118211795869897),(670,127007486189744),(671,11437512780696078565398),(673,136895640821825),(674,584376011005927966967250436260),(681,6288156113455150677474847945580594),(682,9298194951023394496617),(683,12544348973408069525557),(684,1540282755446259734),(687,1860038328989564950),(688,139102583791737),(690,124259109470341),(693,1878122548433690706),(694,66498041319243261653786772),(696,999917878962077846),(697,15503827140),(698,1040451374985887949),(699,1013428127551529110),(714,869291495843684413),(715,1135044003617046582),(718,1531287651356467285),(720,1040449725718405270),(723,8191322758108935544991),(725,1139547059529613432),(726,1787969188669833225),(729,299617156656086811613704929288),(732,129757472956561),(735,1387137825308483613),(742,139101979672721),(745,138555176222816),(759,8265145769249046364316),(764,14610298741271156064322),(765,31133049917344037193621526),(766,153934379589649),(767,9335043411976606261436),(768,995342251456725000),(770,262472003526832780652107153414),(771,8301791526421677801502),(773,16980435107),(783,1076484567836532904),(784,954848891298914397),(786,129756332417223),(787,76472897032375288922161321),(791,123158188236896),(796,153936527286279),(799,139102986543305),(805,9187478468785342161058),(807,16980082875),(808,139102516584605),(815,8191210140077751648279),(816,56826647007790112698964401252653785094),(821,26297162157928486757777430),(822,109964048703560),(823,1135043455338201220),(826,7564052382712339865754),(829,609136323133382041685091147919),(834,139103255052384),(838,10367601624420723245078),(839,15237474523479968129046),(840,123158188204128),(841,9335034403677772824780),(842,10920940906132697063460),(844,1648378493358686254),(854,138552692973652),(859,1697923583663579172),(864,131407076245678),(871,8302007728900068868255),(875,1396180210076278806),(879,105564391350312),(881,6896712546726327650041781635588151),(885,129359564235807841105625138),(896,8302025742198798557343),(897,309521582963614157203554164765),(924,20736819208),(929,123709353959560),(931,8080646798915438805127),(943,9076811514592278274198),(944,1139534415212912823),(947,463918595274367017),(959,36574359943352377787457574),(960,2804229396311381688324),(961,1751936540138848260),(962,1769950938648330244),(963,1787965337157812228),(964,27917549576),(965,15237379927543069720595),(966,1823994134176776196),(967,1842008532686258180),(968,1116972980930379901),(969,9076811516241478590614),(970,207263780757536),(971,1076474122878681250),(972,3547445),(973,1751958533056086060),(974,9150409306713055330424),(977,10920936402533539455012),(978,16644571233),(979,139102986444852),(980,515044718680813029445344657553),(982,9335047910077265846336),(986,3449113),(988,3514649),(989,3547417),(992,3318043),(994,3416349),(996,3514653),(997,3547421),(998,3383583),(999,3514655),(1000,1059801499683804273550593548310),(1004,66195809909387146512580765),(1005,11053922034190299257538719776670691627890471403549),(1007,8301823051074750234764),(1009,3252519),(1010,7859249837935705792647),(1013,3481897),(1015,3547433),(1016,869299742987010207),(1017,1139514621251829917),(1018,1783483730447679532),(1019,8486484173537817460935),(1020,1819512527466643500),(1021,5132006769542672493382499042590760),(1022,1139529467276435661),(1023,262472305868950137102397882384),(1025,869299194304897169),(1026,126035018231867610875183154),(1028,1013430876733325513),(1029,3449141),(1032,9298172444576103121020),(1033,1108009767241474203),(1035,3449143),(1038,3547447),(1039,1139516821281816738),(1040,9150598493085333971064),(1041,1139514621721690274),(1045,1139534414273323170),(1046,3252549),(1047,113260906021007),(1048,1139537164662710374),(1049,106115355779234),(1050,124825465155388385798840342),(1051,8043748802220925706402),(1054,8302030247447961870505),(1055,3481929),(1056,3514697),(1057,139103657705574),(1058,130568490055422470280331314),(1059,14610298737421724516418),(1060,954875284611965093),(1061,136347495702615),(1062,981897982156013608),(1063,8523395679932775022793),(1064,64383085325809398305849481),(1066,6862963503626974257287),(1067,3449173),(1069,10367601642015057035286),(1071,130857387614409),(1074,3514711),(1076,16980345000),(1077,391858251249270815),(1078,900800198816596040),(1079,138551351017569),(1080,954843394345042004),(1082,3514721),(1083,864771401797632064),(1085,1134987379439861884),(1086,963850593599782998),(1087,819735405523927094),(1088,102762974694719633668759561),(1090,129756332417199),(1093,1013430876934693071),(1094,138555109081153),(1096,1035908187637710950),(1097,1008886589873487968),(1098,391859900516835359),(1099,299617157098853697682359369745),(1100,7932987261437885997188),(1101,51177630859696522518938014279056539652),(1102,51177630859696522518938014279056826374),(1105,92367298945064),(1106,126457260597391),(1109,1117012568181407864),(1110,8302030245798761267240),(1111,3416445),(1112,8302021240249243664543),(1115,3383679),(1116,74961702814827057358037085),(1121,1013428127148810399),(1122,68010305569553751114662022),(1125,32702415023542671729326757736682542253991788879876),(1127,76170628674970787597508732),(1130,1139529467276370068),(1136,1013428127148851396),(1137,1013430876934627488),(1141,136902150684724),(1142,950367285595668612),(1148,4464643547772372820018),(1157,9150598493085669515384),(1160,117660697174102),(1163,7932955736241568268438),(1164,136905171460294),(1170,135255434059974),(1173,139103322087600),(1175,1013430876867518665),(1176,549710363957796167558068674705),(1177,1878047778421571637),(1179,124825649627337670324174870),(1181,614086269680406192556596240504),(1182,71939609054679745840807944),(1183,983027758704023976658423955460),(1184,103374594981762691779313686),(1186,139103321890973),(1188,32038895664264827462000656),(1190,1035937876733272169),(1192,36574359943365023043649589),(1194,1108012516289085603),(1195,1139540462862344353),(1197,139105066934441),(1199,1139531663682060445),(1201,76473782525626025237815458),(1205,1121520016569213126),(1214,569520428118585570021531459753),(1215,14362288214),(1216,12544308434414017486853),(1217,3800421139085892329494),(1218,287221736446420953760455196701),(1219,36574286151872483321782303),(1220,9335065932723589333078),(1221,841892318282250434375598907421),(1222,13758963888),(1223,139101174472756),(1224,10367615162158445682710),(1225,10367615162160660275222),(1226,74357239914028594649202823),(1228,864791189852258327),(1229,32039670540121858879045636),(1239,186922681524277),(1246,1135013220848730128),(1249,695750110508460596910564302870),(1250,414377899525931016),(1251,68010121106633660036661453),(1252,436895897662758920),(1254,1139548158973976733),(1256,1787965339640979460),(1257,1013430327111753888),(1258,1130522268155822230),(1259,8486511172590022500448),(1260,1139531116677685405),(1262,1116972980930379896),(1269,35062649189963331959029801),(1276,981901280825409620),(1287,262463237744594295481530769412),(1294,35062649189963331959029782),(1296,1139547610426286177),(1298,12618036868861838114889),(1299,12618036870511105556559),(1300,12618104422856248696854),(1302,7674624745370176069774),(1303,3468379737510031573000),(1305,1387155418501275701),(1306,3383639),(1307,3383607),(1308,2547993),(1309,4353710854812477947926),(1310,421967748591690496340042733038596064854020),(1312,16980590812),(1313,16980345051),(1314,9298113844446847803421),(1315,139102986444968),(1316,292182262238213492791027351569),(1317,391859900516810783),(1318,1540282755446104086),(1319,8523413694331284504783),(1320,11437512784544503603222),(1321,299616552193177004301131112470),(1322,549708248595942827329437540497),(1323,56826191963905616159858828),(1324,7969952822025367494789),(1325,136904701649109),(1326,584371778990724007074964283556),(1327,98966516703367),(1328,130306355986516),(1329,139104798736604),(1330,9297884160865784561694),(1331,4564081967968275707289125445165120),(1333,549703714459914880380212297878),(1334,9150310206077084893214),(1335,2531613),(1336,7121303503895436451997),(1338,1134986279256662025),(1339,139103389319341),(1341,1139531664151920802),(1342,2548021),(1343,3416405),(1344,16980394180),(1345,1017930627264356489),(1346,2352987320683521518265183074754572),(1347,16711950551),(1348,1540282755446259743),(1349,1013428676904665224),(1350,12986944727088527310875),(1351,7969952819276588228756),(1352,1387155418165714980),(1353,139104060145843),(1354,262470492037476332793191841836),(1355,62870636653085369849487502),(1356,1139548159443738805),(1358,1396180759832092691),(1359,1013428127954018461),(1360,16980082852),(1361,1116998822607650870),(1363,3416373),(1364,139103322087612),(1365,139101979771037),(1366,1265575270992486450),(1367,15503646772),(1368,287227781813469854648137752581),(1369,3514709),(1370,3136315825087020679204),(1371,93098061391701701283872772),(1372,3383655),(1373,16980492496),(1374,9335065933273479381197),(1375,16980492464),(1376,35062243352573865502179359),(1377,68010194790009567702106260),(1378,138552828133500),(1379,12101528030948740333609),(1381,1135026966690889852),(1382,65894058146376852752597022),(1383,1134992876326363169),(1384,85838345315539250143535116),(1385,102770058384057175516815396),(1386,37783433354946639397535773),(1387,972894631594893460),(1388,16711999704),(1389,10367484533577982648346),(1390,15168315597),(1391,51177630859696522518938014278855401478),(1392,2531625),(1393,31435023117833409923301384),(1394,557138912105542943020330582088),(1395,124259109773476),(1396,9150598491986426708088),(1397,106691983662512022409879581),(1398,136905708183753),(1399,4611924736697375531016),(1400,7261870196599025378302320429162534),(1401,1117002668415320073),(1402,16711688244),(1403,391859901523484704),(1404,1139532216055480416),(1406,124809201172684),(1407,139104798277800),(1408,3800421137435417001991),(1409,11437512784544503603238),(1410,270245117116547080),(1411,1035947774888738918),(1412,2150158270771006118234128973406212),(1413,74961702850860256048349344),(1415,11363577191111229612061),(1416,725166955476254736),(1417,972891332455989384),(1419,12544222866021097578525),(1420,4280059003001081430038),(1422,67102393593621030745907342),(1424,105563586043937),(1425,563003285574426679),(1426,16711868629),(1429,139101174374562),(1430,139102986608846),(1431,72241804197143180798927044),(1433,1062975969856962753),(1434,15839297573),(1435,1008892084880941089),(1436,11363757328498919055401),(1438,869298093920936096),(1439,67102393593621030745907350),(1440,1008921229388414992),(1441,9076816018191838306482),(1442,32947139699609123953328172),(1443,1121523314097201317),(1444,6896712546726327650041781635612704),(1446,1139540462862106693),(1447,9335052420825128099997),(1448,16980394148),(1449,2531609),(1450,108202919607636519910301769),(1451,1387155418031472676),(1452,531454996156514335),(1453,30240126795807),(1454,1693419988264484949),(1455,990910679572783237),(1457,53330005368863),(1458,609133602681357510002217107588),(1459,10404391531424638009371),(1460,1139547607807819828),(1461,11437445230550092947487),(1462,15503753380),(1464,170427993604127),(1466,3210116313280722427957),(1467,981897982156275784),(1468,31433842382079912250097672),(1471,35062649212482430412857399),(1472,35062058831086084453376036),(1473,15973589168),(1474,19931594760),(1475,10920940906132697063462),(1476,1540287703248609311),(1477,136347294294101),(1478,1531292598621872157),(1479,1531292598487629853),(1480,2150128559605231334346751075393563),(1481,8523409190731657134287),(1482,9076811514592278274246),(1483,9150553435095270719608),(1484,35667591746645609616678934),(1485,109960826789897),(1486,33551491928950896100589612),(1489,9335065929974206242976),(1490,1013431976446255264),(1492,1013428677844263072),(1493,8302021240249377882269),(1494,869283245211238428),(1495,124830667713750492433276983),(1496,15033958525),(1497,130856984846512),(1498,75564874335441879278280861),(1500,1035937873579024425),(1501,138552693170293),(1502,16980590780),(1503,138552693170260),(1504,138550679904310),(1505,13872496543860580065321),(1506,124255820914821),(1507,1013431976244912329),(1508,1396163717603188789),(1510,136352327770232),(1511,129757473218736),(1512,7121298999747663904928),(1513,16980148387),(1514,1540282755446136851),(1515,9187491975735597891741),(1516,15168282825),(1517,12617964804669790674951),(1519,136904701649111),(1520,4612068869479248314397),(1521,1139528367697477686),(1522,71939609680755968468893830),(1523,138004548583588),(1526,124258304303237),(1527,136905708282069),(1528,9150589481488032718968),(1529,981897982156210240),(1530,11437373169107428777991),(1531,1261048030589878294),(1532,869283249304879120),(1534,9150553421901131186296),(1536,1139542110049312935),(1537,153933574184968),(1538,108203214755541699262603271),(1540,869298644079050780),(1541,123159530414164),(1542,3088665),(1544,8302007728900270465183),(1546,1013431976714739913),(1547,1071986468787331217),(1549,12101532530700077023273),(1550,108312969494662),(1551,153936527171616),(1552,12101532540045925842961),(1553,118210990203001),(1555,15680200863405396246536),(1556,3837138962656105070600),(1557,810733704968315012),(1558,7932955736241568268447),(1561,7637744768021773295756),(1562,4990064567660894311008860789604486),(1563,76471494859125663271723153),(1564,127008761110703),(1565,614085362838499057492575682680),(1566,886400735277397600362400391175),(1567,9335169515514481582200),(1568,869299194304913553),(1569,1040453574143418569),(1570,247718872374042632),(1571,1540295950055694355),(1572,1017934476562047109),(1573,1261048029784490001),(1577,12618036865013211799574),(1578,139102516781244),(1579,9335047913926496157736),(1580,972891882211803271),(1581,1121517267924459668),(1582,8818611144054810575008),(1583,8228216242957416915008),(1584,76472380410938587771510889),(1586,8523395679381877997718),(1587,9297978721614351212598),(1588,108202698242201285109932073),(1591,66195625320336024197562508),(1592,74357461319984127709347974),(1593,972891882211819653),(1594,127007553093807),(1595,972894630655205523),(1596,1040455223410761924),(1598,2941209),(1599,139102449631420),(1600,7674633752569565028492),(1602,139102986338472),(1603,11437445232199360462895),(1604,421967749342159459622661963987299036446724),(1605,7674638256168252850309),(1606,1531287651155091475),(1607,8302007724501753921695),(1608,1035950524204638342),(1610,11437512784544503603231),(1611,138549740380200),(1612,13758922916),(1613,13960323248),(1614,1693419988130258985),(1616,4990042280206309504225034221305990),(1617,1531289302033203285),(1618,732948758678933967724783665156),(1619,16577495204),(1621,15839584420),(1623,15839584452),(1624,15503753325),(1625,9076770979996407218326),(1626,8302016732800721944648),(1627,1013430876733251732),(1628,2072739),(1630,136905171460193),(1631,67103315957858958371430554),(1632,10810269458237556883522),(1633,119860794826885),(1634,4280068014048962846742),(1637,14295834787),(1638,1121520017173192864),(1640,136353804632183),(1641,1013431975707672733),(1642,1265563178176593975),(1643,129756332302505),(1644,3088695),(1646,16711876823),(1647,436895897662758934),(1649,1261024940040306696),(1650,990910679573217413),(1651,959366236768223379),(1652,1693419988264484917),(1654,1860038328989499447),(1656,252559716987521837668862312452),(1657,139103322153129),(1658,16980386011),(1659,139102516682909),(1660,1531277205324726301),(1662,35062243352573865502171165),(1664,1139534415213011140),(1665,8117540287063193264261),(1668,999917878961578119),(1670,170427993727007),(1671,1013431976714305681),(1672,7932969247040450379935),(1673,1071983720075550921),(1674,4464643554372395204616),(1675,127007888842916),(1677,68010268423848631332905102),(1679,1693419987324559413),(1680,16980435108),(1681,1062973771169046661),(1683,15503630509),(1684,1540295949854367775),(1686,1139534415615606891),(1687,139102986444957),(1688,139103322153148),(1690,8302034753246813757597),(1691,139104932823233),(1692,1013428677710028948),(1693,12618577305764924923926),(1695,8486403093895547002934),(1696,136901479456832),(1697,8117549295912521187534),(1698,1017930077441392789),(1699,7121262956101197553687),(1700,102770058384061024948420661),(1701,1013427027637182621),(1702,153936527171606),(1706,16980344893),(1707,1387172460931538997),(1708,1022438075987951764),(1709,74357719596934550942761128),(1710,130855843766437),(1711,89464975227449398050234376),(1712,423386199433338912),(1713,1008926177124515936),(1714,9113547359708362563741),(1718,136904701427823),(1719,139103322054832),(1720,117277168079804643483648004),(1721,9335169515514951745656),(1722,139104060407987),(1723,1121514519011033236),(1724,4503229787095005882048728666259588),(1725,4353854987594887331871),(1726,1062188221298656961919680266262),(1727,1022421581635739802),(1728,1396163717401862197),(1729,188022327492639),(1730,1697907642758242340),(1732,1108016365720846375),(1733,1108016365720846471),(1734,8302025743299115630788),(1735,153933708402696),(1737,29058318344),(1738,1261055729318944809),(1740,36574359997418663059914783),(1741,1013430876934512785),(1742,1860038328989442086),(1743,139102583947348),(1744,954875284611965077),(1745,1062973768954380456),(1750,139101711376572),(1751,262474118076930293647676858374),(1752,8117414157133615939717),(1753,8301899612812734611484),(1754,51177630859696522518938014278855467014),(1756,14905446626656480772125),(1758,153937466695687),(1759,869283249305419806),(1760,16980082781),(1761,7121262956101197283358),(1762,8302030241949530955840),(1763,36574359997418661314961416),(1765,860288145685758111),(1766,153934379532295),(1768,981897982155915292),(1769,1121520015763038241),(1770,869299743725289634),(1776,1013431976714690720),(1777,124825354434387696456892420),(1778,139102986444973),(1779,16980598980),(1780,16980345028),(1782,1108012517094187174),(1783,9150598491985956544632),(1784,74961702823805669243854968),(1785,9150598490336890331256),(1787,262470492295739760873408970758),(1788,1013430876934242449),(1789,130855843930257),(1790,36574359997401619690160136),(1791,954873081829687305),(1792,1013431976714297489),(1793,136347764326487),(1795,1013431976714281105),(1798,981897982156251268),(1799,23018520584),(1801,41210571074357361143712565876545994872),(1803,247718872306917384),(1804,35062243352584858873544721),(1805,119861063303365),(1806,153935990202376),(1807,9150657026134043983974),(1808,69521204585161854402232454),(1809,1544798997779505174),(1810,1265575820882534422),(1811,1004420928699408543),(1816,292185889015685843631156420661),(1817,126456051982423),(1819,74959267587872811111186552),(1820,74961702832839809687953528),(1821,1261048032200409105),(1822,1540295949854367766),(1823,11437512780696078639145),(1826,93696104915636158239940630),(1827,2535563671855448907461402672087084),(1828,65289853477487868126593156),(1830,130855843791021),(1832,1013430876934611104),(1834,58337607564905675761123487),(1835,136354475253880),(1836,1076479072627450006),(1837,1135030266232430748),(1838,9335169517714511872120),(1839,1139531116745236676),(1840,1071986468653228208),(1841,16980344996),(1842,36574359997418664267948064),(1844,4464382312055480516630),(1846,1013428677710028960),(1849,127006882062502),(1850,1387177408263913501),(1852,10921017467326362361892),(1856,4612122918174616887318),(1857,3579051196404717658141),(1858,58337681351883070110957725),(1859,7563953288127307718796),(1862,75264413961644975618441376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc448f83b70cbd 0x1c741798d0d1606 0xfa412981a488eb 0x290c34941a58e8a) (w 0x18cc74684df04a7 0xfa60d2845f0b1e 0x137426d8d8908e9 0x86c271847489bb)) (q (w 0x28dc26e83e30ce2 0x1d5c1bb8a33100e 0xd4193872501ce 0xc2c02f89f10c9a) (w 0x79448f40e780a6 0x8cc0db835516b6 0x9e435f86731d1a 0xfa412980e70e7e))) (q (q (w 0x29dc4a58035064e 0x69422f858f0c9a 0x1c94029830b00be 0x1a9c1378da281cf) (w 0x19344a58a7701ce 0x117c029830b00be 0x69422f831f034a 0x162451089fe81cf)) (q (w 0x11ca073c05f01ce 0x15fc0d2845f04de 0x4e2073c60b01ce 0x2b620d2c81b0f72) (w 0x28e46a640e781ce 0x9be0878d0d04a7 0x201c51b8553175d 0xf8e1798b751466)))) (q (q (q (w 0xfa64b78b7512e1 0x2ad429b84ab0cc1 0x14645fa859d141a 0x1c2c17982431646) (w 0x2acc4038a35146e 0x26d2121ca91101e 0x16344ff877b00b6 0x39c56c83090b0a)) (q (w 0x1634605447388be 0x39c56c83090b16 0xd4c4db447588be 0x25cc32683e30706) (w 0xd439284751646 0x39c56c83090b1a 0xf8e239805308be 0x2db4326841505f5))) (q (q (w 0x90c5918203141a 0xd402987250cba 0x39c56c83090b1a 0x302c23983e308be) (w 0x2b64184858b0b1a 0x26c2121c45f01ce 0xa1403382fb80b6 0x1e7c1b2874b0ef6)) (q (w 0x7400287830f7e 0x5c408781090226 0x22d409e813715a2 0x203c3cc87b90f92) (w 0x1c2c18c83890b8a 0xd417983270172 0xa160e680530486 0x105c4e885f90c55))))) (q (q (q (q (w 0x4dc29a806308ce 0x1ee45598875027a 0x27bc01a83270172 0xc260738a1f0486) (w 0x27bc035835312f5 0x27221f1c0e70486 0x270410183e3067a 0xc2440782991522)) (q (w 0x73414289fd0b86 0x14c073803505e6 0x1b3c20189f88613 0x247446d85830ebe) (w 0xcf64d989f313e2 0x1b8420a8cb115a9 0xf8e2e58be10a6a 0x43c0db81cb067a))) (q (q (w 0x2bbc09c813d020a 0x203c55987b90e4a 0x39c18485d30632 0xcf601a805305e6) (w 0xc644078ab307c5 0xf8e01a805305e6 0xd4c239c76f1365 0xf8c4f1806b12de)) (q (w 0xc242e98243067a 0x15fc4ff430981ce 0xcf61848ad90b12 0xcf407382851411) (w 0x4ca142c309164a 0x1c0da83730876 0xd419387250012 0x32aa0dac5230afe)))) (q (q (q (w 0x10043f8869f09ae 0x2d8c30f892903ba 0xd435d8353073e 0x90c4b080530616) (w 0x32f432680e7164a 0xc26073890910de 0x38422785e9002d 0x2fe458888e881c3)) (q (w 0x4dc09e810f00ce 0x195219ec3e5036e 0x90c029830b09ae 0x1fc440143738c9a) (w 0xdcc35d869f073e 0x1a7c1cf8e5487c7 0x1db4184439f8d76 0x2f7c4f34309850a))) (q (q (w 0xf8c6ad443b8486 0x1c940d782bb07b6 0xaee3268035064e 0xe2e558838b1089) (w 0xe7e1b986c5073d 0x362c22885670575 0x145c0fa839f1232 0x248438e873b0716)) (q (w 0x41408781090226 0x1e643dc8d4d067a 0x2e4392865d101e 0xd4179830b064e) (w 0x14c407385d30e16 0x2b644b9894f0c9a 0x14c21d83531202 0xaee0ee8c6e83eb)))))) (q (q (q (q (q (w 0x358c15d826f1241 0xe3c0038c7108a2 0x35145b6847f0062 0x2a44519820306ee) (w 0x1c94480897303ea 0x90c1858035064e 0x1934029843b0a62 0x224a0facbdf06a6)) (q (w 0xd4c0808a4f01c2 0x24042bf8523036a 0x19345ef894f13e6 0x7d401a83270e4a) (w 0x4065d885d281c3 0xc245ef80e101ce 0x1a741cc40e1850a 0xd4c0fc8373186a))) (q (q (w 0x1c940f58a5b0c9a 0x14c1858035064e 0xa1407088ff0486 0x39c3b78a08836b) (w 0x6d607081b5136a 0x27fc073876d1411 0xcda070c0e1036a 0x2d9a0dac13716a6)) (q (w 0x24fc290878b0336 0x1f045c082070376 0x360451a87f50ff2 0x1c8c51b8331043a) (w 0xc620cdc2f3022e 0x6e40da41bb8e72 0x23f448e81f58712 0xd4c0de897a843b)))) (q (q (q (w 0x27bc50f87751382 0x90c07380530ba6 0x1db4073c03501c2 0x4e4440855c837b) (w 0x1bac3dd88611566 0x27dc28c8845100a 0x1c943458a0d17de 0xd408b872305e6)) (q (w 0x38402980e70e16 0x115c5a38b6c850b 0x34435c8031015e 0xbac28986d301a6) (w 0x1544121896f1bfe 0x1643928bef01c2 0xf2c1c38dae8577 0x36041988a33078e))) (q (q (w 0xaec6be881b101e 0x4e409b805d036e 0xc9c05c865d1b2a 0xd408b872305e6) (w 0xa1407080530e16 0x176073873b037a 0xc643858b390335 0xd4c4b7419b85e6)) (q (w 0x18240ae42bb9366 0xaec28c8a2917b6 0x36045e483c70336 0x1ec45538a37146a) (w 0x19745f7805d0f66 0xd408b872300a6 0x39c39d81bd050a 0x25ca02ec0e10e4a))))) (q (q (q (q (w 0x2ec408b835304a6 0xd407080e700ba 0x37b4742415d837a 0xedc10d864d00ae) (w 0x2eb40ae8d810662 0x25cc03581bb1202 0xc9c02e8bb106a6 0x1c8c02982f30616)) (q (w 0x6f40c98035022e 0x90c392895501ce 0x19b202bc0e10aa2 0x90c02b805d80b6) (w 0x292c4f1405781ce 0x2f2448a415d9236 0x2e46be8a4b1036 0x45c39182f3064e))) (q (q (w 0x7e20cdc70b08e6 0x207446087690d5e 0x34341e6860d03d6 0x1c8c2a8891d043a) (w 0x188c142819b022e 0xbcc121815d0e76 0x39c02b872517de 0x6f601a805301c2)) (q (w 0xdbc5258353121d 0x574142819b037a 0xbcc392862317de 0x14c01a80e10486) (w 0x57602b80e70e76 0x10cc4608d6d0ed1 0xf34306811f103a 0x14c3b689211a1a)))) (q (q (q (w 0x1cec01a80e10e46 0xd60ae805701ce 0xe0c1d883eb0369 0x32406c870d022e) (w 0x12c3188a4080a7 0x1cdc37686ef0c4e 0x15e2c6803519ba 0x15c070c76f02c9)) (q (w 0x26d46b089b280af 0x16c2fa8057132e 0x2eca02bca870696 0x136426f8a8b04ba) (w 0x31cc41e8e0c81cf 0x12c32384e10902 0xd45438057036e 0x12e2c680e70a1a))) (q (q (w 0x25ac64880710e85 0x12e01a804b164a 0x188c3b78cf30ba5 0x15e02d804b1362) (w 0x26742658053018d 0x16c4d8834b06a2 0x12c02b805393c6 0x279406480e0818f)) (q (w 0x15c4f180c70b06 0x12e02d804b1362 0x2794064805d02c9 0x15e2c489e30b06) (w 0xd4c336405380a6 0x18f43fe8cb480bb 0x1742e985dd19ea 0x14c02b804b0c46))))))) (q (q (q (q (q (q (w 0x1b4c161898480a7 0x1a4c2f284db11fe 0x2af431381b70c7a 0x1bbc67a8ccd0a1a) (w 0xd2c39b872717c6 0x1c9c5f183bf0b1a 0x384064834b0e6e 0x1c34029858d0096)) (q (w 0x26d408b816a80af 0x18f454389970b6e 0x3334286834b036e 0xd4c025870d00ae) (w 0x15e18280530b1a 0xd4c4d986230a85 0x17454389f080bb 0x149c404405780ae))) (q (q (w 0x1a5c3128a8a80bb 0x22d409a874b00b2 0xc6440787990f72 0x26645f982f30712) (w 0x1dbc4da899711ea 0x177c2e784cb0e16 0xd445e381b70b6e 0x1cec666850d182a)) (q (w 0x2a1c2c6834b06a6 0x31e025805300ae 0x31c2e985dd1829 0x14c025862300ae) (w 0x14e1a284ca8097 0x322a02ac5e300a9 0xe6c265405785b2 0x203c3cd8d70818f)))) (q (q (q (w 0x28746be82290832 0x1c241be83870cd6 0xa5c1f4851906f2 0x1c844bb896912de) (w 0x25c421c811705e6 0x39e3b6897281c3 0x6c42658b5b121d 0x23bc1fe839d039a)) (q (w 0x16a463f82bd057e 0x315c36085a30bb2 0x259425984d5109a 0x1a6c59586d50d9a) (w 0x24b44bd834910d2 0x25cc02d845f006a 0x177443440e781ce 0x574543829682bb))) (q (q (w 0x2a1c070415d81ce 0x16c01a89750a62 0x132c1a4896501ce 0xa7c42640e1869e) (w 0x243c30388b11cda 0x39b4426416b87ca 0x25c40f58bab1752 0x219418c8b8911de)) (q (w 0x343440a881b154e 0x3844b7858902d6 0x132c179815d12f6 0x25d41a4834f12ca) (w 0x386073805b006a 0x2ada073c5191c31 0xf545da415d8fba 0x5f20b5c39b0602))))) (q (q (q (q (w 0x4e20bec1e705da 0x1c5c6cc419b80c6 0x1c5c0878896836b 0x25c43b588a2837b) (w 0x325a0f3c0e112f2 0x14342c086470ff6 0x7e6070897903ce 0x87629188ad1011)) (q (w 0x25bc381882b12f5 0x243c1e6892d043a 0x79c28685811822 0x3844bc808712ca) (w 0x7e40f588ef036e 0x12246848078810f 0x100c30a844518e6 0x14340f38581010e))) (q (q (w 0x79e072894c810f 0x132a0fcca9f0995 0x178472840f781ee 0x25ea10ecba9109a) (w 0x259c4b8805f0ede 0x2af2121ca8701c2 0x1dcc4bc425d8a0e 0x386c65742858486)) (q (w 0x79c63082978d36 0xf346258991129a 0x181c47788cd021e 0x8744b681eb03da) (w 0x87c67a808712ca 0xa144b3876b12f6 0x24aa043c24312f2 0x1a843ad83911066)))) (q (q (q (w 0xac210ec92d0bc2 0x16f46f08495036e 0x18e41fa85b70b92 0x13144bb896911de) (w 0xa142f28d34850b 0x22a445087bb14fe 0x18540f384fd0e6a 0x87c4b2870512da)) (q (w 0xa1467a884c850b 0x1c443b98967043a 0x21c2bd896f0b02 0x17c4b8824312f2) (w 0x90c4bc876b12f6 0x21c3b88972810f 0x25e407086de843b 0x21e0438973043a))) (q (q (w 0x132a070c3030995 0xc94265421d874a 0xa1652b84ca8487 0x132a07dc30b01f5) (w 0x3b426540f381e6 0xa7e19084ca81db 0x132a158c3430995 0xc0426542bb85fe)) (q (w 0xbfe1ca84ca85b3 0x132a107c20f0995 0x85c26542138426 0xc06185835c842f) (w 0xd5a181c30b06a9 0xc2c10c43098616 0xc7618e84ca8433 0x132a190c3a90995)))))) (q (q (q (q (q (w 0xe4c2654325874e 0xd0e41184ca867b 0x132a1a2c30b0765 0x3ac265434f9546) (w 0xd4652c84ca81d7 0x132a1aacc090995 0x2b0c26543579802 0xdce54c84ca86bb)) (q (w 0x132a1bcc30b1909 0xc2c476438b99ce 0xe464a284ca871f 0x132a1c9c6510995) (w 0xc2c07f40f981f2 0x9c6185827081ff 0x132a1cac30b15fd 0x1514265439997da))) (q (q (w 0xd9e18583668737 0x132a0cfc30b033d 0x29ec265439d9a46 0xe961858c2a873f) (w 0x132a1d3cc770995 0x8ec26540dd81ba 0xea618587468477 0x132a1d9c30b14bd)) (q (w 0x28426542fd85fa 0xf5618588508143 0x132a185c30b1c91 0xc6c26543e39a4e) (w 0x5ae0b584ca8637 0xfa64fd803513e9 0x90a1f5c1131b99 0x58c067829101c2)))) (q (q (q (w 0x2cc68d83f70fe2 0x81418640e1895e 0xc3414e8db482c7 0x115e0338c028877) (w 0xc3410187510cb5 0xd8c167447386ee 0x5c4581824f1842 0x1f1451b87eb107e)) (q (w 0x4f43d987b10f6e 0x108c4f2868100d6 0x27fc0e68473082a 0x28cc14e89f10bba) (w 0x252c5018377103e 0xd450082250e42 0xccc47f85bf0b6e 0xd4c4b88af507ca))) (q (q (w 0xe542a0873686c7 0xd4c57a845f18fe 0xcc471f8a0e872b 0x1b94332447385e6) (w 0xd8c1ca805a88eb 0x11fe1018420872b 0x11fc255c7a300b5 0xf9419980351402)) (q (w 0x20643f5835312e2 0x108414382188997 0xd4c57a80350036 0x13566f38bbc8037) (w 0x280c1bd84cb08e5 0x280411287211396 0xf9419985bf006a 0x6c1a9897115ea))))) (q (q (q (q (w 0xd8c1ca84d48037 0xe5623a853686c7 0x27c223ac3a309a9 0xde42db85eb0a6a) (w 0x29fc20a835315ea 0xd8c1bc44cb902a 0x2bd440a84cb154e 0x17ac4f8437986a6)) (q (w 0xccc57a8a9106c6 0x1fac25544cb87ca 0xccc26584ab901a 0x28041a9897107ca) (w 0xa9a265cd37006a 0x44c26584d7878e 0xde458183310212 0x2bd417989cb1406))) (q (q (w 0xf9419982250e42 0xd4500835312e2 0x6e1bb801a86f3 0x2a9c23a83630555) (w 0xd8e1bc8af5102a 0x11d447f801b0619 0x2c0c1e382a706f2 0x44c4e58a030212)) (q (w 0x2bd417983630662 0xd4c4b882250e42 0xf9419980351402 0x42408982a70956) (w 0xd8c5818331078e 0x2bd417989cb1406 0xf9419982250e42 0xd4500835312e2)))) (q (q (q (w 0xd4c25589708037 0xf9419980351402 0x1b54258865a854f 0x44c26b82a686c7) (w 0x28dc58183310212 0xbcc4e58a03100e 0xccc112872115ea 0x28041a9897107ca)) (q (w 0x1a741b142a7806a 0x2c0c26b831286c7 0x424112872105e6 0xddc18843798226) (w 0x1fac12782c30802 0x280c12583791032 0x1c2c11289cb1296 0x1ac01a8a010d02))) (q (q (w 0x7741a9897100b6 0xa9c18c88ff0a5e 0x2bd4179801b1412 0xcc200dc3e50666) (w 0x89439082f304a6 0x28041f283330036 0x25c402d8af5006a 0x694198401b86a6)) (q (w 0x2c0c1e3847284a7 0x1e8c153c207040a 0x201c4068a370fd6 0x4c0068acc8667) (w 0x11ce0f5890686f3 0x37bc5d58e390c8d 0x350a23ac2510b02 0xe32255c57b0a46)))))))) (q (q (q (q (q (q (q (w 0x307c4f644cb8f52 0x136630a8ae889af 0x13762d184b31155 0x150668180ef0931) (w 0x2a1c29d84c115d1 0x5e42ee85cf0bb6 0x150e29a891c8983 0x15162e885e1106d)) (q (w 0x31a22a9c1df19a5 0x207455c832d0dce 0x27f22b3c8a9113e 0x28e45fb45839816) (w 0x43c17981c30662 0x8945438af513e6 0x1c8402d835312de 0x90a198c03513ea))) (q (q (w 0x108425b86f91b42 0x263c18b8bbd051a 0x279c1468a128b0b 0x362146c94f136e) (w 0x41409c40d98192 0x20dc1918bf28b1f 0x1c842b343239272 0x10944834567844a)) (q (w 0x16665568136884b 0x1c345538a7f1a91 0x2ea472e86468b3b 0xcc14982188b4b) (w 0x1bc465386530a96 0x330c24540338dde 0x23fc0c38a088b63 0x61e1bb83810706)))) (q (q (q (w 0x27fa2e2c01b140d 0x6c4da45c98eea 0x26d44bf85c48c0f 0x187e02f897e8c13) (w 0x2842312c05f140d 0x1a6c25c4627889a 0x1132314c5f115fa 0x16c317463395da)) (q (w 0x117c3198a111426 0x1dac509462f8a1a 0x18bc31ac7710c67 0x9c03c8a830dde) (w 0x18a429285d515ae 0x12cc286851109f6 0x18be21184870902 0x108c2998e5f0c51))) (q (q (w 0x177434245338a76 0x18de3b886330a77 0x5c12c84db0da5 0xa414980fb0432) (w 0x1bc4653865315ae 0x110c28684230dde 0x1e231dc7430bb6 0xf540f68ad7004e)) (q (w 0x108c648897d0c8a 0x103a328c7430a1a 0x345c23e8029002e 0x1b4a23ecccb0c9a) (w 0x932065c6450196 0x14ec31d847d0ca2 0x1d0c22185db0ee2 0x2b5a23ec62f0c6e))))) (q (q (q (q (w 0x108c03b802707aa 0x1304299863287ab 0x189a23ec77108fa 0x130429984c1164a) (w 0x9645d9453388fa 0x396c26d8d5d0432 0x388422e847907aa 0x966299862f0846)) (q (w 0x9642238ae91cad 0x17c23e862f1446 0x966299847d140e 0x288c72d86511799) (w 0x96468b846308ba 0x14cc23e862f0846 0x12c0198aec84b3 0x396a019c42308be))) (q (q (w 0x11e426d80331576 0x96401a8e2108ba 0xce211862f0a66 0x1c45ec87430be1) (w 0x2b5c46a830b0df6 0xcc00383b30752 0x312407d40078846 0x151c2a786fb0a4e)) (q (w 0x4a003c423000e 0x10445ec80711626 0x113c37d8525071e 0x108c665854716be) (w 0x13ec3f24033800e 0x149c1e0838f0822 0xeea038c4231996 0x1e212cc01309f6)))) (q (q (q (w 0x1204573851104b6 0x3bc2078413090e 0x964665807115ae 0x1c01985e90bae) (w 0xf542d840718846 0x1c01985d700e2 0xe6424e40078846 0x115437d83c104b2)) (q (w 0x332c07b8a8f15ae 0xce2118007074e 0x12042a3850d0c51 0x103c24c849d0822) (w 0x108c00383a71996 0x141462c40338066 0x1bec1a8407184b2 0x1c401940ef8732))) (q (q (w 0xce00380ef0846 0x397c22186350c4d 0x2682038c0330846 0x1c2077c4770a5e) (w 0x2b9a038c6ef0e6e 0x149456b8071053e 0x18d2003c0070066 0x15f430f80070b0e)) (q (w 0x14941e04033800e 0x1a6c31a40718a4e 0x161c4258a1084b3 0xcc2be858b140e) (w 0x212c5034007800e 0xa7e1f089be8067 0xc2e10d82251c3d 0x8e21a1c8850685)))))) (q (q (q (q (q (w 0xe3426582d50162 0x88456f423983c2 0x2cc013828a85ab 0xd4610982428517) (w 0x22604480f30321 0x195420a820315a5 0x1ba41e440f38ca6 0x11643fb42998532)) (q (w 0xe3e37b856f0c7a 0x33021d3c76f01b1 0x8c104851b082e 0x29fc6c285370a6a) (w 0x308c41542099142 0x2b042db8a468753 0x37f21ddc705079a 0x6e41dd899d00d6))) (q (q (w 0xf063888705010e 0x34540da806b1339 0xea41e043c98372 0x87c05643a9843e) (w 0x84c20543c18e62 0x144c22443d58d52 0x1fc2205c8c7121a 0xf564c78bd307aa)) (q (w 0x10464c784151882 0xf5659583d50801 0xf0420a898f17a6 0x34540db81c90816) (w 0x1c14043806b0d06 0xf521e0c3a90e22 0x250c05683d5931e 0x87c20a81e51186)))) (q (q (q (w 0x20ac48d440b8e62 0xf041d4840b121a 0x102e35b8d1e8753 0x22a40dc881d0339) (w 0x347c20581b511f2 0x24420cec2f3021e 0x18c42b7440b8192 0x1d543ad86ed0dee)) (q (w 0x29e67a80a68847 0x150a0bac00902e9 0x1ec453f8a371a1a 0x105402c81350f66) (w 0x111e1a684810912 0x3c22380790911 0x6dc2db81750032 0x24bc2018c11020a))) (q (q (w 0x111427c857704a2 0x130419386a7014e 0x544b1400f8b02 0x5d421180190e9e) (w 0x15dc128892f1822 0x1604193844509f2 0x255c5d14019801e 0x3c00c80a70bc2)) (q (w 0x662b0800f8b02 0x6e2d5805f0035 0x17fa007c00f0032 0x3c2c385dd131e) (w 0x161c221819e8033 0x273424180fa814f 0x1bdc293836d034e 0x20242218cb7014e))))) (q (q (q (q (w 0x17742c380191996 0xff418b400f801e 0x189200cc5dd11c6 0x158400c85890af6) (w 0x6c00cc0190af6 0x29e1538a908037 0x13f434d895b12c5 0x2a1c4ae81a7815a)) (q (w 0x2f4a00dc01b064e 0x69a1b6c00b0862 0x641b68731064e 0x6600d800f092e) (w 0xba44958cf516ed 0x3244f28a87015a 0x2b9200dc019064e 0x2794291857b19ea))) (q (q (w 0x6c4f141a780be 0x6e00c800f034e 0xba4495800f0839 0x69e00d8683010e) (w 0x24ac0d38cf5160d 0x21c33e801905d2 0x67a0d3c01b0d06 0x69a0cfc57b19ea)) (q (w 0x6c341808719e6 0x22ac01a8b06834f 0x24ac216843086db 0x1d4c5958de90e7a) (w 0x2a1c34d895d1cba 0x3c00c81a7033e 0x16ac72e8b2c883b 0x17842e8836c8847)))) (q (q (q (w 0x10b60438a470d02 0x69c20e842306a6 0x171200dc0190036 0x184445541a780be) (w 0x108e17480ac883b 0x33d416b892b1155 0x644ae8e5d05de 0x71a0d3c1a7150e)) (q (w 0x1784350875b06ee 0x1c5c39a88a90f32 0x110e0d3801b0e0e 0x28ca222ccf513f1) (w 0x1cd445487991aaa 0x69c00d87070e2e 0x34b40ce8378888f 0xf943a284470ba2))) (q (q (w 0x1c1c38b801b0032 0x1054210419d834e 0x113e2db8535088f 0x440fe807b04bd) (w 0x100405687f10016 0x1d6c3218d0f0d92 0x79430b844f1bca 0x2a441bb8203033a)) (q (w 0x1cc400783271466 0x228453f88a90f32 0x6c38387170e6a 0x110c222840b034e) (w 0x244200dc1a70032 0x69c00d805f033e 0x12d43ad40198032 0xd34043401b8bc2))))))) (q (q (q (q (q (q (w 0x6764f1868300f7 0xd344f18d4d010d 0x24740f284f2833f 0x67c4c883b7079a) (w 0x2bd44fd819d128e 0x6760078019131e 0x16141ea82170861 0x79430b801b128e)) (q (w 0x367c0ce810f123a 0x6e00c898f001e 0x6c00c85dd0f4d 0x18545c9838e8037) (w 0x27520cec6f70dda 0x128c2078b65118a 0x1a844ca800d002e 0x1d6c37686f7033a))) (q (q (w 0x263c007832706e6 0xeea0ceccf50032 0x37441bc834d0372 0x6457a86151cba) (w 0x17842f28cf50036 0x4cc6bc419f833a 0x4c00680170946 0x7fc0fd82428267)) (q (w 0x15ba0d3c49d01fa 0x2ef4376874d0836 0x64295898f07fe 0x67c0998ba909fa) (w 0x3c67a819d0bc2 0x38c5de41fd864e 0x644c781fd034e 0x4cc2f2801b0a62)))) (q (q (q (w 0x33d40ce85e1033e 0x99a071c327001e 0x2c0ba8e591656 0x67c09984fd01c6) (w 0x178467a800f064e 0x1a0c6e340e3833a 0x1c740e78b9b0e0a 0x21c72e8dd116ee)) (q (w 0x30441a68ba90a26 0x6457a80e303ca 0x179467a800f0036 0x312a071c19d0bc2) (w 0x23940dc83cd1386 0x4ce483892713da 0xe420bac0190699 0x643d3419d8032))) (q (q (w 0x85c5fe8132833f 0x1d342bc8659020a 0x1bb42db86f50dee 0x11fc3d14133977a) (w 0x10540998451142e 0x16dc3168e5d0a6a 0x1edc53f87eb033e 0x241c0e4813d0f66)) (q (w 0x1ac071898f033a 0x2bd4472808713da 0x3c00c801b02ea 0x285c072842c81c7) (w 0x4ce4f680870d02 0x125c01280b504f1 0x84c52e82fc804b 0x1bd439f82e1004a))))) (q (q (q (q (w 0x4e2012c98f0eaa 0x43c0dc8ac11c4a 0x25741db87f1124e 0x3f4145815e816b) (w 0x38206fc49f01be 0x30a40dc892717fa 0x37c1218203042e 0xb0c17082d906ea)) (q (w 0x1d3435480b50802 0x16dc2f28907004a 0x127c30a84ff0c86 0x257400d8531131e) (w 0x7b404389ed00d6 0x2bd40ba813301c6 0xc5a012c00f0032 0x2bd44c780251cba))) (q (q (w 0x1c1437140258032 0x29fc45487bb0b6e 0x1a0c00d8b5d1142 0x9438b8175010e) (w 0xf0429a40b5898a 0x228453f80b5120a 0x5d4043868316ba 0x17942db80250e2e)) (q (w 0xea429a40b58036 0x37e2f288fb0b6e 0x29fc45081e716b9 0x6c00780b501be) (w 0x2d6012871702ea 0x29fc0e784110a69 0xf2445081c906f2 0x1ac3418b5d1a2a)))) (q (q (q (w 0x174405a8b771ba2 0xc9c2db85e50bc2 0x5d4043800f0032 0x6c01287050e2e) (w 0x3e00c898f062e 0x642058af50b55 0x3e007801b0a62 0x322a00dc0710a99)) (q (w 0x362012c0b30a02 0xac404340b58eda 0x424089878281bf 0x38e633899e81c3) (w 0x3f63108a451211 0x268c4cf80031341 0x1b6c3748b188267 0xf94193830282bf))) (q (q (w 0x13f41a141758482 0x1a6c55088691312 0x67612081751296 0xa1c55d864f0f2d) (w 0x5d40ce84fd0686 0x252c34d88691312 0xd4120800f136a 0xf9c2dc88dc82eb)) (q (w 0x61c519880f0f72 0x1a6c67989f1060a 0x26d40ba80870096 0x1ecc70e404b801e) (w 0x16dc2f2859d11fe 0x31fc434806b06ee 0x1cdc4f8858d13ca 0x21c394805317de)))))) (q (q (q (q (q (w 0x268410f89b50696 0x1e8a025c5c90096 0x31fa0bac06b170a 0x83c0434187863a) (w 0x12e0258606833b 0x228203fc07f02e5 0x159c5ae419f8b3a 0x27ea0d3c67d0e2e)) (q (w 0xc1404341cf800e 0x7f63bb889283cf 0x20ca0ffc9c706d9 0x83e36a87550e7e) (w 0x7242d4865f1cd1 0x1cf430d88df0ea6 0x263466b8d630a22 0x19f44eb89e70d36))) (q (q (w 0x1aec35e8a0b11f2 0xaf415f87170d0a 0x343449082f30566 0x24040e38807146e) (w 0x268c4c783770746 0x187430d8d6284cf 0x6bc0578e36850f 0xb8c14d428b8366)) (q (w 0x334401a8a008563 0x2cda170c3270e42 0xc46d42fd83ae 0x332182c8dd11ca) (w 0x70449340498092 0x7060e58906819b 0x257218ec0530ee6 0x874044434d8ee6)))) (q (q (q (w 0x27721b9c28b08da 0x320419e80890092 0x37bc1b988210122 0x144c15d833f095e) (w 0x6a46f7818c8093 0x23c1728a2d1866 0x144c1ef8dcb067a 0x2446408278831b)) (q (w 0x1244108a2d1aca 0x27743ce828b015e 0x1260c685130112 0x2c43ef80911041) (w 0x226289833d14aa 0x2cc3ce8b1d00ad 0x178c6f78821095e 0x3b40c540578a26))) (q (q (w 0x22402b8049029a 0x6dc3b988e5031a 0xd340e9831d00a6 0x1dcc508404980a6) (w 0x1260eb80530092 0x14c02487730199 0x325466c8ce88093 0x2261a9808680af)) (q (w 0x1e42076c5130da5 0x21b43b38953006a 0x20c5c40d010e 0x21f40c5840d1996) (w 0x16c3b789388003 0x62c22f800112ba 0x19ba000c40d10fa 0x62e2068cb9150e))))) (q (q (q (q (w 0x63610f800f10fd 0x24d43b5834912b9 0x63443d840d0002 0xd4c3c840018316) (w 0x60c6887b0002 0x104c5a8876f10f5 0x10340008939183a 0x16c3bd89388003)) (q (w 0x21a0c5c43108be 0xd241a9887f0ece 0x2c9443e877b10ee 0x44498ccb10da) (w 0x21ec01a8891081a 0x62c2098c1d16a2 0x104c5a8820110f6 0x4449840d183a))) (q (q (w 0x6a63b888928317 0x60c589dd0002 0x6a20c5c87b17a6 0x21ea0c6c87b031a) (w 0x17c43e41d399ee 0x63445580011aee 0x62c24c849d0942 0x263c26a418d90f6)) (q (w 0x40e9818d01f6 0x17c43d418d90f6 0x2c943be89dc83a7 0x63443b8d011126) (w 0x74c43e887b0002 0x42098a80831b 0x1c8c17041d390f6 0x80602f804a83af)))) (q (q (q (w 0x212a0c5c0150315 0x2e3406c428b8ee2 0xb9626984dc85c3 0x38fa143c617050d) (w 0x9d43ec431d8e3a 0xcf638b8a5084eb 0x20aa1a6c55701b1 0x182c22443539972)) (q (w 0xdd624b857486e7 0x14fa0bec50b02f9 0x3a0406c43798e2e 0xea61d58c36871f) (w 0xdc2028c6bb00a1 0x1c3457543718d0e 0xf063438b448777 0x1dfa1e4c70d1989))) (q (q (w 0x31c11c43d58e2e 0xffe06384ca8473 0x16ca1eec3dd098d 0x140c06c440b8e2a) (w 0x32e28980ca881b 0x14da1a1c7510685 0x103e28c80d90e12 0x21a16ec2dd010d)) (q (w 0xb9c04342df85be 0xba6174808685cf 0x21a1a5c34b010d 0xbac0434347868e) (w 0xb4e169808685d7 0x21a12ac255010d 0x1b4043407380e6 0x8c6118808680db))))))))) (q (q (q (q (q (q (q (q (w 0x21a119c233010d 0x8340434235846a 0x8461088086841b 0x21a03bc077010d) (w 0x97c043425b84b6 0x8f6120823c810f 0x86211fc241047d 0x9041ad42198482)) (q (w 0x1e6120807884bf 0xc0203ec24100f9 0x90405643018482 0x9061208302815b) (w 0x74a181c70d1691 0x10464ee835b8ed6 0x21da216c19d0cad 0x74c04484318ef6))) (q (q (w 0x12742508a871ac6 0x110e1ad89dd0932 0x110c10c8af50861 0x194c32b8d630526) (w 0x104c1ad89dd150e 0x128424c81d30002 0x1de44ee4443893a 0x195c1498218888b)) (q (w 0xf9418042938ca6 0x110c0fd86568603 0x151a0fdc4130002 0x7ac73688e300e2) (w 0x1cda221c0010bbe 0x11562a584498de2 0x110c07d84110002 0x1de422a89dc8887)))) (q (q (q (w 0x21dc00081d301f6 0x11245eb40fb8886 0x21dc222800101f6 0x104207dc1d30886) (w 0x6a407dc0fb0b12 0x277414980888353 0x104c00088770352 0x3ec44981d30ef6)) (q (w 0x1c2c1df83b081f7 0x74c1c181fb10fa 0x6a41a5887e8353 0x7f20d4c08910ee) (w 0x7ec43e81d30006 0x32a001c0fb10e2 0xa4c0d440cb9922 0x104c000800313ba))) (q (q (w 0x120406580788007 0x16340f3848b165e 0xd400180010a1a 0x1d9c029887e80f3) (w 0x1e443680030197 0x10b401a88910aa2 0x600184130002 0xc065800303cd)) (q (w 0x10c203cc0351122 0x4449807900b6 0x21f2000c9dd03a6 0xd6c000c00103f6) (w 0x32e30c88ce80f3 0x1ae462589bd0da5 0x177c565890909fa 0x2b3c4e085db0b9e))))) (q (q (q (q (w 0xf3471140fb8bbe 0x6a636c81171b06 0x1a0c39a8d931151 0x1b642d68439045a) (w 0x4844a0855919da 0x211c3f1855b17aa 0x45c71e83270172 0xcba0e9ca370e2a)) (q (w 0x1c5408b86e90eca 0x190a0e9c1d3146e 0x4e207dc1b701f6 0x3ec28988e700ce) (w 0x3ee5df8a191426 0x4ea0fdc00713dd 0x7f608b840b1326 0x3642fa899301f5))) (q (q (w 0x282408b85d31446 0x1ec43dc87d0845b 0xdd456542938e2a 0x24a407d86190c26) (w 0x1cd40d486350ee2 0x286438a80d9158a 0x3ea0d4ca090ece 0x282406c8a130196)) (q (w 0x129414580cb9252 0x156c1e6843503a6 0x227c51a8ced0ab2 0x1cc450f87670352) (w 0x3ee50482930e2a 0x33a40cd8de3113d 0x157a0d4c2930e2a 0x33a40d4889f0872)))) (q (q (q (w 0x1c5407d824d00f6 0x66c67840fb9412 0xc4a020c0410872 0x1fe20d4c139003e) (w 0x6a43c68a1f078e 0x33a445487990e0e 0x74e4ef8a090e2a 0x277c102804103f5)) (q (w 0x294a020cac51412 0x1c1c526804103a6 0x227c51a8559188e 0x2824149871519d2) (w 0x74e21c81fa8083 0x15645628041045e 0x311c4ef87850fc2 0x227c51a8a4d0352))) (q (q (w 0x33a445487990e0e 0x10650482930e2a 0x74e56281d31411 0x1fd413e869503f5) (w 0x74c678822f06be 0x20745628a1f061e 0x1f843c385590fde 0x6a462389df0f0a)) (q (w 0x1c1c44f8a35149a 0x1c5467488a90f32 0x1060208a090526 0x1a0c0d4c3470499) (w 0x19fc0d441d393de 0x1c56283611432 0x1dcc53241a983a6 0x74e0b28a230c46)))))) (q (q (q (q (q (w 0x8fa0fdc1c9080d 0xadc027882f124a 0xf6468881b3068e 0x1cbc0b28a23049a) (w 0x185c37f812f03a6 0x34a0e9c9291356 0x8be04582dd00e6 0x34540e583471381)) (q (w 0x282438a827d8e0e 0x242406f81651446 0x8bc057818d060e 0x8be56281e3019e) (w 0x9e40ab827d0715 0x21ec1838909045e 0x2b144b08073024a 0x28240b28a230e2a))) (q (q (w 0x16406780af0162 0x1f2039c1e301a6 0x176c00485271012 0x63434e808c8013) (w 0x2bc56285db0012 0x56c3a085b48013 0x1c456585cf0c26 0x2b144b082790012)) (q (w 0x6a004c0b30162 0x9c6ac86590d56 0x34c56280290056 0x1f402e887a8037) (w 0x1cc0048ac50036 0x33c05980af01a6 0x33c059881103c6 0x6a2004cac503c6)))) (q (q (q (w 0x32343c6401b846a 0x2a342338780804f 0xec00287bf0296 0x13b4042400581ae) (w 0x142fc82610c56 0x33e458b84ad1336 0x28cc3cf880f1566 0xec09187830f0e)) (q (w 0xeec2ce87b3027a 0x29bc519400581ae 0xec002812302e6 0x35c2ce87b3027a) (w 0xc543748a84800b 0x1c3400f8021003a 0x215c405898a803b 0x7400281710f8e))) (q (q (w 0x1c342ce87b3027a 0x202c18e8ab6800b 0x763e187c7146e 0xe141bd88171479) (w 0x17e435a8768803f 0x8667c84ad0606 0x2c0c174821b010d 0x8442e881d063a)) (q (w 0x164101801f117a 0x36e41e58787027a 0x7e1c089bf0f1a 0x203c45b8ab30041) (w 0x7c1894029900e 0x1e346dc83cb0052 0x8200fc70d0f0e 0x205440e8a7f1182))))) (q (q (q (q (w 0xd404489b88043 0x2c0c114831d003e 0xbcc38e83810042 0xe143fa83cb0ee2) (w 0xaa43b4401f86f6 0x214c40e88b71606 0x123c2cf830310ba 0x7c0b7814b0922)) (q (w 0xf2c3de871d003a 0x761bd83850fea 0x17e404280c30c55 0x1d74315401f8f42) (w 0x21cc0b7801f0952 0x14dc42e8a7f0f96 0x4f400e86e106ca 0x763de83850e1a))) (q (q (w 0x2a9c51b8a3d0625 0x1f5c00e87b30f62 0x44c17989d101c2 0xe141bd870d0212) (w 0x1cf41d1820a803b 0x73400e8004803f 0xb4c13c401d821e 0xe0c19b402185be)) (q (w 0xae30a841c8053 0xee36b8ca3065d 0x17634e84290cb5 0x912039c5231b19) (w 0x1a745dc86d505d2 0x17c4f7850706ea 0x10a4039849b13ca 0x1b5203ec5870bb6)))) (q (q (q (w 0x1de44dc808585d2 0xdd434e88430aaa 0x10a4039849b0a0e 0x1a0c33e85870bb6) (w 0x126c1ba407d80fa 0x239417586d48187 0x203c3dc80d787ce 0x141c4df8383061a)) (q (w 0x1bd43a98a23010a 0x1a74101819d0972 0x285c340850700ba 0x125c03e89ed0186) (w 0x16242c385db0936 0x141c34e808480fb 0x2be057823e81c3 0x161c4f68767069d))) (q (q (w 0xf82091c589142e 0x2f42017c02f0432 0x7ac0c181771afe 0x19646ac802d0136) (w 0x198a016cdd5005e 0x1abc324845718fa 0xa4436889070cb2 0x130c01682e30132)) (q (w 0x257403e88e50a0e 0x1d9c4d484390546 0x285c2c389ed01c2 0x176c2148073140e) (w 0x8fa016c69d0b12 0x10041d9833f068a 0x356417683e1074a 0x87c32c86ef0dfa))))))) (q (q (q (q (q (q (w 0x864091402f83da 0x2440498dd5005e 0xb4284808d0986 0x3843b389a90d3a) (w 0x10a40398a0712ba 0x285c2c389ed0bb6 0x17c446402d8b12 0x176c2148073140e)) (q (w 0xb62c4802d137e 0xbe0698045019d 0x1e72016c0c30059 0x299415c404581ea) (w 0x29aa039c6231252 0x3284659407d8c2e 0x24e00389e6811b 0x398204ccce50749))) (q (q (w 0x2ec4509409b89be 0x236291808c8187 0x5340a788550001 0x2a82000c1af0366) (w 0xc4c50983770406 0xa617980290622 0x36f2069c37d1aad 0x1c7c08a844110b6)) (q (w 0x49612c86d48247 0x19fc50583730c69 0x4920a6c773136e 0x1dcc4db814d05d2) (w 0x1b34133806e824b 0xba40a6c69b1b5a 0x2a020abc45f0252 0x207c3aa41658c9a)))) (q (q (q (w 0x24820b7c6c30d76 0x35fc1db87f11582 0x16dc57c85a913e6 0x8cc13c881f05de) (w 0x5bc36681030d46 0x253c00f89010392 0x344a00fc73d05d2 0x55c225801f02de)) (q (w 0x1a14094873d1346 0x26dc399894f0c6a 0x14146b1845f0ee6 0x49428888df09f6) (w 0x282c0b28634803f 0x217a00fc01f0cfe 0x18d4342873d02de 0x26dc4a7867f1416))) (q (q (w 0x13ec2828d630ee6 0x168c5204157824a 0x1a14294873d109e 0x18d427d85051ac6) (w 0x117c31a8129029a 0xba4092801f08f6 0x7e3b989b702ae 0x1b346b1873d02dd)) (q (w 0xdcc34d80e515ba 0x282c32686350d0a 0x279c341867d05d2 0x1dcc4db894f003e) (w 0x20745b5807a803f 0x49638b87351152 0xe6c09d806b0339 0x240437a86f90372))))) (q (q (q (q (w 0xe4c34d8317177a 0x1d1438289f3051a 0x39418d84b8829b 0x193418b8dad063e) (w 0x1cac4c7869b1a42 0x26440a681251416 0x1a141f283cd021e 0x117c1464125931e)) (q (w 0x5364c7874507ca 0xd6a0abc4d10835 0x15e41ce812d024e 0x2be40ab86ed0dea) (w 0x1a6c18b8b2b177a 0x494490898f129e 0xa1a0b2c6850a46 0x263c342816518aa))) (q (q (w 0x83a0b2c1251242 0x253c350875b0966 0x20cc0ab416f931e 0x1cf439f856f1ac6) (w 0x253c3aa86ed0dee 0x5bc143869b02ef 0x24840a681650b26 0x1a14398898f024a)) (q (w 0x1a6c227875a824b 0x28cc54883770406 0x22a44508a7f0f32 0x920a6c1250542) (w 0x49c46f889303c2 0x279c2bc8457025a 0x5dc419857d02ae 0x2be4376873f050e)))) (q (q (q (w 0x148c3ad87550bce 0x1a6c4a780691202 0x5344f981c706ee 0x1eec3cc8d0d1242) (w 0x49415088a9103a 0x93a012c685003e 0xb3c56f8139007a 0xa7403585bf05ea)) (q (w 0xddc40f83470622 0x1e6422b88df1882 0xa8445487bb0fde 0xf6403481291202) (w 0xf944a78a0d139e 0xd642bc403d8e0e 0x6e47328346824b 0x1c4401e89210e0e))) (q (q (w 0xf467b8900807b 0xf64d181291346 0x361429a8203088d 0xa846e088a114fe) (w 0x7c012803d13e6 0x1e641e2859c824f 0x254445488a1082a 0x49c1bb87110542)) (q (w 0x9400f803d13e6 0x18d401289a307c2 0x9653f8298803f 0x62a00fc01f0d21) (w 0x33a201ec00b0022 0x36b418f4127833e 0x2cac34d82d1062e 0x53626985788253)))))) (q (q (q (q (q (w 0x37b2092c1570249 0x263c3aa41658466 0x7e3b8801e82df 0x22a440e822515e1) (w 0x1e20bbc89f1572 0x360068013002e 0x2122009c5e10ba2 0x843298b511256)) (q (w 0xc5c520836b0dea 0x5e34d8745007a 0x30120c1c1b71cc9 0xfd46a6818b8dca) (w 0x29fc55c82090a6e 0x228444f83850f76 0x49e67481271152 0x26cc007821f133d))) (q (q (w 0xddc20a8950831b 0x22a43cc83170556 0x26c433e819f99d2 0x343c30b89148353) (w 0x345446981b70372 0x5c204806b03f6 0x1c1402f897f062e 0x1dcc4d8801f031a)) (q (w 0x26c44dc867d0352 0x1c4400f8773031a 0x34fc0cf87a68353 0x6340d4800f043e) (w 0x67e388801f0ee6 0x49e33e8705024d 0xf40ce83431541 0x62c1fa41a98e8a)))) (q (q (q (w 0x29fc55c81390a6e 0x22a4450889f0f76 0x19f4382806b193a 0x124c09381a90317) (w 0x26b44dd89b11372 0x1c443b9818d0c46 0x4c27e84c50b6e 0x1f6a093c01f033e)) (q (w 0x23cc0c581a90e0a 0x2e44ce8d3f134a 0x49c007821f02a6 0x179400984c509fa) (w 0x17c388819f0b6e 0x49e00f8773031a 0x29dc01bc0370431 0x5c3268d21195e))) (q (q (w 0x62e00f81270d36 0x1aec34d8aaf0141 0x1d1401e818b073e 0xc7c02f897f024e) (w 0x18fc5f940a1824e 0x25fc4978cf50ee6 0xd4c00f80a100be 0x1802093c01f0142)) (q (w 0x238402c818b882a 0x160467a818d0646 0x1d1401e85450bc2 0x2840098251036e) (w 0x7c3b9805f12fe 0x7c0508353024e 0x17744458e1a8143 0x49e2bd8cf51a02))))) (q (q (q (q (w 0x7c02f897f0142 0x1a7c16f86d48143 0x144c53a846e833f 0x144c47341a989ce) (w 0x82e050824c8413 0x10040db81b514c9 0x1c4c17988f906ee 0x7c3118a191356)) (q (w 0x1c1c10583e50142 0x83e25b8642836b 0x86650c81751355 0x28644d589871251) (w 0x24a43898056845f 0x353202bca191356 0x1c1c50c8c9d181a 0x28643b389aa848b))) (q (q (w 0x28d40908040849b 0xde46c082a5113e 0x347c454881d022e 0x4860f58cd28083) (w 0x3a1212cc7310159 0x44001426783d6 0x6d213ec0150016 0x28412441b58ed6)) (q (w 0x12120dac1b50493 0x2845df428d8142 0x4c605081308523 0x82c39884230369) (w 0xa4e1c48a32836b 0x2843b5824b00ad 0xedc13e82490416 0x39b40064057836a)))) (q (q (q (w 0x22c45d4800c836b 0xa662bd81e50d9e 0x239a14ec0a11781 0x82a0dec929037a) (w 0x8e470042a180f6 0xd540fd88e70a26 0xb0c53289290802 0x28641128d5f16e2)) (q (w 0xf9400f8623007a 0x22a43f7881d0522 0x1c440508bbb0e6a 0x92414e82a100d6) (w 0xa8610580570262 0xa82152c43718d1 0x15c03d42a18ed6 0x26043c642a98416))) (q (q (w 0x9ec37482f90ff2 0xcb4195803f0d66 0x1e8c0d381771abe 0x1fbc50f8a19044a) (w 0x207454e88a114fe 0x1ac38887351152 0xa841db82a90ed6 0x2845dd82910172)) (q (w 0xfe14e82490262 0x2eec3b5848d045d 0x185c14e80a102ef 0x38400f828d007e) (w 0xfc30a8611001a 0xfe105801f051a 0xf3408789911895 0x242470b8928834f)))))))) (q (q (q (q (q (q (w 0x8944bf81f90532 0x28400f8a19049a 0x4c4035803f053a 0x1ec3b5820b00ae) (w 0x82a01fc20b00ae 0x10ea02bc03f068e 0xbb4401826706ee 0x6fc0dc88e71212)) (q (w 0x2ba0fcc27d021a 0x1bfc0e98d110162 0x185c0d988a50b4e 0x4140db81f91252) (w 0x82c05082451cca 0x15440a987070492 0x7c01f8327051a 0x29fc4d788a90f32))) (q (q (w 0xa443888bc31142 0x2be3b580570262 0x305c54b84e30d81 0x6e447389090a26) (w 0x1a7c73283f9037e 0x924050801f1252 0x1c4409880570e0e 0x20cc1ec8dd507ae)) (q (w 0x82c01f80af07a6 0x6d202bc76b04fa 0x2be2bd8ba913a6 0xeba0c1c7070305) (w 0x20b40628e79040e 0x125442387ff023a 0x2b1c07484a70976 0x2bc4bf84390a3e)))) (q (q (q (w 0x2ae442083470306 0x229c3dd87ef146a 0x286467488a9113e 0x7c31189df143e) (w 0x1c44098820b0142 0x15c298803f0492 0x82c01f83e10ed6 0x22c430c800c807f)) (q (w 0x10cc0d4819e80af 0x1fc410d810518ca 0x24a41ea833d0c2e 0x21042008d0d076e) (w 0x22a44538377103a 0x9f400f8d1f11f2 0x28414687110262 0xbcc10582e9007e))) (q (q (w 0x6bc234858e818b 0x38042db85a90a6a 0x343422b892911ce 0x203c51b87b91566) (w 0xddc4848a33100e 0x82c00f840104ce 0x3a6050813104fa 0x239c48485130501)) (q (w 0x4765ad81bf0372 0x196c01883f30535 0x24a43f8820d0d3e 0x59430880e9023a) (w 0x38432680e5001a 0x28413e801f018a 0xfc146872b0522 0x26aa062c20b05d2))))) (q (q (q (q (w 0x28406280e9868e 0x6c20340c58416 0x239c5ad80671356 0x3140db81ed14ca) (w 0x82c1f2801f0c46 0xa443888131007e 0x31612c801b8142 0x38041bb85b70b39)) (q (w 0x185c0d980bd1882 0x287c4ef81f91252 0x82436a411d820a 0x24a4419869f037e) (w 0x4741ec83d31baa 0x35340628c3903ee 0x22a445087bb0f32 0x2f0c732864d01ca))) (q (q (w 0xa4400d86830306 0xfc105801f051a 0x1c44098827d0e0e 0x8b43ca401b8142) (w 0x7c31180411a3e 0x284098803f0cba 0x8cc081404192fe 0x242421982670d76)) (q (w 0x9f400f822b023e 0x82c174803f0142 0x8cc0288be4818b 0x32a08ec64d0d76) (w 0x71c734880f0f72 0x188c2008377018a 0xba4098803f0cba 0x2bc070897f022e)))) (q (q (q (w 0x82c00f80a10036 0x1abc07688e6818b 0x1b8409d8769037e 0x47c3068d8308ca) (w 0x206c43287b9022e 0x32e6c0881d1182 0x1fc4106869f1955 0x3141db80cb1252)) (q (w 0x7c057897f0082 0x284388813104fa 0x82c174803f0036 0x6dc5ac8a64818b) (w 0xf9400f8623018a 0x3a405087110416 0x99a062c0a10416 0x19347398c390672))) (q (q (w 0x2424473843305da 0x44430683351512 0x9f401f820b087e 0x28d445487bb12fe) (w 0x1044d58bc3113e 0x6c3888183015e 0x4c40628683003e 0x3d404b40cb8142)) (q (w 0x1bf437d8003067e 0x19ec05d80b70dea 0x99c35d82370582 0xf64396827d060e) (w 0x1742b282948007 0x80c28980090c9a 0x242422b830d11ce 0x2bc20083770006)))))) (q (q (w 0xf6445487990f76 0x1b1433940099356 0x80c10d864d1956 0x241618e79049e) (w 0x26ac39680cb1252 0x2bc45480410fde 0x1a0c03581831786 0x7c388801b018a)) (w 0x4c401f820b0142 0x13 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36889930966756450204000665196936855672),(1,314458295913291669090688847761753140076597),(2,1182071540368354799847419608234572676547715095),(3,1745097),(4,109959485268021),(6,14631420108),(7,139103321989175),(9,139103322218702),(11,9335065932173699252264),(12,1139534413735321653),(14,144295842330121435528249441377823521693700),(15,1835129),(16,102266460979240),(18,126041881028631935878340637),(19,1002834194795884269148148121604),(20,93095552774141806027137077),(21,9150598493086072537208),(22,1013429227465842808),(23,7674638256168252833927),(24,116561655931021),(25,136353804124257),(26,2040039),(27,887303695665373225),(29,841892921859662470311880048662),(30,1335420),(31,15436677241),(33,124824173590529663033212935),(34,614082641537667584993763958904),(35,69823509836049005923197063),(36,100609676443681),(37,139104932773974),(40,1040435979339817095),(41,16711606324),(42,1013428677172764817),(43,68010305574074396729147551),(45,16711688264),(46,14295867556),(47,2072663),(48,153934379532293),(52,9335011874131408052381),(54,79723788034088),(55,1062975969386954926),(56,117112150016204),(57,623989789994720762149854511134),(58,9224385467181551575197),(59,110510113595432),(60,9798992004),(61,12952436776),(62,4564074533375535764944663163912342),(63,10478385691996046229533),(66,129756332302376),(67,792724804889280552),(68,16711688232),(70,609136020532996767301737037958),(73,123159597285448),(76,544758907139085328025107210293),(77,129757339050160),(79,130302598054029),(80,2072697),(82,389300641935207681905832873525591345864708),(83,51513832111009303731326392234739572774),(85,3468379732013882802198),(86,136351656091689),(87,123709488275616),(90,6510272597),(92,1491011),(95,131402243891334),(97,138553499058272),(99,106115556941876),(100,16979255381),(102,1116979577060073505),(105,1387177412491960373),(106,8302034751048126046365),(107,693321384108429078441339920424),(108,8322211925),(109,15384953880132746133523),(110,9335070434673411792948),(111,12281348136),(112,123708817023016),(113,9298113876332685008950),(114,15503909071),(115,35062243361593707395727377),(117,968361341596360756),(119,117659959279639),(120,4612172453921891459101),(121,102770058924566649592520757),(123,117108525670452),(124,7859209280796557885492),(125,41875022609925735040104443650548965398),(126,1135023664799686749),(127,116558702747701),(128,1135044010328981600),(129,130857387475110),(131,1787965338030366724),(140,983027758704023976658424029188),(141,113812943798447),(142,8523296586444704178216),(143,391851654179627039),(144,1013431975707943069),(145,463918595878232071),(146,609137833884810180351634047126),(147,139103322169557),(148,1139537713546404002),(149,8523251546600273862791),(152,13422764104),(153,7896161326732369723446),(160,1013430326641549469),(161,16711868617),(164,389329884951174371177438964367626783047694),(166,74356870952122223957688470),(169,7181353014),(170,138551350796352),(171,129756265242800),(174,122112871358263160182472708),(175,414377898385080342),(176,9076811514592278274183),(177,1387141674136084521),(181,9224241334397867106356),(183,1139548160517480500),(186,3800358072196287201312),(187,623991300856698728981274746921),(188,120960709206217),(190,923344037020311688),(195,1139527267380404276),(196,9335065929974876987549),(197,995403825248731144),(198,1139534415010627648),(199,8302007721203084820616),(204,127008694264009),(205,153936527015941),(206,11073388584),(207,13960060968),(208,11400551742402673942569),(209,7563957791726800871560),(210,20871036936),(211,36573843294902875570020369),(221,4611924736697375571976),(222,5111558452698539970657839271714871),(224,1116978477548445729),(226,127008023109798),(231,136352931709012),(232,108210298305266000844955695),(235,14362271799),(243,16710533160),(244,609134811717835086471494066354),(248,1139534415213011092),(249,139101979811997),(250,4611933745546032029718),(253,36574359943365020426051592),(254,4464580488031405080584),(255,557138912105542943020329926758),(256,16980582614),(261,1572985),(262,11611185192),(263,8302034746649542697120),(264,11074052136),(265,11611185204),(267,11074052148),(268,623991299749632829045701115936),(270,103915459944500),(271,139103321989303),(273,3837283095438648672264),(278,41875022609920597031593124476809044001),(280,100617059360808),(281,127005338427432),(282,127005875298344),(284,547232368628052524075070922804),(285,1139508573870653492),(286,819750800901324841),(287,1035923583015108649),(288,105565330513961),(289,846774597487591476),(291,1013420430030151791),(293,1035934029986414751),(294,76170812957718852141654057),(296,1013428127551529120),(297,4353679326865300570120),(298,11879637032),(299,53332153114679),(301,11074084904),(302,1139534415682797773),(303,136352328237097),(306,8302003220902126739618),(307,68009198652316040866054301),(308,1806001728584532012),(310,105565935476894),(311,328793012924915743),(312,864795044049289269),(313,2150190453584401461496005454520324),(314,8080543201829485658269),(315,262472608284849956897687650308),(316,102266259734690),(321,1387199400644091954),(322,56825417196149820548546612),(323,1004420928095117408),(324,1013416031312355400),(325,16643792983),(326,14363033721),(328,14228070484),(329,11363757346091440709661),(331,1139537713949221070),(332,1013428127954116767),(334,12214804534),(335,1116993320955412532),(337,136354877857879),(338,886396504000112932569573941289),(339,6287839163020258618901046197796901),(341,1387247788216582197),(343,126941269622481847775969294),(344,8707732500884695056524),(346,9150598488138068787264),(349,12282388532),(358,1480779323962796200058799742124041),(359,32038895664264827462058000),(361,11879702568),(362,419247152002725521851694346476899742752774),(364,12550823988),(365,68010047279112320812572822),(368,186922815889437),(370,1117015317967151224),(371,106114751537192),(372,12953460776),(373,11879456808),(375,1139531664957227170),(379,15348808041206825885737),(381,136902620020800),(382,123155771826209),(383,139100906020916),(384,136343804354601),(386,9150598488138068394000),(388,136352328237109),(389,74962182358064795186700327),(390,169328817643556),(395,16980345020),(396,1387177408264028189),(397,626472017524212373508851015732),(400,139100905775156),(402,139100905906228),(404,1022571721747150195295640870967),(405,1396149973036613654),(408,75263565325831590744875039),(409,51343824924000027349897171035970936870),(410,1261030437732663313),(411,1387177408733831221),(413,112713432309933),(416,9335178503470135394356),(417,76472712488368409553420340),(418,1135011021691519029),(419,12953509928),(421,16711606312),(422,1531277205459083317),(424,846774598091571252),(426,869298640253255708),(427,1139542110049198132),(430,68010194789996373361197108),(433,13758759076),(435,7084410015748688412725),(438,981897982155620454),(439,32039744336102602784022569),(440,490934144717930540),(442,127008224485581),(447,136354475212865),(454,869298643609600052),(455,436899747228983318),(456,139103321694260),(457,139102516387892),(458,59489849122829139059260204343613890598),(460,124258303909940),(461,584376011005927966967048994868),(462,1062973771168653364),(463,1139531663682060340),(466,702644564997996597),(467,5839167553),(468,9334845229950213267601),(470,8523220018653901873302),(472,4280036472357084651573),(473,85771907293237),(474,136905708282057),(476,139103389196489),(478,531460493849042975),(480,4021795574921199894572),(484,3468402264857574285334),(488,7637807818416556556438),(494,4989982850318530796942535959953552),(496,12953509940),(497,15503564852),(499,153936527368209),(500,116556286443604),(501,153935319212039),(503,119688268305299409180672066),(506,841834289473951532704093249542),(511,515044718680813022298518986804),(513,8302007728900203356305),(518,35062058885139175720689693),(519,186923151450197),(528,139101375791268),(530,9150598488138068492316),(533,1139533865390080096),(550,138555109081185),(553,74357129229057803783684231),(555,153936527073297),(557,4827783005190447967763901656973446),(561,16980148388),(565,15839387824),(568,12101532530700077006853),(569,9150598476589773553692),(570,74961702819324609671962744),(586,15053020595190753755202),(597,8302025744948517314766),(599,8301967182756440096913),(605,108211478896886720404004943),(607,15237402456538739040278),(608,123709488275657),(612,1134986279256858657),(614,72240992360238508785410188),(615,180875837481028),(619,10331293683944152965152),(620,74961702855364405498650744),(624,1013430327178821792),(626,15503827145),(635,76473265890690621108625570),(655,1540287703517159497),(662,4612077878327770497053),(666,186923151433796),(668,138555175993409),(670,127007486189744),(672,4462664967283202742408972254486662),(681,1013431975707664541),(684,1540282755446259734),(690,124259109470341),(693,1878122548433690706),(694,66498041319243261653786772),(696,999917878962077846),(697,15503827140),(699,1013428127551529110),(705,138553499222100),(706,9335007370531914924084),(711,18791718920),(714,869291495843684413),(715,1135044003617046582),(716,4279914870218672046102),(718,1878051627853119541),(720,1040449725718405270),(722,626472621581226255008058835064),(723,8191322758108935544991),(725,1139547059529613432),(726,1787969188669833225),(735,1387137825308483613),(742,139101979672721),(745,138555176222816),(759,8265145769249046364316),(765,31133049917344037193621526),(766,153934379589649),(770,262472003526832780652107153414),(771,136903559659584),(772,14362001472),(786,139104865665144),(787,138555109933176),(796,153936527286279),(805,9187478468785342161058),(807,16980082875),(821,26297162157928486757777430),(826,7564052382712339865754),(838,10367601624420723245078),(839,15237474523479968129046),(842,10920940906132697063460),(844,1648378493358686254),(854,138552692973652),(864,131407076245678),(896,8302025742198798557343),(943,9076811514592278274198),(944,1139534415212912823),(947,463918595274367017),(963,1787965337157812228),(964,27917549576),(966,1823994134176776196),(967,1842008532686258180),(969,9076811516241478590614),(972,3547445),(973,1751958533056086060),(974,9150409306713055330424),(977,10920936402533539455012),(978,16644571233),(982,9335047910077265846336),(986,3449113),(988,3514649),(989,3547417),(994,3416349),(996,3514653),(998,3383583),(999,3514655),(1013,3481897),(1015,3547433),(1016,869299742987010207),(1017,1139514621251829917),(1020,1819512527466643500),(1025,869299194304897169),(1033,1108009767241474203),(1038,3547447),(1039,1139516821281816738),(1040,9150598493085333971064),(1047,113260906021007),(1048,1139537164662710374),(1049,106115355779234),(1050,124825465155388385798840342),(1055,3481929),(1074,3514711),(1077,391858251249270815),(1093,1013430876934693071),(1094,138555109081153),(1098,391859900516835359),(1100,7932987261437885997188),(1101,51177630859696522518938014279056539652),(1102,51177630859696522518938014279056826374),(1106,126457260597391),(1109,1117012568181407864),(1111,3416445),(1112,8302021240249243664543),(1115,3383679),(1116,74961702814827057358037085),(1121,1013428127148810399),(1125,32702415023542671729326757736682542253991788879876),(1141,136902150684724),(1157,9150598493085669515384),(1163,7932955736241568268438),(1170,135255434059974),(1173,139103322087600),(1176,549710363957796167558068674705),(1177,1878047778421571637),(1179,124825649627337670324174870),(1181,614086269680406192556596240504),(1182,71939609054679745840807944),(1188,32038895664264827462000656),(1199,1139531663682060445),(1215,14362288214),(1217,3800421139085892329494),(1218,287221736446420953760455196701),(1222,13758963888),(1223,139101174472756),(1228,864791189852258327),(1229,32039670540121858879045636),(1250,414377899525931016),(1252,436895897662758920),(1257,1013430327111753888),(1260,1139531116677685405),(1262,1116972980930379896),(1269,35062649189963331959029801),(1294,35062649189963331959029782),(1298,12618036868861838114889),(1299,12618036870511105556559),(1300,12618104422856248696854),(1303,3468379737510031573000),(1305,1387155418501275701),(1306,3383639),(1307,3383607),(1309,4353710854812477947926),(1312,16980590812),(1316,292182262238213492791027351569),(1318,1540282755446104086),(1328,130306355986516),(1329,139104798736604),(1330,9297884160865784561694),(1331,4564081967968275707289125445165120),(1334,9150310206077084893214),(1336,7121303503895436451997),(1339,139103389319341),(1342,2548021),(1343,3416405),(1347,16711950551),(1352,1387155418165714980),(1353,139104060145843),(1354,262470492037476332793191841836),(1360,16980082852),(1363,3416373),(1364,139103322087612),(1365,139101979771037),(1367,15503646772),(1369,3514709),(1372,3383655),(1373,16980492496),(1375,16980492464),(1378,138552828133500),(1379,12101528030948740333609),(1386,37783433354946639397535773),(1389,10367484533577982648346),(1390,15168315597),(1392,2531625),(1393,31435023117833409923301384),(1396,9150598491986426708088),(1399,4611924736697375531016),(1401,1117002668415320073),(1402,16711688244),(1403,391859901523484704),(1408,3800421137435417001991),(1410,270245117116547080),(1412,2150158270771006118234128973406212),(1413,74961702850860256048349344),(1415,11363577191111229612061),(1420,4280059003001081430038),(1422,67102393593621030745907342),(1424,105563586043937),(1425,563003285574426679),(1426,16711868629),(1429,139101174374562),(1433,1062975969856962753),(1434,15839297573),(1438,869298093920936096),(1439,67102393593621030745907350),(1440,1008921229388414992),(1441,9076816018191838306482),(1446,1139540462862106693),(1447,9335052420825128099997),(1448,16980394148),(1449,2531609),(1450,108202919607636519910301769),(1451,1387155418031472676),(1453,30240126795807),(1457,53330005368863),(1460,1139547607807819828),(1464,170427993604127),(1466,3210116313280722427957),(1468,31433842382079912250097672),(1471,35062649212482430412857399),(1473,15973589168),(1475,10920940906132697063462),(1476,1540287703248609311),(1477,136347294294101),(1479,1531292598487629853),(1480,2150128559605231334346751075393563),(1481,8523409190731657134287),(1482,9076811514592278274246),(1483,9150553435095270719608),(1484,35667591746645609616678934),(1486,33551491928950896100589612),(1490,1013431976446255264),(1494,869283245211238428),(1496,15033958525),(1501,138552693170293),(1502,16980590780),(1506,124255820914821),(1508,1396163717603188789),(1510,136352327770232),(1511,129757473218736),(1512,7121298999747663904928),(1516,15168282825),(1520,4612068869479248314397),(1521,1139528367697477686),(1523,138004548583588),(1527,136905708282069),(1528,9150589481488032718968),(1534,9150553421901131186296),(1547,1071986468787331217),(1549,12101532530700077023273),(1555,15680200863405396246536),(1558,7932955736241568268447),(1564,127008761110703),(1565,614085362838499057492575682680),(1566,886400735277397600362400391175),(1567,9335169515514481582200),(1568,869299194304913553),(1569,1040453574143418569),(1570,247718872374042632),(1571,1540295950055694355),(1573,1261048029784490001),(1577,12618036865013211799574),(1581,1121517267924459668),(1582,8818611144054810575008),(1583,8228216242957416915008),(1594,127007553093807),(1596,1040455223410761924),(1599,139102449631420),(1600,7674633752569565028492),(1603,11437445232199360462895),(1604,421967749342159459622661963987299036446724),(1607,8302007724501753921695),(1612,13758922916),(1613,13960323248),(1618,732948758678933967724783665156),(1621,15839584420),(1623,15839584452),(1631,67103315957858958371430554),(1640,136353804632183),(1642,1265563178176593975),(1646,16711876823),(1647,436895897662758934),(1649,1261024940040306696),(1650,990910679573217413),(1654,1860038328989499447),(1658,16980386011),(1659,139102516682909),(1662,35062243352573865502171165),(1670,170427993727007),(1674,4464643554372395204616),(1680,16980435108),(1684,1540295949854367775),(1687,139102986444957),(1688,139103322153148),(1690,8302034753246813757597),(1692,1013428677710028948),(1693,12618577305764924923926),(1696,136901479456832),(1699,7121262956101197553687),(1701,1013427027637182621),(1702,153936527171606),(1714,9113547359708362563741),(1719,139103322054832),(1721,9335169515514951745656),(1722,139104060407987),(1724,4503229787095005882048728666259588),(1725,4353854987594887331871),(1726,1062188221298656961919680266262),(1728,1396163717401862197),(1729,188022327492639),(1733,1108016365720846471),(1735,153933708402696),(1741,1013430876934512785),(1742,1860038328989442086),(1744,954875284611965077),(1750,139101711376572),(1752,8117414157133615939717),(1753,8301899612812734611484),(1759,869283249305419806),(1760,16980082781),(1761,7121262956101197283358),(1762,8302030241949530955840),(1765,860288145685758111),(1769,1121520015763038241),(1770,869299743725289634),(1776,1013431976714690720),(1777,124825354434387696456892420),(1778,139102986444973),(1782,1108012517094187174),(1783,9150598491985956544632),(1784,74961702823805669243854968),(1785,9150598490336890331256),(1787,262470492295739760873408970758),(1788,1013430876934242449),(1789,130855843930257),(1792,1013431976714297489),(1793,136347764326487),(1795,1013431976714281105),(1799,23018520584),(1801,41210571074357361143712565876545994872),(1805,119861063303365),(1811,1004420928699408543),(1816,292185889015685843631156420661),(1817,126456051982423),(1821,1261048032200409105),(1826,93696104915636158239940630),(1827,2535563671855448907461402672087084),(1830,130855843791021),(1838,9335169517714511872120),(1841,16980344996),(1846,1013428677710028960),(1849,127006882062502),(1850,1387177408263913501),(1857,3579051196404717658141),(1859,7563953288127307718796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e174811d04cd 0x1ec004c76b0011 0x8b407d40418416 0x188c4bf811703fa) (w 0x1a0c00f803f0cba 0x284098804100d6 0x24a40878138812f 0xf41aa84010fe2)) (q (w 0x16a42f940b787c6 0x1f436a80730d3a 0x6e408285131252 0x7ec68a813911ce) (w 0xf941f180b702ce 0x1eec148806b007e 0x2bc5dd87351152 0xf41f0829d012e))) (q (q (w 0x10434180a10e22 0x4c41058009003e 0x4e4082807c807f 0x6f40fd8909029e) (w 0xbb4171883311ce 0x1cd445487bb007e 0x25c0578bbb0522 0x1a0c00f83e1053a)) (q (w 0x24098804100d6 0x284388803d0416 0x82c00483e0807b 0x240d3829c8013) (w 0x7b4532890911ce 0x284311803d03d6 0x1a0c00f820b07ca 0x263b581310082)))) (q (q (q (w 0x138432384bd0019 0x2cca01ec58104a2 0x191c00684b718f2 0x1604128803d09c2) (w 0x2400f850d051a 0xfe00480070416 0x6dc3b58b5b1251 0xa2414e803f03ca)) (q (w 0x2422f801f0142 0xfe105807b0416 0xa7414688c302ed 0x117c00f80a10512) (w 0x66401f820b0012 0x1c004801f051a 0x2cc00640098012 0xfe15b823e803f))) (q (q (w 0x2d0a020c21d06a1 0x13c01f407385b2 0x1a7c04782b0807f 0x1f60968452809f) (w 0x32033c0670599 0x4403c408f8baa 0x338a005c0150016 0x15041d24011821e)) (q (w 0x11c03b84b30a92 0x112c2d084870902 0x2c20f857d0a46 0x11e4ec800c802b) (w 0x76c0d1801f01a1 0x25e1d18802803f 0x68c00f85010019 0xea43f8401f85d6))))) (q (q (q (q (w 0x276404b801f04b6 0x196a04bc00b05ce 0x1a7c10682b10062 0x5ec743800c8143) (w 0x2c449881ab0c3a 0x4bc3f983ab07be 0x2ce00589d903b6 0x2f44006814f07a1)) (q (w 0x7741d189d903e6 0x76c00f40b78016 0x10541018462803f 0x2ee5538933061a) (w 0x1bd435e8add0019 0x2764062c6d50d9a 0x22aa065c69b1482 0xf943d240d186ea))) (q (q (w 0xecc0bc808c81d3 0x15fc62d8ce5074a 0x1b045c1408d8a46 0x3b648b823104aa) (w 0x194a068c0e501a1 0x290437a8b51006e 0xd404640378d36 0x29dc13c40f58e4e)) (q (w 0x290413886f50e7e 0x2c0a180f518fe 0x3d404689fc81eb 0x282a046c727006a) (w 0x2a1c4f940f59062 0xf9a07dc775164a 0xddc46f8a3316a6 0x2afa08ecaab0b9a)))) (q (q (q (w 0x276408e800d0d7a 0xd2c4d183bd1242 0x257c135803705a6 0x3d438c814313ce) (w 0x3d6543800b006a 0x3d208ec7210779 0x3d607d87750b6e 0x1a7464086c10d95)) (q (w 0x3ee0ed850b0122 0x14e2096c34b1345 0x23207ac77501ea 0x29da046c76f07ca) (w 0xdc35187530dea 0x1ef40a5816c8263 0x19c2d6826104fe 0x1ee43e48c87027a))) (q (q (w 0x203c4c28109146e 0x28cc1df8599100e 0xd2c4d182f3023a 0x273c386814313ce) (w 0x4c41c080351416 0xbf42de85cb0ba6 0x23454385b71202 0x19e07a87750b6e)) (q (w 0x23658783bf0341 0x7c4698817f015d 0x28444fd888d01eb 0x209a084c0670eea) (w 0x130c1f884151266 0x169447281810596 0x1a84283805506ee 0x33445583c31556)))))) (q (q (q (q (q (w 0x62467a888b124e 0x154c6f0800c80ab 0x24ca08ec61703be 0x2c143d98203169a) (w 0x1cf408e80cd027a 0xc5c520869b06ee 0x1542c089ed00d6 0xe5c0108c9a80ab)) (q (w 0x222c4558aab0a0e 0x5a010c00b19ea 0x14c402a80210b02 0x8445e2808680ab) (w 0x28442db8054810f 0x223403381090eea 0x141c01540cd80ce 0xd9a084c5a50c82))) (q (q (w 0x8d419f411d84da 0x424184856901da 0x1a846ba8a630c2a 0x185c0158aa9023a) (w 0x7bc175892a81db 0xac446830101da 0x92076c3e50c2e 0x135c51187b3154e)) (q (w 0x15ec2c089fb0b96 0x241c0e087751422 0x32012c067019a 0x42612e8cf51116) (w 0x3b4012811d911a 0x19c3ba8a11019a 0x3b408e40258b6e 0x19c3ba8a11019a)))) (q (q (q (w 0x5c511411d8b6e 0x15ec2c089fb0b96 0x3344838025023a 0x16dc03387751422) (w 0x19e04c8548804b 0x2664db85c11381 0x1d4c36a86f515b9 0x2d8c48a8c5f0d42)) (q (w 0xdc169834b132e 0x170c47a895f04d6 0x2c2db89b71366 0x4766f28036819b) (w 0x33409dc1310111 0x33742bf80250b6e 0x26604c89b2819b 0x8620a5c57f0d59))) (q (q (w 0x2ccc26484b1166a 0x1874006869d01f6 0x38c5b189290c36 0x3f40a585c10692) (w 0x3ee02d857f006a 0x80c5488ae10f45 0x1a7459984b10cb6 0x9bc49082870c3a)) (q (w 0x282c4f983491346 0x26402d803501f6 0x9466e857f019a 0x15fc06680990112) (w 0x312066c02519ba 0x2452062ca410d36 0xd2c4cb8b630196 0x257c135803705a6))))) (q (q (q (q (w 0x26dc4d985c311ea 0x9409d800b0b6e 0x2c2db80cd0c96 0x89438c83328197) (w 0x20641618c2681f7 0x92c09dc2a70802 0x24a45ab837703ba 0x3ec188806b0d02)) (q (w 0xbcc5b1871d044a 0x17040718a1f1432 0x2c05c870d01fa 0x92c1bb813a81c7) (w 0x24846df8a3316ae 0x89413780fb1202 0x1c6434085cb05e6 0x282c2e989a300d6))) (q (q (w 0xd2405c80e3141a 0x160c005805b006a 0x32c04c80890132 0x942db80cd0c96) (w 0xe1c0b140998016 0x16dc69789be8197 0x53427b40cd804a 0x10bc70d889902ae)) (q (w 0x2cac52082ab0e7a 0x148c2db83170d36 0x1ecc553800b0e5e 0x1c4f6806b027a) (w 0x241c0e68025137e 0x33604c8a11019a 0x389c5fe81570af1 0x298c39e842f1c36)))) (q (q (q (w 0x1a6c5958a410556 0x2b2071c00b0a46 0x1002066c099019a 0x31207dc1dd07b6) (w 0xbbc1748a410e7a 0x26fc2db80fd8016 0x33604c80cd004a 0x170c48383a31b81)) (q (w 0x26fc50880cd13f6 0x26431380250132 0x1640be8af28133 0x3c10f89a8819b) (w 0x184430a84aa8277 0x6b445285788297 0x14a403a81510dda 0x58e20c8470829b))) (q (q (w 0x152403383b31af1 0x19e005852319ca 0x172c4fd857b1116 0x4ec51185b7120e) (w 0x59601289bf0132 0x1bd45fe882f010d 0x1d40a6824b0362 0x14a40f582e902a2)) (q (w 0x21e00581211156 0x6c53880a10fe1 0x2c0f580af010e 0x21e0df8b5a8037) (w 0x26a4043801b124d 0x381c27e88e5068e 0x2642db81651a6a 0x21e22f8025137e))))))) (q (q (q (q (q (q (w 0x26fc04380e10055 0x11ca043c099004a 0x14344fd86470b96 0x288c2db84c10b02) (w 0x15ec03340a18276 0x27ec2bd888b0296 0x288c2db89070b96 0x944df80a10276)) (q (w 0x32fc05640678132 0xf3c15740e182a2 0x41c5bc4151973a 0xfbc54a8221058e) (w 0x34c0b1846f086e 0x1edc553883f0196 0x249c0df84d70f66 0x13f447288ab01c2))) (q (q (w 0x48469a8e0709ce 0x1c2c4ed8a1b0b6e 0x27ec2e385bb00d6 0x288c03381eb015e) (w 0x27b404386810276 0x26401289bf0142 0x4340548042820f 0x227421b820704e6)) (q (w 0x1d247238b050622 0x34c5ce8769079e 0x1ec455388b70196 0x276c50d84d70f66) (w 0x16ec4f6806b0e16 0x10e38c873b0b8e 0xbb404884cd0d81 0x10c0df88e5182e)))) (q (q (q (w 0xac49385070d3a 0x41c2fa86150c2e 0x27ec09d8a23142e 0x21c03381eb015e) (w 0x944df80a113da 0x1a7c07940438132 0x9d45538a7f04f2 0x26a426b8c390f66)) (q (w 0x384493826f037e 0x48470388ab11ca 0x193409d8a230e16 0x7ac05789fb01ca) (w 0x3ca054c00b13da 0x135c3d98aa714fe 0x1b5417688e5037e 0xac49385070d3a))) (q (q (w 0x10c32680a90c2e 0x19c0f580af13f6 0x1c2c05089ed010e 0x16dc4df813b1446) (w 0x2645438099004a 0x32240118a90804b 0x14741c28aa7146e 0x2fc430d80148047)) (q (w 0x1fc64040159886 0x31040f08377103e 0x18ac27384f511ca 0x1eec3b287c510f2) (w 0x73409b8a3b0f66 0x10e0058b63124e 0x3f434d846b1ae5 0x1bb42bc406785d2))))) (q (q (q (q (w 0x35cc3aa8bf102ae 0xbbc35181050bce 0xf6c3f88a3b103e 0x1fe0058523076e) (w 0x21e20c80631391 0x7451d83b70085 0x286c0128551010e 0x8a00ec1cd13b6)) (q (w 0x1ecc3d883c70796 0x4dc51d85991632 0x1c8417981cd19be 0xddc6d640238e1a) (w 0x744f68023000a 0x15445b1806713f6 0x7344ed8a1b004a 0x8e2268721120e))) (q (q (w 0x8c021c3471351 0x1452011ca11142e 0x2e0c36982c10162 0x19e11986bb038a) (w 0x15e410d810504a5 0x2bcc5f88451038a 0xbbc62085e71ae6 0x148c03f8067103e)) (q (w 0x26a438e82f30e56 0x19e00582e9068e 0x27b4033801d13f5 0x26a438e8a11039a) (w 0x54094401d868e 0x2c0118907003a 0xd1c5b189a8802b 0x11345088015124e)))) (q (q (q (w 0x14f403740159422 0x4140ab85710b26 0x1fc40ea8a3b0d46 0x22ac38e88e5076e) (w 0x3ec5f880970802 0x284403481dd13b2 0x540f983a305d2 0x2d8c49340158016)) (q (w 0x189c0218a11002a 0x4da00aca110f4a 0x7342ce80050f66 0x31041ec80ac800b) (w 0x8941538174803b 0x285c2d387191352 0x35cc0688bf102ae 0x2cac07185d50bce))) (q (q (w 0x2a9c4ed8a1b0d36 0x4f43d88a370f66 0x8e005852300d6 0x5cc10381451611) (w 0x16fc3e28b0502e2 0x19e09e87b3154e 0x9e410a808b0561 0x35cc09286bd172e)) (q (w 0x1a6c36883170c9e 0x2c176872f0a46 0x13d4472806706ee 0x26a427384ef09d2) (w 0x249c3018b630c56 0x276c50d80250046 0x1ac09e87bb10f2 0xa0c2104023839a)))))) (q (q (q (q (q (w 0x14dc20a83770dd2 0x27ec3868e830b3a 0x29fc55380250046 0x734035813d0f66) (w 0xbda011c9ed089a 0xddc36a859d0a22 0x2c6d6869b1656 0x9400389fb00cf)) (q (w 0x5448389bf0046 0xc04508844d1422 0x26fc67b8023802a 0x15ba034ca11089a) (w 0x1bb437b81570136 0x2cac18b8bbd187e 0x1be00583a30d36 0x26fc0348593089a))) (q (q (w 0x28440748a110046 0x26fc01280668047 0x54011800713f6 0x3a4508844d1422) (w 0x37cc32340159422 0x15ec20189d315d2 0x133c0b1402383da 0x2bcc6c740678832)) (q (w 0x28dc01d406991ca 0xee3d987b114fe 0x169c37f803f122d 0xddc2ce403f914a) (w 0x15dc3af800c80ff 0x2c13c40878b02 0x25e00587f08117 0xe3204cc00b0fe5)))) (q (q (q (w 0x2c40f409b8016 0x2a600583408143 0x3e2068c00b1065 0x2c6ea40e38016) (w 0x3e60058dca81e7 0xe7a07dc00b12bd 0x2c13240fd8016 0x58e0058b2a820f)) (q (w 0x15b20b2c00b0495 0x2c2c2416d8016 0x5e6005823882ef 0xffa0bdc00b0685) (w 0x2c000417d8016 0x5fe00582668003 0x212005c00b0251 0x1a5c22b88e50a26))) (q (q (w 0x1c2c012873b0e96 0x22d440787b90712 0x288c17983190f32 0x21600a89bf0276) (w 0x185c27e85130035 0x25c35e817e8037 0x34d40cf86d31bde 0x241c30b82e90036)) (q (w 0x544df89ed010a 0x18e4013815c8037 0xec0cd8aa714fe 0x343408783cd102a) (w 0x276c012801b124e 0xbcc09d8a230e16 0x241c0f580af13f6 0x544df89ed010a))))) (q (q (q (q (w 0xee26c814a8037 0xbc06780bf182d 0x26fc00d8042805f 0xbcc39d8ad48037) (w 0x27ec09d8a231352 0x7ac48386970982 0x14341748bcf007a 0xd1c00a89bf0036)) (q (w 0x216056801b937e 0xf041e7860f0149 0x514040808306e2 0x5cc06580d30e96) (w 0x2a9c45787cd02e2 0x4d43d987b10f8a 0x20639d83890e16 0x204082803b0f25))) (q (q (w 0x288c4ed8a1b004a 0x1cbc00d806b0276 0x6dc14c8927010a 0x7ac483802311ca) (w 0x27b400a89bf015e 0x3414783628047 0xd141b485a90116 0x7432184af035e)) (q (w 0x144c176861707b2 0x6dc0dc88e5124e 0x353426b8457020a 0x59c1c4859d0f66) (w 0x26fc09d8a23004a 0x8c4fd8085002a 0xfa00ec01b13da 0x154c0d988ab01ca)))) (q (q (q (w 0x185c1ec812f01c2 0x241c0f5801b010a 0xee00a89bf003a 0x1004079869f0cb5) (w 0x89c0a8408383d6 0x266c54a8a170146 0x9d445584c501ca 0x20c16180d105ae)) (q (w 0x146c4ed8a1b0242 0x20c64c802a8107 0xddc3748b570406 0x167406580d30a6e) (w 0x106420b8aa714fe 0x27143d987b5082a 0x9406081bf00d2 0x1ac09d8a230e16))) (q (q (w 0x27b401189fb010a 0x26fc00e89070036 0x1a601d8927002a 0x2d5c0798203009d) (w 0x14dc1bb86e91006 0x13e5538a7f0b3a 0x1da406586b31139 0x285c42e87190f32)) (q (w 0x9426280e507ea 0x1cec38589db1436 0x1a74048802e8107 0xbe176851303d6) (w 0x1da407986af1c99 0x285c1bb87191006 0x381c6f780e50106 0x65c0ca802f0056)))))))) (q (q (q (q (q (q (q (w 0x22ec6a684d7021a 0x144c176804f0f66 0x9439d806911ca 0x26fc09d8a230e16) (w 0x8c4fd8085002a 0x74483801b13da 0x391200ec03b124e 0x43c149872114fa)) (q (w 0x41403280808047 0x1a740f6808711ca 0x286c0128b33007a 0x1cbc0dc850d13b6) (w 0x285c01189a9020e 0x27ec46189270332 0x4ec511801b0982 0x241c00e8015137e))) (q (q (w 0x8e0f584748037 0x544df801d0036 0x1ecc27e80d68037 0x27ec00b80bb1cba) (w 0x6c00a869b024e 0x1dbc00d401d93da 0xe0400e888c8057 0x5a00ec01b120e)) (q (w 0x5444685e501ea 0x1eca00bc01d0036 0x764fd84d70b3a 0x6c2ee80ed0211) (w 0x288a017c0150af6 0x74017802b8056 0x9448381c10702 0x27ea00bc0170036)))) (q (q (q (w 0x542f280f500aa 0x6c44680170036 0x196c287809e802f 0x109c10880390916) (w 0x1bec61d402f80ee 0x397404380ed0772 0x6c3978107172e 0xbc00a80170b02)) (q (w 0x5c26080ff0b02 0xefc4c2402f802a 0x35bc01782c31352 0x241c26089fb0e1a) (w 0x5400b801b0382 0x1794010402f8056 0xbc00a80170b02 0x26a2010c01b111a))) (q (q (w 0xacc04686c1020e 0x35bc0cc8abb142e 0x8426089fb0036 0x5400b850d120e) (w 0x179402a40218056 0x8426089fb0036 0x6c4468015002e 0x4bc01f81b2802b)) (q (w 0x147421e8276802f 0x21e429b8c1b0c56 0x1edc3dd8a7f107e 0x271409e84170f66) (w 0x30f200dc06700d6 0x2ae429b83f50dca 0x1ecc3d884e914fe 0x271409e801b08c2))))) (q (q (q (q (w 0x29a00dc71900d6 0x1e6440e8719044a 0x217444383948043 0x1c3438c8021044a) (w 0x72c2ce87888057 0x13143d6402f8702 0x2acc16983f5018a 0x203c04c89d90c72)) (q (w 0x167418888f50f66 0x2d8c1bb8915000a 0x15fc4d98c7f0e1a 0x26ec4d6855119ba) (w 0x55417980891362 0xd2c4cb40398112 0x2244db80890072 0xe600a8025150e))) (q (q (w 0x240a01dc3311239 0x31fc1bb83a3000a 0x1601a89f5142a 0x9bc002876d1431) (w 0xc9c05c805b006a 0x12cc2f781b2800b 0x2841fe8037057e 0x2dc36a86cd0742)) (q (w 0x27f40b2816318fe 0x2c9401a803b14c2 0x1ac442e83f4806f 0xc9c05c802b0042) (w 0x1ac12981130d02 0x1c34390822505e6 0x31fc03f88828043 0x1a243458a1f0cca)))) (q (q (q (w 0x1a0431180370042 0x16c0358253020a 0x14390822505e6 0x163b68551164a) (w 0x165a015c3a318fd 0x734479802b0eda 0x267c340870d0036 0xd41a480b9134a)) (q (w 0x2c94002815300b6 0x5401c80250aa2 0x27cc01089a2800b 0x2a1c1a48a0b141a) (w 0x14592805b006a 0x1601c8015004a 0x31fa015cb250029 0x245446981550166))) (q (q (w 0x265c0e181d51642 0x26cc38680210036 0x26ec4d680250056 0x26e44d880390d02) (w 0x6e00a8035000a 0x1400d8a87136d 0x10644e24005802a 0x173402389008037)) (q (w 0x1dbc23485d3005e 0x131435884370cc6 0x237c1fa86e505d6 0xf9c31c85350a6e) (w 0x203c55c87b91566 0xef40148921100e 0x2a1c5058719141a 0x27cc096870d006a)))))) (q (q (q (q (q (w 0x2a1c592877513ce 0xf9c5a086ca8043 0x167400687b30d7a 0xddc04c85ed0bb2) (w 0x240463f869b0262 0x27cc4f3806b005e 0x2c943ba8101150e 0x940108a8707ca)) (q (w 0x540a18005002a 0x22aa00ac033000b 0x281a010c1ff005a 0xa600280259c06) (w 0x34e2015c02d0c8d 0x1ba4347402f805a 0x1431240338f62 0x12fc2ca8336806f))) (q (q (w 0x4e43d987b1154e 0x125c27e893a8073 0x6ec01981388077 0x27b4503834700d6) (w 0x13c45ce4033800a 0x34c065851f08de 0x2a9c51a8937107e 0x4e43d987b10f6e)) (q (w 0x1a04035870b0872 0x177c015893a807b 0xf4472402b920e 0x144f68a0713b6) (w 0xaa01eca23142e 0xcc1a3803d0a26 0x20d4194402b9352 0xec440387630eca)))) (q (q (q (w 0xbcc38583890632 0x3344108e068067 0x177c01c803d95e6 0x1d9c1748033120e) (w 0xa2c50889ed0872 0x29b40158005140e 0x64c4df828b1422 0x281c50b80371446)) (q (w 0x144c36a402b800a 0x18c3b28de2806f 0xc640dd83b1100e 0xfe179870b0712) (w 0x1aec6c083b702fd 0x86c3d88103146e 0xe412981390866 0xfc48385df007a))) (q (q (w 0x288c32e89ed05d2 0x146688a0700be 0xe605689a905e6 0x32ac3388ae918b9) (w 0x17d4219864d124a 0x1ba452682030aba 0x17c51183191cea 0x1ecc5538005140e)) (q (w 0xf7201ec7b1146a 0x3440b6803b008a 0x1400185df05da 0xf409c40038e5a) (w 0xd1c0358003120e 0x29b401c872d0e36 0x281c01580151422 0x144f68193137e))))) (q (q (q (q (w 0x28cc17485948057 0x203c536836f1b02 0x33446be8b231036 0x26fc50d89db1352) (w 0x1450380d90e1a 0x3642e0838e8073 0x28a201ec005140e 0x28d438d85371172)) (q (w 0x35343d987b114fe 0xf45088a6d068e 0x27ec38685190072 0x64c4df8a070056) (w 0xf72015c00513da 0xbb4068814f07a2 0x232a01cc1dd07b2 0x1b9c10382051572))) (q (q (w 0x115c5778b050f62 0xe24340806b0392 0x366c0168820807b 0x12bc574803f9c02) (w 0x276c483803d11ca 0xa8c09d8a231436 0x145038a170872 0x484709403d93da)) (q (w 0xb60168e6c808b 0x177c01d80451042 0x2b6c22b403d807a 0x239409f85b70392) (w 0x186425783d10c86 0x174410404789fa 0x4ac1d680bd0366 0x2bbc58282f10406)))) (q (q (q (w 0xfc1c488e50392 0x241c1c4804715d2 0xd1c035803d0006 0x2844536813b1446) (w 0x4144f68193002a 0xac08b89a907b2 0xe4df8005140e 0x17dc6fb8ac7068d)) (q (w 0x28d441f8a25144e 0x286c1a6885310b2 0x26a40858115137e 0x145038519022e) (w 0x1e6416a8666807b 0x167442e86e71106 0xe242e582e117c2 0xfe06c85190e1a))) (q (q (w 0x37bc022890b0c8d 0xd1c340803f120e 0xf45088a6d05b6 0x276c50b82a30872) (w 0x4144f681931436 0x45c4d483d9022a 0x27ec4df8a070056 0xf600280030b22)) (q (w 0x72447282ed006d 0x172c078801d0d2e 0x27ec06c85190712 0x5fa00ec005140e) (w 0x284400e89070072 0xd1c3268c39016a 0xc4fd803d0e5a 0x41408b89a907b2))))))) (q (q (q (q (q (q (w 0x26fc0028a070056 0x7612b81ce8007 0x1450389a90006 0x2c2c51a8d3a8057) (w 0x46c5198def100e 0x45c200817f06ee 0xbcc296890705d2 0x14503800713f6)) (q (w 0x38c201bc13b1446 0x1c4fd8037076e 0x26a45038a1b13b6 0x29b4056800519a2) (w 0x26fc50b802b1422 0x26a2015c0030326 0x760028a07003a 0x22ac0bf833b012d))) (q (q (w 0xba4369853d0d76 0x14b44838141015a 0x2844286800713f6 0xac02f8a23003a) (w 0x1450389a905e6 0xa00ec003137e 0x2d4503402b800e 0xae015800513f6)) (q (w 0x1c042c38c8f15d1 0xbb42fe88e4806f 0x217434b87bb179e 0x4ec51182e101e2) (w 0xf60028a070a32 0x5fc4c6811b1155 0x36c42b587b2808b 0xe4082879d0272)))) (q (q (q (w 0x23940a78d6500ca 0x11417680d107f6 0x143401e89070282 0x288c38583d9068e) (w 0xdc4fd85190276 0x5fa01bc005140e 0x29b401b403998ea 0xc00e802b1422)) (q (w 0x26fa001c9bf0326 0x249a00ec9a9068e 0x281c21c8003023e 0x285c02189ed000a) (w 0xab40a4402b937e 0x1ef4447869904c6 0x34a462387690232 0x1f3c43288c10336))) (q (q (w 0x33b440d881d0f62 0x7d41e68d0d086a 0x183439d8111023e 0x197438d8043006f) (w 0x249c0028a070056 0x284409d8a230006 0xae4f689bf002a 0x383c5c4403d815a)) (q (w 0x44401589ed00d6 0x145038003124e 0x18340554043942e 0x249c08881b90712) (w 0x288c0028a070006 0x26fc00a8a110276 0x30e419c817e808b 0x28bc219864d1ce6))))) (q (q (q (q (w 0x26fc00a8a110222 0xf44f6802b00d6 0x183402289070086 0x145038003124e) (w 0x1b5434f80f2808f 0x239428980398072 0xc4938047037e 0xf44df80151422)) (q (w 0x11e02289070086 0x27ec28b89250041 0x28bc6bd8a490866 0x1c6c13a81bf0c1a) (w 0xbb406882d711ca 0x1cb40228907008e 0x1ac01e80430cba 0x249c08889ed0056))) (q (q (w 0x28440028a070006 0x27ea015c9bf002a 0x7d44838d4b112a 0x281c00189270222) (w 0x284409d8a23000a 0x7401589bf002a 0x1d241e7889a803b 0x32c0698b9d0ed2)) (q (w 0x1eec3cc88bf00c2 0x171c2dd886710ca 0x1cec30683c91b06 0x1464091870b0222) (w 0x241c6a589fb007b 0x285c151801d008a 0x145038a1b13b6 0x4ec5118003124e)))) (q (q (q (w 0xac4df80151422 0x6e41c480aa803b 0xbb401c40438222 0x35ec4d481bf11ca) (w 0x241c6a589fb112a 0x7438d860d0086 0xc493802b0a1a 0x4ec5118005140e)) (q (w 0xe4df80151422 0xe001876f0051 0x36c0b4859b028d 0x1fe43df878d0a42) (w 0x25c000401584d2 0x3441fb8b3e8003 0xd408b89a4803b 0xc00282008053))) (q (q (w 0xe603582228057 0x188c00282010ba5 0x12c50440438006 0x11e10089c0808b) (w 0x12e00180050c0d 0x12a027ce6d00ad 0xc00280450ede 0x1410089aa8097)) (q (w 0x1402340558006 0x11e00180890006 0x26ca02ec0890005 0x1745d8405f800e) (w 0x1c4d84061808e 0x177c027864080c7 0xcc48a88f51b66 0x1222019c439023e)))))) (q (q (q (q (q (w 0xcc031404f831e 0x2fbc3948999132e 0x1744d989b90b12 0x12c01a804700c2) (w 0x8a400a40338006 0x218420c837d070e 0x28745ba8af70cd6 0x1c3421c8b7f18a6)) (q (w 0xbcc580811701b2 0x371432340158a32 0x26c42c6850d191e 0x26b448a8db3002a) (w 0x26ec00180351372 0x265c179852d11ea 0x265c44a804b01b2 0x184019805d0096))) (q (q (w 0x116a00ac0030696 0x2c403686bd0a02 0x2d3c07d801f001a 0x174c2f582eb0b9a) (w 0x240449088df0bea 0x2e2471d85590ede 0x1422f84390bf6 0xd450587b9022e)) (q (w 0x2f2440d88650eea 0x24c00180150096 0x7e00a877513e6 0x7c4d1877b00aa) (w 0x1dbc00a401f802a 0xcc021801e8067 0x12a00fc0030696 0x5600f8015074e)))) (q (q (q (w 0xd400282010499 0x1db402580150006 0x265c12b805e803f 0xc00f805b1362) (w 0x644d2401f8096 0xc01a8a0b1372 0x2f8c2ee811c8033 0x643b389971346)) (q (w 0x6600a804b000a 0x1624736805701a9 0x27d45d689231206 0xbcc1b780370376) (w 0x282c4dc89a50052 0x9340358e33142a 0xd4025801f0032 0x1912014c0150006))) (q (q (w 0x183427385891b86 0x28bc571899f0bea 0x10e4340806b1306 0x32019c7671346) (w 0x39b44588057174a 0x12ec1f740378b12 0x29fc51a8ab9081e 0x10643d987b10f0e)) (q (w 0x267c4f5813d0446 0x4546a380ef006e 0x2e400280330216 0x10e4340870b00d6) (w 0x543b389a3134e 0x37e2019c0030096 0x6fc47988d10bbe 0x162401b89130372))))) (q (q (q (q (w 0x13ac1f74037836e 0x29fc41f840f1836 0x2894021c86110c6 0x1e1c3ea81d90c0a) (w 0x48c0858419007e 0x14644c189eb007a 0x268c0198037133e 0x1d9c21c8997134e)) (q (w 0x93438580290d02 0x38cc05c80150032 0x7c00180350096 0x6402d82408033) (w 0x90200cc0150006 0x6600a801907ca 0xd400c83491371 0xd2400c401f8006))) (q (q (w 0xac0aa80298006 0xa45f789b68067 0xc00c87290066 0xc01585388053) (w 0xa6014802b8eea 0x10aa019c7750065 0x26ca01bc0c9031a 0x1a2c5aa403d8692)) (q (w 0x147c25d8b9d092a 0x28d455c80d30196 0x4f43d987b1154e 0x1a04035870b0072) (w 0x10c0ec40398872 0x1c6c302803f144a 0x1f5408884390d02 0x10643c780390f0e)))) (q (q (q (w 0x260c08585190246 0x101438589eb082e 0x7c01e89eb1a82 0x1c2c00c80150006) (w 0x12c0198037158a 0x26da002c029000a 0x1402d89b1076a 0xcc00180190e52)) (q (w 0x32001c0090056 0x185c00b400586ea 0x5e0728296802b 0x30b200cc5e7011d) (w 0xc039401f81f2 0xae001807a8053 0x1cac00b831b1a41 0x174a00bc0030d36))) (q (q (w 0x27040048a230eea 0x244758a228067 0x1e92019c0330006 0x284201bc02b164a) (w 0x2c9401b8039824e 0xe201bc0330012 0x2c9401980090f4a 0x15e45fe89268073)) (q (w 0x1b4411282e5188a 0x22c1f086bd1352 0x7341ce839b0426 0x241c37686f502ae) (w 0x5bc5498a170032 0x58c18b83930c9e 0x263c291869b002e 0x4ec50889ed00d6))))))))) (q (q (q (q (q (q (q (w 0xcc0048003000e 0xe457a8039006e 0x67473140178006 0x2401240198006) (w 0x79a019c017004b 0xe601980378006 0x1c4f780530499 0x5c0198045006a)) (q (w 0x193a01cc0030072 0xe201ec00305fe 0x5e00b80330402 0x184c00240338ede) (w 0x85c2b240058c32 0xac5e640398006 0x26fa01fc009002e 0x1db400b40438056))) (q (q (w 0x249c0db8c44808f 0x8940358299015e 0x5c4f6876f137e 0x11c5088007007e) (w 0x2e52025c009140e 0x842a4816101c6 0x285c3958b9315d2 0x11c508857b0096)) (q (w 0xc0048a070a46 0x16bc35c800c8043 0xbb42898e070da6 0x7ac1ae8191013a) (w 0xe401989bf018e 0x1d9c50b864d07c6 0x1c4f6803f0042 0x11c508802f0bbe)))) (q (q (q (w 0x3600180f70012 0x277404580d100a1 0x22ac2da815902b6 0x14326803915d2) (w 0x1bc437683e3012e 0x5f462040058006 0x42017c8e50a26 0x461e6860d19aa)) (q (w 0x28bc6ce84330615 0xe608b893d0eca 0x22ac00282d903d1 0x1ae404d808b00e2) (w 0xf8c04b864d0d76 0xe43d840058006 0x45c03581c91896 0x140178767142e))) (q (q (w 0x249c04b876d1422 0x1dbc4df83e30022 0x1d9c50b800d120e 0x1c4f6806b0042) (w 0xc0048017007e 0x28440088a6d005a 0x1ac00b876f0eda 0xfc010800d120e)) (q (w 0x16004800713da 0x144d48033053d 0x2c94002c0030012 0x12006c0330c12) (w 0x26e2008c00303ce 0xbec008876715ea 0xc0028035000e 0x265a003c033001a))))) (q (q (q (q (w 0x14019800715ea 0x14c00240078006 0x36b2002c003000e 0x164c0374007931e) (w 0x31c00285ab1b5a 0x3a44df844d0006 0x1a006c0090c46 0x5d450b40078006)) (q (w 0x5dc0058203033a 0x1a32005c003000a 0x1132008c13702be 0x2407489bf000e) (w 0x27b4005844c800f 0x73407489bf000e 0x244d4800d120e 0x1dd45b489c0800f))) (q (q (w 0x1e003800315ea 0x1a005c00315e9 0x36402240078eda 0x5e00183e0801b) (w 0xa12010c0030485 0xc15d402d8006 0xce0018212805f 0xc9201cc0030641)) (q (w 0xc04d403f8006 0x11e0018052808b 0x2a2025c00301d5 0xc1ab40518006) (w 0x156001839080a7 0xe6202bc0031949 0xc07e405d8006 0x18600180dc80bf)))) (q (q (q (w 0x2aba031c0030475 0xc1f140658006 0x1a6001816a80cf 0x5e2036c003018d) (w 0xc0bd406f8006 0x1ce001818680e3 0x12203bc0030339 0xc06f40498006)) (q (w 0xe001804080f7 0x19cc6c58b3d0479 0x398c17e818a8083 0x1cc03580390cb6) (w 0x50c01b89e718fe 0x26dc00289f30d36 0x284400580c30016 0x26da01cc0070012))) (q (q (w 0xe4006876f0016 0x144f980091422 0x13f40384039800e 0x1dc00c8aa10026) (w 0x640048a228033 0x97c3b78039150e 0x661f28039150e 0x1456282010b55)) (q (w 0x6600c80090ede 0x2a1c00c80090085 0x1bc70040438072 0x32ba037c5131882) (w 0x7b40274071841e 0xcd409a88e500b2 0x1ee401189070372 0x8940878b711036)))))) (q (q (q (q (q (w 0x16044618a17124e 0x8e54381990a1a 0x1ac08781a516e1 0x26fc01189ed044a) (w 0xe454380090032 0x614001404f8086 0xec019869f0562 0x53420088ab012e)) (q (w 0xcb408282f1003a 0x154c0368a870656 0x1f445540038c2e 0x1e437786fb00ea) (w 0xc404a865917ce 0x100404b869f0562 0x1e8c12782030586 0x1a04112806b000a))) (q (q (w 0x12c0368a8713da 0x72018c6170aa6 0xc1db84010b1e 0x1f9c3f68a370f72) (w 0x1ac38e806d0062 0x1974543802313da 0x2522001c617044a 0x1e8c12781c903a2)) (q (w 0x1eec3f78ab909ae 0xbe45c7885d10a6 0x1ac50d832d0dd2 0x764f68681044a) (w 0x106401387dd00ad 0x1fac3dc853507d6 0x205440c881b14fe 0x6c02b402780d6)))) (q (q (q (w 0x1e6c16787d70392 0x1ac3d1824f04f6 0xfd200dc681044a 0x2e3c1f586e5054a) (w 0x1fb453f8ab90f72 0xf2c00d87e90fce 0x172c013801d078e 0x249c5368003120e)) (q (w 0x2e41128681009e 0x288c3848a1b000e 0x8c4f6871d001e 0x27ec0218019137e) (w 0xe454380050012 0x19d42b188128007 0x141c2b981210c8e 0x1aec045802906da))) (q (q (w 0x1b40f58def0082 0x1cac07280670c9a 0x33f200dca87142e 0x1c41b6401d879a) (w 0x100401486c50d8e 0x37b433980450116 0x1cac07280670c9a 0x42011ca87142e)) (q (w 0x20bc0e481b3020a 0x8c10d806f11ca 0x249c5368617012e 0x6c48385cb003a) (w 0xc50b806701ca 0x1c2402180070e3a 0x644df800f1446 0x2a1c002800913f6))))) (q (q (q (q (w 0x50453340038072 0x6e48a88f51b66 0x172c0088dd31731 0xed43778bd90036) (w 0x21ac17d850d0b1a 0x1c2401b82250ece 0x26d428c800d022e 0x75c00289b3056a)) (q (w 0x2c740268078801b 0x274410802d0002 0x1a437a805d17b2 0x100462080d105c6) (w 0x17d4037400180da 0x172c0738b9911ca 0x29b40b28001084a 0x2e2c28c886b124e))) (q (q (w 0x16c50389fb022e 0x2b1400481d708be 0x27b2008c005001e 0x440058a070ece) (w 0x1974006802b044a 0x640018009000e 0xd415a400d8072 0x91c47240119372)) (q (w 0x1ec445f83350ed2 0x18346c18ced10ca 0xc1200dc117079a 0x1bc21285b701ce) (w 0x25c41080010c86 0xac00d892714da 0x45c28c806709ca 0x143402d8a07142e)))) (q (q (q (w 0x1c2439d81d708be 0xfa4008800f158a 0x37ea000c009000a 0x1da447286af0a26) (w 0x21943d888bf066a 0xf343068d8319da 0x37c4493401b822e 0x103421281eb0036)) (q (w 0x281c2c889ed0a32 0x2b14384873b03ae 0x2c00283e9001e 0x3400880010056) (w 0xc0048007000a 0x26a2000c0390032 0x44d18a870012 0x2c4cb4003800e))) (q (q (w 0x4cc4d589a90ede 0x4002800317c6 0xe03d8001800e 0x14004804713f5) (w 0x241bf40078002 0x3607c80148017 0x492007c7610001 0x2ef400986f709fa)) (q (w 0x1a6c000872f062e 0x1845cb833e8023 0x1cf402982bd0d7a 0x290418b805f0dea) (w 0x56000872f005e 0x5c426284171721 0x542db80130a6a 0x239428986d107da))))))) (q (q (q (w 0xb0c16282c90596 0x276c193855102a6 0x1f144f689070d36 0x15426b87b314fe) (w 0x4024800f000e 0x36845f340078006 0x2aa45de80210027 0xfc434a83770406)) (q (w 0xbc00283c3000e 0x285c4f686810d36 0x20a43db87eb00ca 0x12400784d70f72) (w 0x32003c0030002 0x44472803f03c6 0xc03282c30596 0x4a006c001025e))) (q (q (w 0xfc03180511552 0x86c101801f04d6 0x249c0068b870d2a 0x1a043db87eb000e) (w 0x3c01e89ed09ae 0x2450b8a230d36 0x124032802f000a 0x1dbc001800b0002)) (q (w 0xc02380008007 0x4023876f004a 0x2400b89be8007 0x402380030002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h44 h63 h64 h92 h114 h116 h120 h122 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4126,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1656 u128 128),(R u63 Z2390 63)⟩,⟨⟨Z258,Z3784,Z258,Z258⟩,(R u21 Z1081 21),(R Z1865 u116 116),Z2657⟩,⟨⟨(R Z509 u76 76),Z3952,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u121 Z1268 121),(R u120 Z2047 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z711,Z4036,Z711,Z711⟩,Z1512,Z2254,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z4159,Z943,Z943⟩,(R u114 Z1750 114),(R Z2434 u127 127)⟩,⟨⟨(R Z298 u69 69),Z3859,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1898 101),(R u120 Z2793 120)⟩,⟨⟨Z532,Z3972,Z532,Z532⟩,(R u92 Z1328 92),(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨⟨Z750,Z4055,Z750,Z750⟩,Z1541,(R u37 Z2296 37),Z3375⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3658,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,Z1785,(R Z2484 u128 128)⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,Z1180,(R u101 Z1941 101),(R Z2858 u127 127)⟩,⟨⟨Z619,Z3993,Z619,Z619⟩,(R u92 Z1421 92),Z2154,(R u121 Z3150 121)⟩,⟨⟨(R u12 Z783 12),Z4077,(R u12 Z783 12),(R u12 Z783 12)⟩,(R u63 Z1562 63),Z2341,Z3447⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3718,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1046 21),Z1819,Z2604⟩,⟨⟨(R u65 Z440 65),Z3912,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1222,(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨(R Z668 u69 69),Z4014,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1452 21),Z2196,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z811,Z4100,Z811,Z811⟩,(R Z1601 u127 127),Z2369,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u50 50),Z4131,(R Z906 u50 50),(R Z906 u50 50)⟩,(R u37 (R u1 Z1677 1) 37),(R u63 Z2399 63)⟩,⟨⟨Z284,Z3793,Z284,Z284⟩,(R u85 Z1104 85),(R Z1869 u116 116),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u12 Z515 12),Z3959,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1282,Z2052,(R u57 Z2952 57)⟩,⟨⟨Z719,Z4040,Z719,Z719⟩,Z1519,Z2261,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,(R u114 Z1755 114),(R u64 Z2451 64)⟩,⟨⟨Z318,Z3864,Z318,Z318⟩,(R u21 Z1142 21),(R u37 Z1909 37),(R u114 Z2797 114)⟩,⟨⟨Z554,Z3979,Z554,Z554⟩,Z1358,(R u121 Z2102 121),(R u121 Z3029 121)⟩,⟨⟨Z764,Z4062,Z764,Z764⟩,Z1545,(R u101 Z2311 101),Z3399⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1005,Z1798,Z2488⟩,⟨⟨Z376,Z3898,Z376,Z376⟩,Z1193,(R u37 Z1960 37),(R u120 Z2901 120)⟩,⟨⟨(R Z643 u5 5),Z3997,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1427 92),(R Z2166 u122 122),(R u64 Z3174 64)⟩,⟨⟨(R u12 Z788 12),Z4082,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1570,Z2347,Z3456⟩⟩,⟨⟨⟨Z160,Z3742,Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),Z1834,Z2619⟩,⟨⟨(R u65 Z450 65),Z3940,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1226 120),Z2016,(R u57 Z2928 57)⟩,⟨⟨Z675,Z4020,Z675,Z675⟩,(R u85 Z1481 85),Z2203,(R u63 Z3237 63)⟩,⟨⟨Z818,Z4107,Z818,Z818⟩,(R u64 Z1615 64),Z2373,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z925 114),Z4138,(R u114 Z925 114),(R u114 Z925 114)⟩,(R u101 (R u65 Z1703 65) 101),Z2409⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,(R u85 Z1108 85),(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u12 Z519 12),Z3964,(R u12 Z519 12),(R u12 Z519 12)⟩,(R (R Z1311 u10 10) u28 28),(R u120 Z2056 120),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z723,Z4045,Z723,Z723⟩,Z1530,(R Z2273 u76 76),Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,Z967,Z1760,Z2465⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,(R u85 Z1156 85),(R u101 Z1932 101),(R u63 Z2823 63)⟩,⟨⟨Z558,Z3984,Z558,Z558⟩,(R Z1365 u28 28),Z2117,Z3052⟩,⟨⟨Z774,Z4067,Z774,Z774⟩,Z1549,(R u101 Z2320 101),Z3432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1015 u28 28),Z1808,(R u114 Z2586 114)⟩,⟨⟨Z404,Z3902,Z404,Z404⟩,Z1213,(R u101 Z1985 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z648,Z4003,Z648,Z648⟩,(R u92 Z1435 92),Z2170,Z3204⟩,⟨⟨Z793,Z4086,Z793,Z793⟩,Z1574,Z2358,Z3467⟩⟩,⟨⟨⟨Z177,Z3756,Z177,Z177⟩,(R u85 Z1066 85),(R Z1844 u44 44),(R Z2641 u116 116)⟩,⟨⟨Z495,Z3944,Z495,Z495⟩,Z1235,Z2024,(R u121 Z2937 121)⟩,⟨⟨(R Z694 u10 10),Z4024,(R Z694 u10 10),(R Z694 u10 10)⟩,(R u85 Z1490 85),Z2218,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z830,Z4114,Z830,Z830⟩,(R Z1627 u28 28),Z2379,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3577,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z930,Z4152,Z930,Z930⟩,Z1727,Z2417⟩,⟨⟨Z293,Z3840,Z293,Z293⟩,(R u85 Z1112 85),(R u101 Z1890 101),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z525,Z3968,Z525,Z525⟩,(R u92 Z1316 92),(R u57 Z2067 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z734,Z4051,Z734,Z734⟩,Z1537,(R u37 Z2284 37),Z3339⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,Z981,Z1773,Z2476⟩,⟨⟨Z344,Z3881,Z344,Z344⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R u120 Z2838 120)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z3988,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,(R u92 Z1372 92),(R (R Z2141 u10 10) u44 44),Z3105⟩,⟨⟨(R u12 Z778 12),Z4072,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1554,Z2330,Z3437⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,Z1027,Z1814,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u1 Z421 1),Z3906,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1218 120),(R u101 Z1995 101),(R u57 Z2917 57)⟩,⟨⟨Z657,Z4008,Z657,Z657⟩,(R u92 (R Z1444 u76 76) 92),(R Z2192 u44 44),(R Z3209 u122 122)⟩,⟨⟨Z801,Z4093,Z801,Z801⟩,Z1585,Z2365,Z3489⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3764,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 (R Z1075 u69 69) 85),Z1851,(R Z2645 u116 116)⟩,⟨⟨Z505,Z3948,Z505,Z505⟩,(R u57 Z1248 57),Z2042,(R u121 Z2941 121)⟩,⟨⟨Z703,Z4031,Z703,Z703⟩,Z1501,Z2222,(R u64 Z3277 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4119,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u92 Z1638 92),(R u63 Z2385 63),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3559,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,Z4127,Z883,Z883⟩,Z1659,(R u63 Z2392 63)⟩,⟨⟨Z262,Z3786,Z262,Z262⟩,(R u21 Z1082 21),Z1866,Z2667⟩,⟨⟨(R Z511 u76 76),Z3954,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u121 Z1271 121),Z2048,(R u57 Z2947 57)⟩,⟨⟨Z714,Z4037,Z714,Z714⟩,Z1513,Z2255,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3603,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z944,Z4165,Z944,Z944⟩,(R u114 Z1752 114),Z2435⟩,⟨⟨Z305,Z3861,Z305,Z305⟩,(R u21 Z1133 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2794 120)⟩,⟨⟨Z538,Z3974,Z538,Z538⟩,Z1331,(R u121 Z2093 121),(R u57 Z3015 57)⟩,⟨⟨Z751,Z4056,Z751,Z751⟩,Z1542,(R u101 Z2304 101),Z3384⟩⟩,⟨⟨⟨Z113,Z3660,Z113,Z113⟩,Z992,Z1788,(R Z2485 u128 128)⟩,⟨⟨Z366,Z3891,Z366,Z366⟩,Z1182,Z1957,(R u120 Z2888 120)⟩,⟨⟨Z621,Z3994,Z621,Z621⟩,(R u92 Z1422 92),Z2158,(R Z3155 u127 127)⟩,⟨⟨(R u12 Z784 12),Z4079,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u63 Z1563 63),Z2342,Z3451⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3721,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1050 21),Z1822,Z2615⟩,⟨⟨(R u65 Z443 65),Z3913,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1223 120),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨(R Z669 u69 69),Z4017,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1461 21),Z2197,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z812,Z4103,Z812,Z812⟩,(R Z1603 u127 127),Z2370,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z908 u50 50),Z4134,(R Z908 u50 50),(R Z908 u50 50)⟩,(R u37 (R u1 Z1678 1) 37),Z2400⟩,⟨⟨Z285,Z3794,Z285,Z285⟩,(R u85 Z1105 85),(R Z1870 u116 116),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u12 Z516 12),Z3961,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1288,(R u120 Z2053 120),(R u57 Z2953 57)⟩,⟨⟨Z720,Z4041,Z720,Z720⟩,Z1524,Z2263,Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,Z956,Z1756,(R Z2457 u44 44)⟩,⟨⟨(R Z323 u5 5),Z3866,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1143 21),(R u37 Z1910 37),(R u114 Z2798 114)⟩,⟨⟨Z555,Z3981,Z555,Z555⟩,(R Z1362 u28 28),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨Z771,Z4063,Z771,Z771⟩,Z1546,(R u101 Z2313 101),Z3401⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1010 u28 28),Z1799,(R Z2511 u50 50)⟩,⟨⟨Z396,Z3899,Z396,Z396⟩,Z1199,(R u37 Z1961 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R Z644 u5 5),Z3998,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1429 92),(R Z2167 u122 122),Z3183⟩,⟨⟨(R u12 Z789 12),Z4083,(R u12 Z789 12),(R u12 Z789 12)⟩,(R u63 Z1571 63),Z2348,Z3458⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3746,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1060 85),(R Z1840 u44 44),Z2636⟩,⟨⟨Z455,Z3941,Z455,Z455⟩,(R u120 Z1227 120),Z2018,(R u57 Z2929 57)⟩,⟨⟨Z687,Z4021,Z687,Z687⟩,(R u85 Z1482 85),Z2211,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z819,Z4108,Z819,Z819⟩,(R u64 Z1616 64),Z2374,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z927 114),Z4139,(R u114 Z927 114),(R u114 Z927 114)⟩,(R u101 (R u65 Z1704 65) 101),Z2412⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,(R u85 Z1109 85),(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u12 Z520 12),Z3965,(R u12 Z520 12),(R u12 Z520 12)⟩,(R (R Z1312 u10 10) u28 28),(R u120 Z2057 120),(R u57 Z3001 57)⟩,⟨⟨Z724,Z4047,Z724,Z724⟩,Z1532,(R Z2275 u76 76),Z3331⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,Z1765,Z2468⟩,⟨⟨Z335,Z3876,Z335,Z335⟩,(R u85 Z1159 85),(R u101 Z1933 101),(R u63 Z2824 63)⟩,⟨⟨(R Z559 u76 76),Z3985,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1366 u28 28),(R Z2138 u44 44),(R u64 Z3063 64)⟩,⟨⟨Z775,Z4068,Z775,Z775⟩,Z1551,(R u101 Z2322 101),Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1017 92),Z1809,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z405,Z3903,Z405,Z405⟩,(R u120 Z1215 120),(R u101 Z1986 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z651,Z4004,Z651,Z651⟩,(R u92 Z1438 92),Z2187,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u12 Z794 12),Z4089,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1580,Z2359,Z3470⟩⟩,⟨⟨⟨Z179,Z3759,Z179,Z179⟩,(R u85 Z1068 85),Z1845,(R Z2642 u116 116)⟩,⟨⟨Z502,Z3945,Z502,Z502⟩,(R u57 Z1239 57),Z2026,(R u121 Z2938 121)⟩,⟨⟨(R Z697 u10 10),Z4025,(R Z697 u10 10),(R Z697 u10 10)⟩,(R u85 Z1493 85),Z2219,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4115,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u92 Z1633 92),Z2380,Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨Z936,Z4156,Z936,Z936⟩,(R Z1735 u50 50),Z2421⟩,⟨⟨(R Z294 u69 69),Z3841,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1128,(R u101 Z1891 101),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z528,Z3969,Z528,Z528⟩,Z1319,(R u57 Z2070 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z740,Z4052,Z740,Z740⟩,Z1538,(R u37 Z2285 37),Z3340⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3652,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,Z1774,Z2479⟩,⟨⟨Z346,Z3882,Z346,Z346⟩,(R u85 Z1169 85),(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z3990,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u92 Z1373 92),(R Z2142 u10 10),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z779,Z4073,Z779,Z779⟩,Z1558,Z2335,Z3439⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3713,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u92 Z1029 92),Z1815,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R Z429 u10 10),Z3907,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1219,(R u101 Z1996 101),(R u57 Z2918 57)⟩,⟨⟨Z660,Z4011,Z660,Z660⟩,(R u92 (R Z1445 u76 76) 92),(R Z2193 u44 44),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z805,Z4097,Z805,Z805⟩,Z1587,Z2366,Z3491⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3769,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u21 Z1077 21),Z1855,Z2646⟩,⟨⟨(R Z506 u76 76),Z3949,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u57 Z1251 57),(R u120 Z2043 120),(R u121 Z2942 121)⟩,⟨⟨Z705,Z4032,Z705,Z705⟩,Z1506,Z2250,(R u64 Z3280 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4121,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u92 Z1643 92),Z2387,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3560,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4128,Z894,Z894⟩,(R u37 (R u1 Z1666 1) 37),(R u63 Z2394 63)⟩,⟨⟨(R Z270 u5 5),Z3789,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1086 21),(R Z1867 u116 116),(R (R Z2670 u50 50) u56 56)⟩,⟨⟨Z512,Z3955,Z512,Z512⟩,(R u121 Z1274 121),(R u120 Z2049 120),(R u57 Z2949 57)⟩,⟨⟨Z715,Z4038,Z715,Z715⟩,Z1517,Z2257,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,(R u65 Z62 65),(R u65 Z62 65)⟩,Z945,Z1753,Z2439⟩,⟨⟨Z308,Z3862,Z308,Z308⟩,(R u21 Z1140 21),Z1905,(R u120 Z2795 120)⟩,⟨⟨Z550,Z3975,Z550,Z550⟩,(R Z1339 u122 122),(R u121 Z2096 121),(R u121 Z3027 121)⟩,⟨⟨Z757,Z4058,Z757,Z757⟩,Z1543,(R u101 Z2307 101),Z3388⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R u65 Z115 65),(R u65 Z115 65)⟩,Z993,Z1796,(R Z2486 u128 128)⟩,⟨⟨Z373,Z3896,Z373,Z373⟩,Z1187,Z1958,(R u120 Z2889 120)⟩,⟨⟨Z622,Z3995,Z622,Z622⟩,(R u92 Z1424 92),Z2161,Z3158⟩,⟨⟨Z786,Z4080,Z786,Z786⟩,Z1565,Z2345,Z3452⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3722,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1052 21),Z1828,Z2616⟩,⟨⟨(R u65 Z446 65),Z3915,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1224 120),Z2009,(R u57 Z2926 57)⟩,⟨⟨(R Z670 u69 69),Z4018,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1467 21),Z2198,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z813,Z4104,Z813,Z813⟩,Z1606,Z2371,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z922 114),Z4135,(R u114 Z922 114),(R u114 Z922 114)⟩,(R u101 (R u65 Z1692 65) 101),(R u63 Z2401 63)⟩,⟨⟨Z286,Z3810,Z286,Z286⟩,(R u85 Z1106 85),(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u12 Z517 12),Z3962,(R u12 Z517 12),(R u12 Z517 12)⟩,(R (R Z1309 u10 10) u28 28),(R u120 Z2054 120),(R u57 Z2956 57)⟩,⟨⟨Z721,Z4043,Z721,Z721⟩,Z1527,Z2266,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,Z959,(R u114 Z1757 114),Z2462⟩,⟨⟨(R Z326 u5 5),Z3868,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1145 21),(R u37 Z1912 37),Z2799⟩,⟨⟨Z556,Z3982,Z556,Z556⟩,(R Z1363 u28 28),(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨⟨Z772,Z4065,Z772,Z772⟩,Z1547,(R u101 Z2316 101),Z3403⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1013 u28 28),Z1800,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z401,Z3900,Z401,Z401⟩,(R Z1205 u56 56),(R u37 Z1969 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z645,Z3999,Z645,Z645⟩,(R u92 Z1431 92),(R Z2168 u122 122),Z3192⟩,⟨⟨(R u12 Z790 12),Z4084,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u63 Z1572 63),Z2353,Z3460⟩⟩,⟨⟨⟨Z173,Z3747,Z173,Z173⟩,(R u85 Z1062 85),(R Z1842 u44 44),Z2637⟩,⟨⟨Z491,Z3942,Z491,Z491⟩,(R u120 Z1228 120),Z2020,(R u121 Z2935 121)⟩,⟨⟨(R Z692 u10 10),Z4022,(R Z692 u10 10),(R Z692 u10 10)⟩,(R u85 Z1487 85),Z2214,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z823,Z4111,Z823,Z823⟩,(R u64 Z1621 64),Z2375,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z928 114),Z4148,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1712,Z2413⟩,⟨⟨Z290,Z3833,Z290,Z290⟩,(R u85 Z1110 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u12 Z521 12),Z3966,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1313 u10 10),Z2059,(R u57 Z3002 57)⟩,⟨⟨Z730,Z4048,Z730,Z730⟩,Z1533,Z2276,Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,Z1770,Z2472⟩,⟨⟨Z336,Z3879,Z336,Z336⟩,(R u85 Z1166 85),(R u101 Z1934 101),(R u63 Z2826 63)⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z3986,(R (R u12 (R Z586 u10 10) 12) u28 28),(R (R u12 (R Z586 u10 10) 12) u28 28)⟩,Z1367,(R (R Z2139 u10 10) u44 44),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z776,Z4069,Z776,Z776⟩,Z1552,Z2325,Z3434⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1020 92),Z1811,(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z406,Z3904,Z406,Z406⟩,Z1216,(R u101 Z1987 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z654,Z4006,Z654,Z654⟩,(R u92 (R Z1441 u76 76) 92),Z2188,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 Z795 12),Z4090,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1582,Z2361,Z3471⟩⟩,⟨⟨⟨Z180,Z3762,Z180,Z180⟩,(R u85 Z1069 85),Z1846,(R Z2643 u116 116)⟩,⟨⟨Z503,Z3946,Z503,Z503⟩,(R u57 Z1242 57),Z2029,(R u121 Z2939 121)⟩,⟨⟨Z701,Z4027,Z701,Z701⟩,Z1496,Z2220,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4117,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1635,Z2382,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z4157,Z941,Z941⟩,(R Z1737 u50 50),Z2426⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,(R u101 Z1894 101),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z530,Z3970,Z530,Z530⟩,(R u92 Z1325 92),(R u57 Z2074 57),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z747,Z4053,Z747,Z747⟩,Z1539,(R u37 Z2287 37),Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3653,(R u1 Z102 1),(R u1 Z102 1)⟩,Z983,Z1775,(R Z2482 u128 128)⟩,⟨⟨(R Z349 u69 69),Z3883,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1939 101),(R u120 Z2842 120)⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z3991,(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,(R u92 Z1375 92),(R (R Z2143 u10 10) u44 44),(R u121 Z3137 121)⟩,⟨⟨Z781,Z4074,Z781,Z781⟩,Z1559,Z2336,Z3445⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3715,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u92 Z1032 92),Z1817,Z2594⟩,⟨⟨(R u65 Z434 65),Z3908,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,(R u101 Z1997 101),(R u57 Z2921 57)⟩,⟨⟨(R Z665 u69 69),Z4012,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 (R Z1446 u76 76) 92),(R Z2194 u44 44),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z806,Z4098,Z806,Z806⟩,Z1591,Z2367,Z3495⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3773,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u21 Z1078 21),Z1857,Z2655⟩,⟨⟨(R Z507 u76 76),Z3950,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1256,(R u120 Z2045 120),(R u121 Z2943 121)⟩,⟨⟨Z707,Z4034,Z707,Z707⟩,Z1507,Z2251,(R u64 Z3283 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4122,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u92 Z1644 92),(R u63 Z2388 63),Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z4130,Z897,Z897⟩,(R u37 (R u1 Z1672 1) 37),Z2395⟩,⟨⟨(R Z272 u5 5),Z3792,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1103 85),(R Z1868 u116 116),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u12 Z513 12),Z3958,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u121 Z1277 121),(R u120 Z2051 120),(R u57 Z2950 57)⟩,⟨⟨Z718,Z4039,Z718,Z718⟩,Z1518,Z2260,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,Z946,(R u114 Z1754 114),(R u64 Z2445 64)⟩,⟨⟨Z309,Z3863,Z309,Z309⟩,(R u21 Z1141 21),(R u37 Z1906 37),(R u114 Z2796 114)⟩,⟨⟨Z551,Z3978,Z551,Z551⟩,Z1341,(R u121 Z2100 121),(R u121 Z3028 121)⟩,⟨⟨Z763,Z4059,Z763,Z763⟩,Z1544,(R u101 Z2310 101),Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,Z999,Z1797,(R Z2487 u128 128)⟩,⟨⟨Z375,Z3897,Z375,Z375⟩,Z1188,(R u37 Z1959 37),(R u120 Z2895 120)⟩,⟨⟨(R Z642 u5 5),Z3996,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1425 92),(R Z2164 u122 122),(R u64 Z3161 64)⟩,⟨⟨Z787,Z4081,Z787,Z787⟩,(R u63 Z1566 63),Z2346,Z3454⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3724,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1057 21),Z1831,Z2618⟩,⟨⟨(R u65 Z449 65),Z3916,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1225,Z2011,(R u57 Z2927 57)⟩,⟨⟨Z671,Z4019,Z671,Z671⟩,(R u85 Z1475 85),Z2201,(R u63 Z3227 63)⟩,⟨⟨Z817,Z4105,Z817,Z817⟩,Z1609,Z2372,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z924 114),Z4136,(R u114 Z924 114),(R u114 Z924 114)⟩,(R u101 (R u65 Z1698 65) 101),(R u63 Z2402 63)⟩,⟨⟨Z287,Z3821,Z287,Z287⟩,(R u85 Z1107 85),(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u12 Z518 12),Z3963,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1310 u28 28),Z2055,Z2999⟩,⟨⟨Z722,Z4044,Z722,Z722⟩,Z1529,(R Z2271 u76 76),Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,Z962,(R u114 Z1758 114),Z2463⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,Z1154,(R u37 Z1915 37),Z2806⟩,⟨⟨Z557,Z3983,Z557,Z557⟩,(R Z1364 u28 28),Z2112,(R u121 Z3041 121)⟩,⟨⟨Z773,Z4066,Z773,Z773⟩,Z1548,(R u101 Z2317 101),Z3427⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u28 28),Z1801,(R u114 Z2573 114)⟩,⟨⟨Z403,Z3901,Z403,Z403⟩,(R Z1206 u56 56),(R u37 Z1972 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z647,Z4000,Z647,Z647⟩,(R u92 Z1433 92),(R Z2169 u122 122),Z3194⟩,⟨⟨Z792,Z4085,Z792,Z792⟩,(R u63 Z1573 63),Z2356,Z3465⟩⟩,⟨⟨⟨Z174,Z3749,Z174,Z174⟩,(R u85 Z1064 85),(R Z1843 u44 44),Z2639⟩,⟨⟨Z492,Z3943,Z492,Z492⟩,Z1229,Z2022,(R u121 Z2936 121)⟩,⟨⟨(R Z693 u10 10),Z4023,(R Z693 u10 10),(R Z693 u10 10)⟩,(R u85 Z1488 85),Z2217,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R Z824 u76 76),Z4112,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u64 Z1626 64),Z2377,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z929 114),Z4151,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1723,Z2415⟩,⟨⟨Z291,Z3835,Z291,Z291⟩,(R u85 Z1111 85),(R u101 Z1889 101),Z2753⟩,⟨⟨(R u12 Z522 12),Z3967,(R u12 Z522 12),(R u12 Z522 12)⟩,(R (R Z1314 u10 10) u28 28),Z2064,(R u57 Z3003 57)⟩,⟨⟨Z731,Z4050,Z731,Z731⟩,Z1536,(R u37 Z2278 37),Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,Z1771,Z2474⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,(R u85 Z1167 85),(R u101 Z1936 101),(R Z2829 u56 56)⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z3987,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,(R u92 Z1369 92),(R (R Z2140 u10 10) u44 44),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z777,Z4070,Z777,Z777⟩,Z1553,Z2329,Z3436⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1026 92),Z1813,(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨(R u1 Z417 1),Z3905,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1217 120),(R u101 Z1988 101),(R u57 Z2914 57)⟩,⟨⟨Z656,Z4007,Z656,Z656⟩,(R u92 (R Z1443 u76 76) 92),(R Z2191 u44 44),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u12 Z796 12),Z4092,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1584,Z2362,Z3488⟩⟩,⟨⟨⟨Z183,Z3763,Z183,Z183⟩,(R u85 Z1073 85),Z1849,(R Z2644 u116 116)⟩,⟨⟨Z504,Z3947,Z504,Z504⟩,(R u57 Z1245 57),(R Z2035 u56 56),(R u121 Z2940 121)⟩,⟨⟨Z702,Z4028,Z702,Z702⟩,Z1500,Z2221,(R u64 Z3276 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4118,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u92 Z1637 92),Z2383,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3598,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,Z4158,Z942,Z942⟩,Z1749,(R Z2429 u127 127)⟩,⟨⟨(R Z297 u69 69),Z3858,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1895 101),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z531,Z3971,Z531,Z531⟩,(R u92 Z1326 92),(R u57 Z2076 57),(R u57 Z3013 57)⟩,⟨⟨Z749,Z4054,Z749,Z749⟩,Z1540,(R u37 Z2291 37),Z3372⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3656,(R u1 Z103 1),(R u1 Z103 1)⟩,Z985,Z1782,Z2483⟩,⟨⟨(R Z352 u69 69),Z3885,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1171 85),(R u101 Z1940 101),Z2851⟩,⟨⟨Z618,Z3992,Z618,Z618⟩,Z1393,Z2144,(R u121 Z3138 121)⟩,⟨⟨(R u12 Z782 12),Z4076,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u63 Z1560 63),Z2340,Z3446⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3716,(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1038 u116 116),Z1818,Z2598⟩,⟨⟨(R u65 Z437 65),Z3909,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1221 120),(R u101 Z1998 101),(R u57 Z2922 57)⟩,⟨⟨(R Z666 u69 69),Z4013,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1449 21),(R Z2195 u44 44),(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨Z807,Z4099,Z807,Z807⟩,Z1596,Z2368,Z3498⟩⟩,⟨⟨⟨Z247,Z3774,Z247,Z247⟩,(R u21 Z1079 21),Z1859,Z2656⟩,⟨⟨(R Z508 u76 76),Z3951,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u121 Z1265 121),Z2046,(R u121 Z2944 121)⟩,⟨⟨Z709,Z4035,Z709,Z709⟩,Z1511,Z2252,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4124,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u92 Z1649 92),Z2389,Z3545⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
