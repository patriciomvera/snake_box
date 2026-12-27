import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2691014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424613) (lf 57349) (lf 57349)) (lf 15503581351) (lf 745551) (lf 893035)) (node (node (lf 774704907479523460) (lf 131951059927056) (lf 774704907479523460) (lf 774704907479523460)) (lf 11745419407) (lf 132505178579089) (lf 8892402629997261095088)) (node (node (lf 7822230220957683957892) (lf 123157382692916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685107355) (lf 68725718605853) (lf 114852565098911132447113276)) (node (node (lf 999887088878043278) (lf 131956831289446) (lf 999887088878043278) (lf 999887088878043278)) (lf 141300197744817) (lf 1585320401457348640) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 96768164659336) (lf 5436448781) (lf 110016382146554406048989228)) (node (node (lf 114910844690577) (lf 131951596797976) (lf 114910844690577) (lf 114910844690577)) (lf 106114751766673) (lf 1744981) (lf 2007219)) (node (node (lf 10738671764) (lf 131954281152576) (lf 10738671764) (lf 10738671764)) (lf 95509714830349899919622172) (lf 139103053766813) (lf 210014103650366)) (node (lf 53328528777233) (lf 811075) (lf 6913040483) (lf 3522881))) (node (node (node (lf 4764917767) (lf 3473785) (lf 4764917767) (lf 4764917767)) (lf 1925295) (lf 6376005711) (lf 1957999)) (node (node (lf 46731190509587) (lf 138548935098396) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 1761367) (lf 958517)) (node (node (lf 837756402579759250) (lf 16107044931) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 1826911) (lf 3350935)) (node (lf 106113677893785) (lf 125908377247941) (lf 9003074083391570215076) (lf 3342667))) (node (node (node (lf 9731907717) (lf 3473791) (lf 9731907717) (lf 9731907717)) (lf 15906218149) (lf 62128917192783) (lf 1974385)) (node (node (lf 117108525670547) (lf 12885426211) (lf 117108525670547) (lf 117108525670547)) (lf 12752142502) (lf 104576584825608357357961242) (lf 25233883240)) (node (node (lf 121506840682645) (lf 15772336214) (lf 121506840682645) (lf 121506840682645)) (lf 12819325087) (lf 105784551419033653416149022) (lf 3178789)) (node (lf 55528357404677) (lf 127007486173319) (lf 62129454243941) (lf 3539287)))) (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (lf 11745419399) (lf 1794253) (lf 1941739)) (node (node (lf 17043571204103) (lf 10200834072) (lf 17043571204103) (lf 17043571204103)) (lf 8781505959783715618958) (lf 8855446076609906966672) (lf 1007733)) (node (node (lf 47830433718279) (lf 15772057652) (lf 47830433718279) (lf 47830433718279)) (lf 1548349) (lf 68725987057741) (lf 139104127525053)) (node (node (lf 999903581552459918) (lf 16912449643) (lf 999903581552459918) (lf 999903581552459918)) (lf 141300197728417) (lf 123710025212065) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (lf 127555161342088) (lf 14027432133) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 98966515908636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16174686353) (lf 12544308438262509879316) (lf 2023603)) (node (node (lf 32437673631771) (lf 14362001475) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 139103322218701) (lf 141303419248833)) (node (lf 53330676293657) (lf 1859779) (lf 1876069) (lf 3260741))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 7449731143) (lf 7584211023)) (node (node (lf 46731190542357) (lf 10603749406) (lf 46731190542357) (lf 46731190542357)) (lf 4094074917) (lf 1540278906820018198) (lf 7852564565)) (node (node (lf 33537319477275) (lf 117661971955796) (lf 33537319477275) (lf 33537319477275)) (lf 1564735) (lf 53332690001999) (lf 3547567)) (node (lf 106113677861009) (lf 1630279) (lf 61029808365639) (lf 3342673))) (node (node (node (lf 1122437) (lf 85771570872336) (lf 1122437) (lf 1122437)) (lf 8707709976289488437388) (lf 12396644407632502292496) (lf 13577312605488510992464)) (node (node (lf 117108525703317) (lf 14362001443) (lf 117108525703317) (lf 117108525703317)) (lf 16510337190) (lf 14832853147) (lf 8389615675)) (node (node (lf 8117414157133615939732) (lf 126458870415456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592317) (lf 123710025162911) (lf 3326245)) (node (lf 15369347237) (lf 13356277897) (lf 1621357445551800420) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 11879637157) (lf 1925327) (lf 1941613)) (node (node (lf 113811198713999) (lf 13087473688) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 6107619411) (lf 1007667)) (node (node (lf 18143619768341) (lf 13087801408) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311925) (lf 68725718556701) (lf 9445872513899808129212)) (node (lf 53328528793629) (lf 1153027620231151776) (lf 141302345474209) (lf 3326265))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (lf 876591) (lf 15906480325) (lf 132507057627309)) (node (node (lf 3422724115) (lf 116558702215196) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 121510330671253) (lf 1859795)) (node (node (lf 102815008792731) (lf 15301640259) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 139103053717661) (lf 141303352131776)) (node (lf 123705863954589) (lf 11953868503918561476612) (lf 107598678076773038304280612) (lf 3211591))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 13745036271623) (lf 13745036271623)) (lf 7315234853) (lf 14966989007) (lf 7449731119)) (node (node (lf 46732801187861) (lf 123155906297886) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 122060220809414) (lf 16980549845)) (node (node (lf 51131384602653) (lf 14227955796) (lf 51131384602653) (lf 51131384602653)) (lf 4228341791) (lf 53332689936415) (lf 3293461)) (node (lf 8264866511433774596240) (lf 12027736546106338197510) (lf 13208364209916567142438) (lf 3473749))) (node (node (node (lf 1253513) (lf 105562780467216) (lf 1253513) (lf 1253513)) (lf 7449485359) (lf 14027448465) (lf 141303419347177)) (node (node (lf 99516339626117) (lf 1925155) (lf 99516339626117) (lf 99516339626117)) (lf 532505) (lf 14698569883) (lf 16980598971)) (node (node (lf 34636831121435) (lf 138553498501216) (lf 34636831121435) (lf 34636831121435)) (lf 4362592289) (lf 1008928926708973774) (lf 3326247)) (node (lf 99517413499013) (lf 14027366537) (lf 16175145191) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 15637815463) (lf 1679437) (lf 68727060930637)) (node (node (lf 927837191354318991) (lf 125354526933016) (lf 927837191354318991) (lf 927837191354318991)) (lf 106114751783057) (lf 14295916691) (lf 2023669)) (node (node (lf 10330320810210796666888) (lf 125357211287616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570810925) (lf 123709890978005) (lf 7449862207)) (node (lf 53330676293663) (lf 1597507) (lf 9445746397716005126304) (lf 3211583))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 15906480269) (lf 139104127393965)) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 1098999269653364884) (lf 2007157)) (node (node (lf 120409073885339) (lf 876611) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472861) (lf 9298167940976811344028) (lf 3227907)) (node (lf 106113677910161) (lf 13758931077) (lf 9003074085041039229124) (lf 3195211))) (node (node (node (lf 10268778631) (lf 3359103) (lf 10268778631) (lf 10268778631)) (lf 11879686285) (lf 16040714439) (lf 132507191861423)) (node (node (lf 86321931657363) (lf 15771877406) (lf 86321931657363) (lf 86321931657363)) (lf 1098981675319574676) (lf 1108007568553951430) (lf 16443416757)) (node (node (lf 103914654638235) (lf 123159664394326) (lf 103914654638235) (lf 103914654638235)) (lf 106115691405471) (lf 6376087583) (lf 3522841)) (node (lf 417827) (lf 15503909063) (lf 9076843046387410583718) (lf 3408215))) (node (node (node (lf 95118293082253) (lf 123154966773776) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 16174948557) (lf 141303419314353)) (node (node (lf 6641530511650192507012) (lf 12080144436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094124083) (lf 68725987057755) (lf 14020088513050675347548)) (node (node (lf 86441664369572614550798350) (lf 131956697071716) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115691421873) (lf 53332690051153) (lf 3309867)) (node (lf 1368103) (lf 127556637982856) (lf 16175145189) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (lf 1368199) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 918828891648401540) (lf 138548129792016) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 16175079633) (lf 9445818464107209818288)) (node (node (lf 7822230220957885309060) (lf 125356405981236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819325083) (lf 53332555767885) (lf 14020088509751603462204)) (node (node (lf 999903581619609754) (lf 138553901154406) (lf 999903581619609754) (lf 999903581619609754)) (lf 141300197744801) (lf 12986944728738600452128) (lf 3309875))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 127555161342116) (lf 6241755205) (lf 110016824881924623630434348)) (node (node (lf 7674566190327676371080) (lf 138548666662936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 51132995510293) (lf 2056439)) (node (node (lf 10268868744) (lf 138551351017536) (lf 10268868744) (lf 10268868744)) (lf 106115557187765) (lf 123709890928845) (lf 141304224686305)) (node (lf 53330676293661) (lf 1614019) (lf 106993846205060452603936802) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 7449747535) (lf 7584211047)) (node (node (lf 46732801122323) (lf 10603487262) (lf 46732801122323) (lf 46732801122323)) (lf 4094074931) (lf 52232641372183) (lf 8389566565)) (node (node (lf 981886983952629915) (lf 16107724912) (lf 981886983952629915) (lf 981886983952629915)) (lf 7084401006900703232156) (lf 53332690034775) (lf 3416479)) (node (lf 123705863938201) (lf 117111747289221) (lf 9003074085041038983332) (lf 3178833))) (node (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (lf 12684992653) (lf 62127843434513) (lf 62129856946281)) (node (node (lf 117110136283283) (lf 548899) (lf 117110136283283) (lf 117110136283283)) (lf 135252682358950) (lf 14967087323) (lf 2056315)) (node (node (lf 121506572181645) (lf 131955757547606) (lf 121506572181645) (lf 121506572181645)) (lf 12819226783) (lf 123710025195735) (lf 3227941)) (node (lf 10773132750418740527108) (lf 127008023044231) (lf 7047274597) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (lf 15503581351) (lf 1925325) (lf 1958123)) (node (node (lf 87420906365063) (lf 98966247473176) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 1728595) (lf 958547)) (node (node (lf 47830836371475) (lf 131953475846196) (lf 47830836371475) (lf 47830836371475)) (lf 68723839311931) (lf 68725987057693) (lf 9445872513900345131228)) (node (node (lf 1318945) (lf 16913358972) (lf 1318945) (lf 1318945)) (lf 141300197630113) (lf 141302345490593) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (lf 127555161325704) (lf 14832771277) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 105563585773596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 12544308434414017740820) (lf 2056419)) (node (node (lf 50029859676187) (lf 14362894422) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 139103322218653) (lf 141304157569248)) (node (lf 53330676293649) (lf 1613893) (lf 59930162520133) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 5302181903) (lf 7584210991)) (node (node (lf 46730922074117) (lf 13087522846) (lf 46730922074117) (lf 46730922074117)) (lf 4094074901) (lf 1540282755446259734) (lf 7852564533)) (node (node (lf 51129237069845) (lf 123159530176596) (lf 51129237069845) (lf 51129237069845)) (lf 4362592315) (lf 6510338135) (lf 3383707)) (node (lf 123705863905425) (lf 56630687948871) (lf 13208364209916567371846) (lf 3375445))) (node (node (node (lf 10268844169) (lf 86871082516496) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 12396716465226540220432) (lf 13577312605488510992432)) (node (node (lf 99516071190661) (lf 15033172003) (lf 99516071190661) (lf 99516071190661)) (lf 135252682358950) (lf 14967070931) (lf 1007707)) (node (node (lf 8117414155484147122316) (lf 15033262176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356260913) (lf 123710025097375) (lf 3227943)) (node (lf 12148056197) (lf 15638077639) (lf 132506789404901) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 11208532105) (lf 1794243) (lf 68727060930661)) (node (node (lf 96217938911367) (lf 116558433779736) (lf 96217938911367) (lf 96217938911367)) (lf 11215908654132681342992) (lf 5839151123) (lf 811091)) (node (node (lf 1677910037) (lf 116561118134336) (lf 1677910037) (lf 1677910037)) (lf 35738221912093) (lf 68725718491165) (lf 9335178535360133824700)) (node (lf 53328528793625) (lf 9445602264933595480224) (lf 1153045214564942032) (lf 3178813))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (lf 483363) (lf 13758931085) (lf 139104127590605)) (node (node (lf 3422740499) (lf 117658213859356) (lf 3422740499) (lf 3422740499)) (lf 11289668610479358230546) (lf 134705007206549) (lf 1859763)) (node (node (lf 120407194837147) (lf 15302418532) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 139103053652125) (lf 3162371)) (node (lf 88521357598865) (lf 11953940561512599404548) (lf 107598678058756990325784612) (lf 3227975))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 46732801122309) (lf 125354929586206) (lf 46732801122309) (lf 46732801122309)) (lf 134702322458773) (lf 135254830145746) (lf 16980549813)) (node (node (lf 85837127663781805736280084) (lf 15772319828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228243487) (lf 6510338079) (lf 3211543)) (node (lf 8265006124671624773776) (lf 14430101703) (lf 13208364209366475784230) (lf 3490133))) (node (node (node (lf 24740957921293) (lf 13087408144) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 132506252353743) (lf 141303419347153)) (node (node (lf 117108525670533) (lf 16107044899) (lf 117108525670533) (lf 117108525670533)) (lf 171528109326360) (lf 9224371956933029675162) (lf 1135045110511911098)) (node (node (lf 34636831121431) (lf 126459138850916) (lf 34636831121431) (lf 34636831121431)) (lf 35738356162593) (lf 1008928926708908190) (lf 3162411)) (node (lf 125906229502117) (lf 127557309087940) (lf 16175145191) (lf 3440993)))) (node (node (node (node (lf 106662426886276) (lf 3211631) (lf 106662426886276) (lf 106662426886276)) (lf 11879620745) (lf 5436448837) (lf 68727060930605)) (node (node (lf 927837191354310790) (lf 126454038577176) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607919) (lf 14698602707) (lf 2056437)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 68723570810909) (lf 139103322218715) (lf 210014909087838)) (node (lf 18143888220177) (lf 565315) (lf 1153045214564843680) (lf 3244351))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 8707854109071898083468) (lf 8855504637150434525356)) (node (node (lf 945853788618653843) (lf 10469859356) (lf 945853788618653843) (lf 945853788618653843)) (lf 1532083) (lf 1098995421161226388) (lf 1024117)) (node (node (lf 102815008776339) (lf 1925187) (lf 102815008776339) (lf 102815008776339)) (lf 103915996946589) (lf 9298167940976811278492) (lf 3252619)) (node (lf 123705863954577) (lf 15369674949) (lf 9003074085041039229092) (lf 3244363))) (node (node (node (lf 10268778631) (lf 3383707) (lf 10268778631) (lf 10268778631)) (lf 15906250925) (lf 16040845519) (lf 131407143362735)) (node (node (lf 99516071190675) (lf 131951999451166) (lf 99516071190675) (lf 99516071190675)) (lf 1098977826827436180) (lf 1794139) (lf 16577781975)) (node (node (lf 121506840682651) (lf 125358687682646) (lf 121506840682651) (lf 121506840682651)) (lf 12953575599) (lf 6376054863) (lf 3277083)) (node (lf 811043) (lf 14430036103) (lf 9076870068535266164902) (lf 3424599))) (node (node (node (lf 112710479126669) (lf 125353990062096) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 14027432081) (lf 141303419117745)) (node (node (lf 7822122132367603810436) (lf 13087703092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228341811) (lf 53332555816989) (lf 14020088513050675347516)) (node (node (lf 86441664369572614550765582) (lf 138553766936676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691421857) (lf 53332689952801) (lf 3326251)) (node (lf 1324083581831888902) (lf 127557309087880) (lf 1908965) (lf 3309923))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (lf 1892519) (lf 1695949) (lf 876643)) (node (node (lf 918828892453732493) (lf 85772107743256) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226767) (lf 15101206673) (lf 9445818464106941382832)) (node (node (lf 47830433718291) (lf 126455917625396) (lf 47830433718291) (lf 47830433718291)) (lf 16845889723) (lf 68725987057749) (lf 141304224653501)) (node (node (lf 8191210140627843104910) (lf 16107044971) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557105825) (lf 1585320401457250336) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (lf 1044931881714614408) (lf 7315497029) (lf 110016824868412175078228012)) (node (node (lf 7674638247921714299016) (lf 86871887822876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460881) (lf 12544308438262509879364) (lf 2023651)) (node (node (lf 10738671752) (lf 14227767363) (lf 10738671752) (lf 10738671752)) (lf 106115557187741) (lf 139103322218709) (lf 141304224686273)) (node (lf 35736342700049) (lf 1630403) (lf 15504023779) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (lf 128655344124076) (lf 5436465167) (lf 62129856897103)) (node (node (lf 15944596496389) (lf 98966650126366) (lf 15944596496389) (lf 15944596496389)) (lf 3557187621) (lf 1540282755446358086) (lf 8389566549)) (node (node (lf 981886983818403986) (lf 16912449603) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401632412) (lf 6510338139) (lf 3449251)) (node (lf 106113677893777) (lf 125908377182341) (lf 1892455) (lf 3211601))) (node (node (node (lf 10268778629) (lf 3539327) (lf 10268778629) (lf 10268778629)) (lf 15906349229) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 86321931657349) (lf 1597475) (lf 86321931657349) (lf 86321931657349)) (lf 16510337202) (lf 14832853203) (lf 1024123)) (node (node (lf 6936696433977169445004) (lf 138552827412566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 864796144299262110) (lf 123710025195679) (lf 3260709)) (node (lf 12148121765) (lf 8486466157489704943750) (lf 7584161895) (lf 3440987)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 1695939) (lf 1925347)) (node (node (lf 96217938927759) (lf 105563317338136) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688721) (lf 5839167571) (lf 1007715)) (node (node (lf 10256524826167014998022) (lf 138550545711156) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 68723570860085) (lf 68725718556749) (lf 9445872513900345131196)) (node (node (lf 18144022470673) (lf 138554572243056) (lf 18144022470673) (lf 18144022470673)) (lf 869299194305052832) (lf 141302345474257) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (lf 368675) (lf 15906513101) (lf 139104396091597)) (node (node (lf 1204243) (lf 10469531676) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 102762974726246480931749908) (lf 2056403)) (node (node (lf 10404369013426366930962) (lf 15033172035) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021021) (lf 139103053717709) (lf 141304157569216)) (node (lf 88521357631641) (lf 55531042086981) (lf 59930430971973) (lf 3342661))) (node (node (node (lf 891803995215036551) (lf 3391869) (lf 891803995215036551) (lf 891803995215036551)) (lf 7315267629) (lf 7449862223) (lf 7449927759)) (node (node (lf 46732801155093) (lf 116558836432926) (lf 46732801155093) (lf 46732801155093)) (lf 3557072917) (lf 135804653068487) (lf 7852433461)) (node (node (lf 51131384569883) (lf 125358553464916) (lf 51131384569883) (lf 51131384569883)) (lf 4362592303) (lf 53332690001951) (lf 3178773)) (node (lf 123708011454617) (lf 56630687883271) (lf 13208364209916567371814) (lf 3391829))) (node (node (node (lf 10268844169) (lf 9663963152) (lf 10268844169) (lf 10268844169)) (lf 3288719399) (lf 15101206735) (lf 13577312605488242360368)) (node (node (lf 117108257235077) (lf 15301640227) (lf 117108257235077) (lf 117108257235077)) (lf 532533) (lf 16846151899) (lf 1007675)) (node (node (lf 8117414157133615890572) (lf 15772418144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356260897) (lf 122610245099679) (lf 3260711)) (node (lf 15369412773) (lf 14027382921) (lf 15638257893) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (lf 15637733541) (lf 1925339) (lf 62129722662989)) (node (node (lf 927828394321764486) (lf 117657945423896) (lf 927828394321764486) (lf 927828394321764486)) (lf 12953460911) (lf 14430150867) (lf 679987)) (node (node (lf 2214797335) (lf 117660629778496) (lf 2214797335) (lf 2214797335)) (lf 68723839311917) (lf 105180088500219139439820828) (lf 9445872510601273245884)) (node (lf 35736342749201) (lf 1153027620231053472) (lf 1013431976714698912) (lf 3277117))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (lf 876603) (lf 15906611405) (lf 139104127590573)) (node (node (lf 10403094675) (lf 123155772080156) (lf 10403094675) (lf 10403094675)) (lf 1482931) (lf 1098999269653364932) (lf 1728691)) (node (node (lf 102814874558611) (lf 15435874371) (lf 102814874558611) (lf 102814874558611)) (lf 106115557073053) (lf 9298167940976811344076) (lf 3187075)) (node (lf 106113677910169) (lf 14295867589) (lf 107598678076773038304034852) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 3506557) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 14027448463) (lf 132507192058063)) (node (node (lf 83417800140907063963435012) (lf 126454441230366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846776247694688404) (lf 135254360342726) (lf 16443547861)) (node (node (lf 85837127663781805736230924) (lf 131955623329876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11732417495893935505438) (lf 6376087639) (lf 3227927)) (node (lf 303139) (lf 15503843527) (lf 9076870068535266394310) (lf 3539285))) (node (node (node (lf 42333143965709) (lf 116557896908816) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 123709085573265) (lf 141303419347121)) (node (node (lf 117110136348821) (lf 16912449571) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 1810525) (lf 2072701)) (node (node (lf 86441664234464075638292494) (lf 15301697636) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 4362575921) (lf 1004422578034032798) (lf 3195179)) (node (lf 125906229436549) (lf 114362498449544) (lf 1908967) (lf 3473761)))) (node (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (lf 15637815461) (lf 6241787981) (lf 68726792429645)) (node (node (lf 1187857) (lf 10201423896) (lf 1187857) (lf 1187857)) (lf 12953460909) (lf 14430134419) (lf 2007267)) (node (node (lf 87971199090824) (lf 12885778496) (lf 87971199090824) (lf 87971199090824)) (lf 68723570745373) (lf 139103053766869) (lf 210014909087806)) (node (lf 53328528777241) (lf 581699) (lf 1153045214430625952) (lf 3309887))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (lf 1925293) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 1220629) (lf 15771861020) (lf 1220629) (lf 1220629)) (lf 1466515) (lf 9003002017000365523092) (lf 958565)) (node (node (lf 120407194820755) (lf 1597547) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 9298154428528259072156) (lf 3293443)) (node (lf 123708011454623) (lf 14295801989) (lf 8707908163813707907236) (lf 3260747))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (lf 12684992677) (lf 14966972559) (lf 1080995317913600174)) (node (node (lf 117108257235091) (lf 138549069316126) (lf 117108257235091) (lf 117108257235091)) (lf 9002857884217955877012) (lf 6376104027) (lf 2023655)) (node (node (lf 121506572230797) (lf 126458199326806) (lf 121506572230797) (lf 121506572230797)) (lf 12953575583) (lf 6376054815) (lf 3522845)) (node (lf 1351717) (lf 15503777927) (lf 9076870067985174806694) (lf 3473751))) (node (node (node (lf 95118293049477) (lf 126453501706256) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 7822230220957885309074) (lf 116560312827956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819341499) (lf 68725718605909) (lf 14020088513050675216444)) (node (node (lf 122608365609119) (lf 15435915366) (lf 122608365609119) (lf 122608365609119)) (lf 141300197744829) (lf 1585320401457348688) (lf 3178801)) (node (lf 1433767) (lf 127557309071496) (lf 1974505) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (lf 15503515783) (lf 1679555) (lf 1007723)) (node (node (lf 918828892453707908) (lf 86871619387416) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 16174948497) (lf 9445818463007429755056)) (node (node (lf 47830836387863) (lf 12080472116) (lf 47830836387863) (lf 47830836387863)) (lf 9224227824150620029082) (lf 53332555767837) (lf 139104664395965)) (node (node (lf 999903581619609742) (lf 16108052592) (lf 999903581619609742) (lf 999903581619609742)) (lf 141300197728433) (lf 1585320401323032608) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (lf 127554490237064) (lf 7315628109) (lf 139104396091621)) (node (node (lf 7674638256168252850316) (lf 10469269532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16174817457) (lf 12544200348022960848916) (lf 2023635)) (node (node (lf 87971199090824) (lf 14228676692) (lf 87971199090824) (lf 87971199090824)) (lf 139101174472891) (lf 123709890928797) (lf 141304224555201)) (node (lf 53328528744465) (lf 1728707) (lf 1053968771944571074) (lf 3227973))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 6375989319) (lf 62129856897071)) (node (node (lf 29139004497941) (lf 105563719991326) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834773) (lf 1540282755446358038) (lf 8389566517)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 9298010295745849426076) (lf 53332690034719) (lf 3514795)) (node (lf 123708011454621) (lf 8412670172895966150788) (lf 61029942616135) (lf 3293521))) (node (node (node (lf 10268778629) (lf 83572547584016) (lf 10268778629) (lf 10268778629)) (lf 15906218125) (lf 62128917192721) (lf 62129856913489)) (node (node (lf 99516339658901) (lf 14227767331) (lf 99516339658901) (lf 99516339658901)) (lf 16510238886) (lf 16846135515) (lf 8389615707)) (node (node (lf 8117288054694580748428) (lf 125359358771296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581121) (lf 123710025162959) (lf 3309861)) (node (lf 11611185285) (lf 14027382981) (lf 7584161893) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (lf 15503515783) (lf 1794255) (lf 2056427)) (node (node (lf 113810124972175) (lf 10201096216) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605713) (lf 6107603027) (lf 1007699)) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (lf 68723570860061) (lf 51132995575837) (lf 9445872513900345000124)) (node (lf 35736342749213) (lf 1153027620231151792) (lf 123709890896033) (lf 3211577))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (lf 876589) (lf 14832738501) (lf 139104396091565)) (node (node (lf 1543675923) (lf 13087506460) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 12544308438262509764628) (lf 2056371)) (node (node (lf 87421711769747) (lf 15033983072) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 121510330736797) (lf 141304157438144)) (node (lf 106113677910173) (lf 55531042021381) (lf 107598678076773038304280644) (lf 3162439))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 14027448519) (lf 7449927727)) (node (node (lf 46731190509573) (lf 117658348077086) (lf 46731190509573) (lf 46731190509573)) (lf 93091568025196665124454420) (lf 1108007568553951430) (lf 16980549861)) (node (node (lf 51129505521685) (lf 126458065109076) (lf 51129505521685) (lf 51129505521685)) (lf 4362592287) (lf 6510338127) (lf 3227925)) (node (lf 7084274890716363292816) (lf 12027664488512300269574) (lf 13208337187768711561254) (lf 3424597))) (node (node (node (lf 1187977) (lf 98965710602256) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 16174948559) (lf 13577312604388730732592)) (node (node (lf 117110136316053) (lf 15435874339) (lf 117110136316053) (lf 117110136316053)) (lf 434201) (lf 14967070875) (lf 16980599003)) (node (node (lf 1302559) (lf 131956428636256) (lf 1302559) (lf 1302559)) (lf 4362592305) (lf 122609976598687) (lf 3309863)) (node (lf 15369281669) (lf 15637995657) (lf 15638257893) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 11879637129) (lf 1053962173398220994) (lf 62129722662957)) (node (node (lf 927837190414786694) (lf 123155503644696) (lf 927837190414786694) (lf 927837190414786694)) (lf 16174686383) (lf 14698586323) (lf 13651140117477859147826)) (node (node (lf 2214797333) (lf 123158187999296) (lf 2214797333) (lf 2214797333)) (lf 68723839311901) (lf 105181121531399715726917660) (lf 8255299647)) (node (lf 53328528793617) (lf 1153027620096835744) (lf 1153045214564941984) (lf 3309885))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 14832738445) (lf 130307497500845)) (node (node (lf 12013707411) (lf 125354795368476) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 990909030104334484) (lf 9224480056518695862450)) (node (node (lf 120407060603027) (lf 15436636262) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 8265136760400524181660) (lf 3195139)) (node (lf 123705863954585) (lf 15369609413) (lf 130307497681061) (lf 3162443))) (node (node (node (lf 9731907719) (lf 3539325) (lf 9731907719) (lf 9731907719)) (lf 12685025453) (lf 14966972615) (lf 132507192058031)) (node (node (lf 83418980840616371454885892) (lf 10604077086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1098981675319574692) (lf 135254830145734) (lf 16443547829)) (node (node (lf 88521223397525) (lf 138552693194836) (lf 88521223397525) (lf 88521223397525)) (lf 12953575611) (lf 52232909938719) (lf 3326231)) (node (lf 319523) (lf 13893165191) (lf 9076870068535266394278) (lf 3359063))) (node (node (node (lf 86321394720901) (lf 117657408552976) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 15101206733) (lf 132507057660081)) (node (node (lf 117110136283269) (lf 105565196386356) (lf 117110136283269) (lf 117110136283269)) (lf 4228358203) (lf 53332555817045) (lf 68727732019293)) (node (node (lf 86441664369572614550798358) (lf 15772450916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806208975238779502624) (lf 1843297) (lf 3244331)) (node (lf 1026919682631049348) (lf 1044949476048404616) (lf 16175145189) (lf 3490145)))) (node (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 15637717129) (lf 7315529805) (lf 68726792429613)) (node (node (lf 97317584773263) (lf 15771828248) (lf 97317584773263) (lf 97317584773263)) (lf 16174686381) (lf 14698569875) (lf 2007251)) (node (node (lf 87971199090824) (lf 15772155968) (lf 87971199090824) (lf 87971199090824)) (lf 95507501207548606221221916) (lf 121510733455517) (lf 210014908956734)) (node (lf 35736342732817) (lf 680003) (lf 1859683) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 5436465223) (lf 9298226494919463764140)) (node (node (lf 46730922074131) (lf 131951865233436) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 1098999269653250196) (lf 958549)) (node (node (lf 120409073901723) (lf 1925315) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971869) (lf 9298167940976408625308) (lf 3326211)) (node (lf 88521223381137) (lf 15369543813) (lf 9003056068993060733092) (lf 3293515))) (node (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 1712209) (lf 1076488969238724782)) (node (node (lf 99516339626131) (lf 12080021539) (lf 99516339626131) (lf 99516339626131)) (lf 1098981675319459988) (lf 6376087635) (lf 2023639)) (node (node (lf 103914654638229) (lf 14362173526) (lf 103914654638229) (lf 103914654638229)) (lf 106115691307167) (lf 6375989279) (lf 3522847)) (node (lf 55528894341157) (lf 127008023109831) (lf 1908841) (lf 3490135))) (node (node (node (lf 112710479093893) (lf 15771762704) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 123709085556881) (lf 9445818464107210014896)) (node (node (lf 7822230218758660702340) (lf 117659824472116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12685107379) (lf 51133398294557) (lf 14020088513050138345532)) (node (node (lf 855771900802187406) (lf 15772467302) (lf 855771900802187406) (lf 855771900802187406)) (lf 106115691323553) (lf 12986944728738600452128) (lf 3195187)) (node (lf 11745419399) (lf 745549) (lf 1925227) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x263e1e585490989 0xb8617086a905d1 0xb5616a86a105bd 0xba607881f10676) (w 0xb524c8c2b505c9 0x1c7a4c9c0f103d6 0x123426349958dca 0x1be434784a4932f)) (q (w 0x266e347871e9333 0x209c4cec84f0ffd 0x1c5434d8710933f 0x1c562a684ca8e23) (w 0x1f5a4d0c33105b1 0x213c42649a390b6 0x1be44d3c7f1134b 0x187428489a98b02))) (q (q (w 0x16f434e85c29357 0x170e10b838c8b7b 0x26b635486b30bad 0x5024d7c6430e39) (w 0x12da4d8c157016a 0x12e225bc4bf0d3e 0x12fe368870b0d5a 0x212c4d9c85b10b1)) (q (w 0x26de37e871f136b 0x135a4dcc6e50aba 0xf4c268c4d10d4e 0x1a6416c44d78ace) (w 0x26f61de84ba9377 0x269441349bf81ee 0x270e33486f91383 0x1db238ac1070e29)))) (q (q (q (w 0x189c481476d903e 0x1c2a4e2c90b121a 0x6f446e49c78d46 0x4924e4c9711246) (w 0xd7c12249cb836e 0x6d4092435f86b2 0x273e2d085ca939b 0x274642c885b1071)) (q (w 0x1f2a4e9c0ef0971 0x275e3eb89d590b6 0x23424ecc8490f71 0x4944edc1cd036a) (w 0x277e42d87ee93bb 0x278e2c289e190b2 0x1afc26289d70955 0x20c434b49e5891a))) (q (q (w 0x179433648318e96 0x27764ee891693cf 0x27740e681b7118d 0x20b43ee49dd824a) (w 0x213c3e647dd901e 0x24624f5c7f113d3 0x17ec2dc49ed8bf6 0x277e4ef87d693df)) (q (w 0x8142ec49f1898a 0x22544f9c3d90db6 0x1fe43fb49f59136 0x27de36f82e48fef) (w 0x27d644d85f513e9 0x1c6a4fcc3d909a9 0x20fc3e749fb8dca 0x27fe347871a93fb))))) (q (q (q (q (w 0x1f343a187f10b0d 0x12bc4f5857e9403 0xed425a457f8d7e 0x274e36c89d29407) (w 0x7940f689770489 0x281e1ed84d0940b 0x259a504c6f1060d 0x6b44554a0b8bc6)) (q (w 0x2292506c125139a 0x28344638a0f8382 0x216c4254a0d824a 0x1d4e3a9810c9423) (w 0x22c2509c1ad02fd 0x91250ac8a901de 0xed425b4a17853a 0x286e15383969433))) (q (q (w 0x1c4a50ec1ad0301 0x120c2ce4a1f8872 0x288e42d88249443 0x48a512c6270e21) (w 0x1b4447e4a2781de 0x267c3374a298da6 0x242c0778954933f 0x1de43f687be9457)) (q (w 0xb9a516c2370806 0xae416c4a2f8406 0xa9c1c74a3181c6 0x28d61ed801a9467) (w 0xb9251bc1e505a9 0xccc3874a398692 0x12ba51ec6d31477 0x1dea253c4a70d16)))) (q (q (q (w 0x1352257c2370e82 0x125425c477b8d3e 0x29060258226947f 0xd74521c20305c1) (w 0x291e06c811c948b 0x132524c2bd05c9 0x1b4c3874a4b8406 0x1bc41224a4d867e)) (q (w 0x29460d6811e949f 0x23f23aac8370ea9 0x285650a80e701d2 0x294e29886d10971) (w 0xfea52ac2b505b1 0x1d5a52bc3f90852 0x95412247578e82 0x1e1e427878694b3))) (q (q (w 0x296e299862d0e21 0x1f46401882d0fa1 0x135252ec5b30956 0x179c44c4a5f87b6) (w 0x13bc2b94a619142 0x299615e801a94c7 0x814533c6dd0bb5 0x29ae19f82d894d3)) (q (w 0x1f4a536c1fd05c1 0x14144514a6f8ff2 0x24040e688f694e3 0x28d61d28a3494e7) (w 0x29d64a581cd1225 0x29de4ac81cd1229 0x135253cc2a70455 0x70448b4a7b8d6a)))))) (q (q (q (q (q (w 0x162c3874a7d8386 0x70c0d688d094ff 0x2a0e30887109503 0x20ea542c83f1079) (w 0x216c4044a8793d2 0x2a2e375871e9513 0x2a3635386b505cd 0x13ca547c6910e3d)) (q (w 0xe0c1724a918dde 0x2a5629485929527 0x16723bcc779046d 0x288c42c4a9789ea) (w 0x8a254cc71d1447 0x293254dc5f5040e 0x116432f4a9d8a56 0x2a86218867c953f))) (q (q (w 0x1b741ee8a6505cd 0x10bc20b4a65840a 0x166c2ce845709c6 0x2a96350870a9547) (w 0x8aa553ca870dc1 0x7941154aa9853e 0xa9c1ca4aab853a 0x18bc14f8686955b)) (q (w 0x232e465801a955f 0x19fa558c6df05cd 0x2ace2fe822b04c2 0x29ae15a86d314d5) (w 0x17f455ac2a70451 0x70419c8396956f 0x2aee41f88509573 0x286255ec50b0df9)))) (q (q (q (w 0x1b408f4abf8a5e 0x1b9442886fc9583 0x1b9437e4ac38e8a 0x2b1e0d08582958b) (w 0x1bea564c06d0249 0x3940934acb8dca 0x2b3e1dd85be959b 0x206a568c54b0989)) (q (w 0x206e329840313b2 0x217c569c83f0fb5 0x1ce256bc4c515ab 0x343bb8ad9906e) (w 0x16fc130863c95b7 0x9841154add8b72 0x18f631e8adf84b6 0x2b86195833d0489))) (q (q (w 0x100c0068ad90f75 0x1d0c42686fc95b3 0x2b964d386fc95c7 0x20dc3dd4ae78b0e) (w 0x2bae34685b095d3 0x2bb63a587d715a1 0x13ca577c0610455 0x16e2578c1330a42)) (q (w 0x1bc435b4af38c66 0xd041224af5857e 0x278438f4af7865a 0x1cfe3a0873e95f3) (w 0x16ba3a0c2b90175 0x1f343ff84a50d26 0x97412247ff8e86 0x264416d82d906c2))))) (q (q (q (q (w 0x37c5354afb856a 0x2bfe15d824495fb 0x2652580c0f114d5 0x217c2c086fd06da) (w 0x1d2c3a287ef1096 0x123426287d70fb6 0xdb628286c50dca 0x12a23a5c6e50df1)) (q (w 0x2c0e366850701a2 0xe42582c9a70b0d 0x27c42c04b0786ae 0x2c264f5858093e3) (w 0x1602585c48d0951 0x96c33e4ae595ca 0x2c3633e863f0d0a 0xd7a3acc7490eb1))) (q (q (w 0x6bc1cb8395066a 0x2c462338584961f 0x2142589c0c91151 0x1a3c25449fd93fa) (w 0x1d1c42887d30dfa 0x1d163c4878b0e8a 0x1ce639d87390019 0x2b4239dc6c50e89)) (q (w 0x1d1624684a913ae 0x1d1e13f8279071d 0x19fc342842d0c7d 0x152c2a988ce8f13) (w 0x1f4e25788228f17 0xb9258ac4250df1 0xb5a57fc20b15fe 0xc1435b4b17856a)))) (q (q (q (w 0x2c6e15a89089633 0x1c7258ec2010489 0x1d243c64b1f8692 0x1e3656d82368e93) (w 0x8da56dc1f3162d 0x27f425447778eee 0xd744c84b218df2 0x1eee3dd84029647)) (q (w 0x2952592c3230489 0x77416a4b278662 0xcec19482449653 0x2cae48f88ab0677) (w 0x1fd4415c82d1055 0x2cb609984f28feb 0xb6257ac49d15e9 0x97416c4b2f8066))) (q (q (w 0x2cce013822a9663 0x16ea589c0cd1625 0x6744554b358c6a 0x1ccc0064b378352) (w 0xd7446e47338e6a 0x2ce61ae838c8e6b 0x2b4259dc5070951 0x141c2c04b3d891a)) (q (w 0x2d060ce8580967f 0x26421b6c54b06d9 0x8441c64b438692 0x1d0c4268ac4968b) (w 0x21362a589f08e87 0x16fa5a3c45f07f9 0xf1425b4b49878a 0x126415e86b69697))))))) (q (q (q (q (q (q (w 0x2d3e09780ba969b 0x1b9437f4b5181c2 0x1b3428387448dff 0x14c425c4b5381a2) (w 0x141c5008b0296ab 0x1f442544a01891a 0x1cec16747d18b62 0xc6c0c88ae496af)) (q (w 0x184c37c4b598d8e 0x194c0ed87d296b7 0xb1c22182770d2e 0x18041298665061a) (w 0x1bf42be871b132a 0x1fbc42f88350df2 0x216c41f87f91096 0x1d143eb87db0fbe))) (q (q (w 0x1b94363848d167a 0x125426942c78a0a 0xb1e2a582c68fa7 0x1f5e30d83190df5) (w 0x1faa3edcad30989 0x25a3efc40313b2 0x1c409347eb8502 0x20d618d88aa8ff3)) (q (w 0xd1242dc32f1649 0x15a42ca49d984ba 0x2d7624e86b6964b 0x2d7e2ae834f0e3d) (w 0x26a5b0c9fd0df9 0x2a643354b638502 0x132434985ca9533 0xe4414c885a96cb)))) (q (q (q (w 0x95416b4b67872a 0x2da612d870d0d5e 0x14445b5cb610951 0x2dbe3628b6d8dca) (w 0xad458b80331375 0xd741704b718d32 0x2dd6321871a96e7 0x28b25bbc5110951)) (q (w 0x19b25bcc1290256 0x217a511c71b1446 0x8ec1b24b7b907e 0x2aec400423b8472) (w 0x133a5bfc6fb16fb 0x2cbc58b4b818ace 0x126c2b184ce965f 0x1b7c24e84d49707))) (q (q (w 0x2e1e36f84d4970b 0x1f3a5c4c68d0df1 0x275c25447cf9586 0x262c42d49d7932e) (w 0x41c4664ac38666 0xc9419a82449717 0x2e363ac8118866b 0x1bec404ca111011)) (q (w 0x1b0c2d086130b9a 0x2e3e02582e69423 0x5b25c8c4590cb9 0x193c5164b9384be) (w 0xad41734b958c9a 0x2b162888ac4972f 0x175a5ccc4f50b25 0x20fc4144b9b8b4a))))) (q (q (q (q (w 0x2e762e6880d0cd6 0x1140924b9f8c26 0x16843218b9e9743 0x2e8e32185ca973f) (w 0xe541cb835b0669 0x91419a8b06974b 0x2e9e5d282a30536 0x172a5d4c6430cd5)) (q (w 0x190c4504bab8d1a 0x14a423b859c975b 0x1c064fe8700975f 0x2032400c83f1001) (w 0x275442c4b7b96f6 0x27563728a2290b3 0x2b32407c82d101d 0x184c37d4a2380ce))) (q (q (w 0x19041e485dc959b 0x25942ae88dc9763 0x200e41688029767 0x20b609280270241) (w 0xb6c16c82fd13b1 0x2ed613c839493b3 0x2ede197885b06be 0xe441cb82a106bd)) (q (w 0x2eee04682889773 0x216c5db835f0532 0xb625dbcbb9065e 0x13d405e870f0d5e) (w 0x9125dec4a50956 0xe5c1ab835b0546 0x82c1714bbf8722 0x20f655d883c9783)))) (q (q (q (w 0x1b9455dc6e10dfa 0x268c41c4bc38d76 0x2f1e2888bc2978b 0x2f262d083c90b9d) (w 0x131a5e5c9d10dc1 0x12345e2c6e1178a 0x2f3e1ab8244979b 0x26525e8c3ab07e9)) (q (w 0xeac2d94bd39796 0x9c01482d497ab 0x2f6634c899097af 0x12a25edc6dd1321) (w 0x482543c6e1150e 0x20ec3704bdd839a 0x2f86313870c97bf 0x253a5f1c70d1315))) (q (q (w 0x25725f2c9550c86 0x17325f3c94f091a 0x9ec52c4be98c86 0xb6416f82b714b3) (w 0x1f345bb42df872e 0x157441d88a5109e 0x1afc2468bd30dc2 0x2fae07784ba8f9b)) (q (w 0x16d25f6c6bf1799 0x15745e64bef9652 0x1a7435982d6979b 0xb6a5f9c5bb17e3) (w 0x1a125fac69d0d66 0x21a5fbc5f70906 0x1cfc0064bf98872 0x5540398b788e7f)))))) (q (q (q (q (q (w 0x1b825bcc18d02a6 0xa6c42d483d907a 0x2ff602282e697f7 0x216a5ffc20f05cd) (w 0x30061cb839506b6 0x61a601c55d1199 0x22c0544c05811a 0x302617e8364980f)) (q (w 0x1bf2605c34f1371 0x7d416d4c0d8a22 0xa0c1714c0f8dae 0x264413f82e69823) (w 0x1bc41228c13856a 0x16842e64c158d46 0x306636e8bc0982f 0x302260dc8390dc1))) (q (q (w 0x2dda60ec9911826 0x307e35f848d154e 0xb6a610c6a70175 0xd241704b319662) (w 0x1c84612c1f91847 0x2ca61848b28984f 0xc5c28886c51815 0x16462c881269853)) (q (w 0xddc3d0c7a30f41 0xa040c34c2b90ca 0xb82140c36305c2 0x16842e74c2d84f2) (w 0x18443718712985f 0x304c57d8c1c9863 0x1c4257dc2b505b2 0x17c41fd4c3384c2)))) (q (q (q (w 0x12345b74c358906 0xd7c1ca4c378192 0x20fc4064c39837a 0x1aec2468b76901b) (w 0x30ee29284b8907f 0x30b61ad8c2d0729 0x30f619b8327048a 0x30fe19b83270489)) (q (w 0x2dda5e9c6bb17a5 0xd1a620c6cd01a2 0x275a621c239047e 0x15743ed49d7891a) (w 0x30ac5af47db90be 0x1d7a615c34f0dca 0xf2426a475f8f46 0x30d61ee8c34988b))) (q (q (w 0x1e9a623c6e516bd 0x1e9e1d9840315d2 0x2ba66008bfb177d 0x2fee19782a3072d) (w 0xb7c35786090e19 0xb7e199839105b2 0x300645f8b771319 0x2d8a624c55d1329)) (q (w 0x1243f54b638092 0x1bce30786f28fd7 0xf9232fc60b0cbd 0xea42d343e5874a) (w 0xf1e1d183c68b4f 0x18ea32ec60b0cb9 0x182431f463b8c12 0x2a7e3058a9e8c7f))))) (q (q (q (q (w 0x26825c8c60b1721 0x180431249a181ce 0x188e30086228c4b 0x26ea310c6010c41) (w 0x75c0fd49bb8d52 0xace0ec82b283f7 0xf3a1d9c39b0765 0xe741e843cf873a)) (q (w 0x78e0ea81e287a3 0x194a1d8c39b0761 0x18142d146538c06 0x2a6e02e8a9a8b47) (w 0x2cd2567c6d5159d 0x1b545a44b358d9e 0x2fae36c8bea9693 0x2da25bbc6c516ed))) (q (q (w 0xa7c5594b69867a 0x2a8e1d18aa29567 0x18f257fc6dd15fd 0x6e45dc463d8c12) (w 0x2e7e2f08b9e9773 0x26aa5e6c6bf1799 0xe9453249ab8d86 0x2d662858b5894cb)) (q (w 0x2e52590c6c51641 0x6e45db4b958c06 0x28462f08a10976f 0x325dec6d31779) (w 0x1cdc006473d8e7a 0x1cde3b98236801b 0xaca11bc775046d 0x1dfc15947738f02)))) (q (q (q (w 0xace3c182b28eeb 0x100a3bfc7b70805 0x1ef420147818f72 0x1ede3df84028f07) (w 0x1382201c7c10805 0x1f9427047b98fc6 0x168e3fd85a289c3 0x1ee234bc8330d2d)) (q (w 0x213c34b47b9909e 0x1d763d1875c8d2f 0x1cda3d1c8470f5d 0x211c3bf4737908e) (w 0x36424800c8eff 0x1dd211bc849046d 0x21243c047759092 0x1d3e41b874e8f03))) (q (q (w 0x1daa3b1c8370ec5 0x20dc3d9476b906e 0x1d9640f87648f5f 0x1e0a3d4c81f0f51) (w 0x1fb43a84783903e 0x1eae3f687aa8ea3 0x1cf23d9c7ed0f8d 0x1fb43db473d8fda)) (q (w 0x1da63cf87688f6f 0x1e423b8c79f0ee1 0x24fc00d47918f3e 0x1036206801a8f3f) (w 0x6a1d3c3a70035 0x239400d43a38746 0x1efe49e801a8f7b 0x6a1ccc3990035)))))))) (q (q (q (q (q (q (q (w 0xea400d43a5874a 0x101e203801a8753 0x6a209c4130035 0x249c00d47c19266) (w 0x1f8e488801a8f8f 0x6a3f2c9470035 0x24ac00d47ed9286 0x207e49b801a8ff7)) (q (w 0x6a419c8910035 0x23ec00d4837925e 0x2126439801a908f 0x105a00dc8af0035) (w 0x4c20b40198032 0x5e00b84168027 0x2da220bc1db0b45 0x2bfc17045a38da6))) (q (q (w 0x12641de83a6909f 0x1b4429284b9096e 0x17dc1dd83fc90e7 0x26742d848918906) (w 0x120c1df83fc915f 0x1b0c56648e58bee 0x244636e85d891f7 0xa7c1a14927840a)) (q (w 0x1c4438586870de2 0x24ae2fc86cf0c4e 0x24be3218c27182d 0x24ce31d82650e1d) (w 0x12e425b84310d5a 0x12fe29284bf0da2 0x7da156c27b0559 0x17d454d822704aa)))) (q (q (q (w 0xae416d4937840e 0x17f41fd493d83da 0x25324a1c483127f 0x24124a3c6bf0d7a) (w 0xb6a566c90b0c86 0x1b4c15a8aff83d6 0x242c2f3890296d3 0x25ec2f3898c984f)) (q (w 0x25342f389549897 0x178c2f38980989b 0xc4418b88a8989f 0x2a3410183a698a3) (w 0x24ce499870a98a7 0x315635d86bd12f5 0x240a62bc4730b25 0x24ca62cc6bd0d82))) (q (q (w 0x175a62dc4b50862 0xa845e74c5d840a 0x317e1cb83910532 0xec2630c35b0729) (w 0x2e242d84c638f4a 0x2e26361899d134a 0x18ea632c1dd0b65 0xb5c21a8c6784c2)) (q (w 0x1a8c354870d0e1e 0x1c3c12d8a4e98d3 0xa64122425b8e22 0xd241c642a18542) (w 0x31ae2a28a8a949f 0x31b623084650805 0x1352637c0df0f8d 0x180c3354c718d5a))))) (q (q (q (q (w 0x126c5784c738c02 0x2ea578c6ef0ada 0x4bc63ac2b9093a 0x20643124c7781be) (w 0x27842c04c798f6e 0x31f636f8b2298f7 0x160263fc4f70949 0x320e27b8c818a8a)) (q (w 0x12a2642c4f51505 0x1fbc4f489b31336 0x20c2643c5810fe2 0x1bc43874c898b56) (w 0x320627d8c809917 0xfd2646c433010d 0x3d425c4c8f87ae 0x324e2968a029923))) (q (q (w 0x4c00b80190fc5 0x19a4618871a992b 0x1de03b80aa9863 0x12a2603c057180d) (w 0x19a264bc71309ea 0x16845d14c998c22 0x326e23285869747 0x23b264ec3510e3d)) (q (w 0x327e0ea81db0b62 0x19a2650c1dd162d 0x184c2d74ca38c86 0xe844988945194b) (w 0x1bec4c44ca78736 0x23ea654c6010c0e 0x1e4c18f4cab8dca 0x32b639583968f27)))) (q (q (q (w 0x1bf2657c56f09a1 0x32ce1878cb18dd2 0x1d2a4dfc6d9137d 0x1c7265ac6c30c26) (w 0x129265bc26f04e2 0x1c8265cc39f0736 0x188a138c26f04e2 0x32ee300877f102e)) (q (w 0x11ac3e1c77f0f85 0x32fe4c28941197b 0x330636d83d9099d 0x841d8873f0f59) (w 0xd8c5dd47ad8736 0x330e30285b09777 0x3316305828315c1 0x331e30e83ad0ffd))) (q (q (w 0x173a658c30b1961 0x200c4204cc98082 0x111c22685ca9997 0xccc19888c0999b) (w 0x1b4c1998a54999f 0xfe01f8cc899a3 0x16ba1d8c41b0761 0xccc58b4cc98b42)) (q (w 0xffc2354cd38da6 0x180c38d43ff8802 0x1bb438f44018c0e 0x128c3d64cd58696) (w 0x335e66782d48f5b 0x255a66cc4270b5d 0x121c3404cdb8db2 0x337e1ec85d499bb)))))) (q (q (q (q (q (w 0x1c6a670c5a1007d 0x338e2a785850886 0x3242661c6011985 0xe8a672c6d9092a) (w 0x154c2c04ce7806e 0x6400b87c099d3 0x12544fc4ceb8026 0x33be2a98bd299db)) (q (w 0x264266dc6d319b5 0x3dc3f24cf18dbe 0x33d62a08bd299e7 0x134267bc3490e3d) (w 0x247c64a4cf98a82 0x33ee35a84d2992b 0x1ffa67ec3091785 0x33e23ffc41b083e))) (q (q (w 0x1bb438e4cff8792 0x12ec217853a9a03 0x341640788409a07 0xe9258fc641163d) (w 0x107c4cc4d078032 0x20643104d098836 0x208c32946218f6e 0x1e3618a878c9047)) (q (w 0x342e32b820b0bad 0x6400980170ff5 0xd6c1c74d0d92c2 0x34461ae838e9a1f) (w 0x297a689c6df09a5 0x33545164a5f8dbe 0x345e4d987209a2b 0x1c8268cc6f10e25)))) (q (q (q (w 0x3d452a4d1b96f6 0x16ba68ec6d90662 0x187420d86f916fa 0x12546604b7d8d86) (w 0x347e1a4838e9983 0xf641fd4d218612 0x1bc43864d238be2 0x31ee63d89949a4b)) (q (w 0x176a693c55311b9 0x1b945724d298cae 0x339a696c5531a57 0x15143dd4d2f802e) (w 0x3246434d318a9e 0x123c63f4d338a0e 0x345e68b87ee98ff 0x2edc5b3828710b5))) (q (q (w 0x16025b3c1b91772 0xa6c1224bb78a0a 0x7141cb4bb98546 0x3d407b801a9a6b) (w 0xf4c1ed8d069a6f 0x6400b87ec9a0f 0x12544df4d39930e 0x34f61dc83fc9a77)) (q (w 0x134269fc6e70df1 0xf1c1fc4d4187b2 0x38c69b4d4394ae 0x169e30685a69a6f) (w 0x35161fd802b07e5 0x12ea6a3c3c707e5 0x27ac2544d4981c6 0x1c726a5c58113d7))))) (q (q (q (q (w 0x11ec1fa4d4d9366 0xe9a6a7c0630772 0x278438d4d51893a 0x117c2c14d538b02) (w 0x2f061b18bc09aab 0x355e07a833b05b1 0x24926acc0c916ed 0x33342c24d5b9972)) (q (w 0xf3e02183ce999b 0x1a3c4028a6f0949 0x106c30e8b7d0b5e 0x35761ed83a6900b) (w 0x1b0c30e83ad1331 0x172a4ccc9a513d2 0x33346afc443087e 0x20163618804999b))) (q (q (w 0x78a6b0c1fd05c5 0x32c2534d6384a2 0x1a3c55d4d65875e 0x359e54286e09577) (w 0x35ae2c08d698fe6 0x14e26b6c3110df5 0x210a29cc53f0812 0x39c535453f8fee)) (q (w 0x35c61dd84ba9adf 0x29c0548025010d 0x35ce0d18b3e804b 0xb626bac1f905c1) (w 0x11b42cd4d7781ce 0x270a6bdc56b1af3 0x35f630986430dca 0x60c0c08285012d)))) (q (q (q (w 0x23ec1ba866a812f 0x58c04341818c26 0x2a412c802d086e 0x115c1f242598146) (w 0x184c3728a989aff 0x2a1e2468a869533 0x360603380eb024d 0x1c9c16fc6d305bd)) (q (w 0x361661e83909b07 0x1c2a53fc58914fd 0x149425b4d878e46 0x362e313870a9b13) (w 0x31826c2c35d1b09 0x2efc1938c3f1772 0x2ffe36e8bfe977f 0x1a1a6c6c35d0721))) (q (q (w 0x16c0924d8f8c52 0x269e4d385829b23 0x364e17380450245 0x277e2c089df098d) (w 0x16126cac49514bd 0x142c6b54d979ad2 0xef425b4d998d82 0x154c3728b589b37)) (q (w 0x367610482e096b3 0x26543728ae310b9 0x2b92571c50b0636 0x1b34620831b0d1e) (w 0x14142c087f113d2 0x368605e81209b3f 0x2b226d1c725177d 0x17c0934da58392))))))) (q (q (q (q (q (q (w 0x36a62838c869b4f 0xe9a6d5ca8d09a9 0x7040904dad80b6 0x36c60df81209b5f) (w 0x36ce02a81b30249 0x2cfa6dac6430e41 0x3bc52a4db79ad2 0x117c1fb4db98db2)) (q (w 0x2c1658287029b77 0x16126dec6d905b1 0x16ea6dfc1990a9a 0xa1c6084dc18b4a) (w 0x370e24a84d49823 0x35a26e2c3491891 0x16026e3c6c30bce 0x121c0e84af995f2))) (q (q (w 0x1c6a6e4c38d0d02 0x94465d4dcb8c92 0x172a6e7c5b31b9b 0x32923eec4cb0fba) (w 0x12d2652c5a10d86 0xa841c64dd1892a 0x33ec1724dd38372 0x375e2f18bc29bab)) (q (w 0x2d926ecc3bb0969 0x2f325b2c9a31512 0x14943884bcd820e 0x377624186869bb7) (w 0x26da0a6c14d02ed 0x1b3437285110636 0x26de1848ca082ef 0x16c2650c0f1181d)))) (q (q (q (w 0x277a6efc5a10bc2 0x378627c85430922 0x137e26e84df0951 0x329c665cccb0dc1) (w 0x2ba2653c9310bce 0x24b44568729038e 0x378e49d85050a22 0x379636e820505cd)) (q (w 0x20ec37085e3126a 0xad46f184a513d2 0x25141cd839f0d7e 0x7f442d4de79262) (w 0xa9c0f68b170446 0x27a441d86e10bbe 0x378c6f384a50dae 0xe7c49d86bf128a))) (q (q (w 0x378e17788f90736 0x2f3e1c78d0f179d 0xccc66982a703ca 0x23e449d8de30e4a) (w 0xc0c52c4de385de 0x25026f3c3970722 0x169435b4de39bc6 0x12d401a84b89bd3)) (q (w 0x14143628cb89bd7 0x32428384a69bdb 0x37c61ce8b529bdf 0x20e26f9c54b1ae5) (w 0x65c5884aed95da 0x37de24185929beb 0x24c26cdc0f31b35 0xf542ea4df98776))))) (q (q (q (q (w 0x37f60f682d49bf7 0xe626ffc6db19bd 0x2492700c0190026 0x1aec35f89450a4a) (w 0x381636d84d49c07 0x356a703c0710245 0x24b44568e098a0e 0x382e49281cd0382)) (q (w 0x1c3a4fcc6db13f1 0x379c16a4e0d8672 0x383e4fc89349bcf 0x384636885310e25) (w 0x18b46a3cd451a8d 0x30ea709cddd0906 0x115c26a4e158da2 0x6cc5604e1789a6))) (q (q (w 0x12e421784ba9c33 0x340e68184b89c37 0x16e270ec1990b01 0x3bc47c4e1f8776) (w 0x388e02c82289c43 0x35c2712c9e51249 0x1b446494d718daa 0x2c42714c4951c4f)) (q (w 0x3a45aa4e2b834e 0x38b624a8b558da2 0xff2717c35f0719 0x64c2c04e3188de) (w 0x38d62a589289c67 0x165a6c5c6cf1b15 0x281a71bc727039a 0x3bc7124e398ad2)))) (q (q (q (w 0x11dc2ca4e25817a 0x13d42938d5a9c77 0x38fe25589249c7b 0x12da720c2a70d0d) (w 0x36c63a4e438776 0x39162f186e098eb 0x2f0a723c4990971 0x5c7004e49862e)) (q (w 0x34963138d249c03 0x35c2700c93b1c01 0x16942df4e4b8932 0x393e2b18a909c9b) (w 0x28ea728c33f02d1 0x1b3c5f04a3b8e4e 0x158c2b38e0097c3 0x395603883fa9ca7))) (q (q (w 0x12d472bc6ad0e15 0x10a63688429085a 0x17d436d83d90bb5 0x39660db85748bb7) (w 0xe625d1c5e11745 0x39c0904e5b81ba 0x397e4f187209cbb 0x19fa72dc0ed1cb5)) (q (w 0xfca730c68708a6 0xf4c23785f70776 0x399622883f49cc7 0x1032733c4d100b6) (w 0x1941cc4e6980b6 0x15342c04e6b80b2 0x70407381689cdb 0x39c655384a49cdf)))))) (q (q (q (q (q (w 0x28fa704ce091249 0xeec6e84e7381de 0x2e1473483f89ba3 0x39a649d8d071c02) (w 0x1fc40388d5507f9 0x64436684ad13d2 0x37445689250a0e 0x2ec47c80bd01b2)) (q (w 0x24b446482bd18ea 0x13bc729856d0732 0x126c2698a5f0a82 0x1b7c1cd839f1cd2) (w 0x4940be8572895b 0x134c204840505ca 0xe6415e849d0dbe 0xff41fc847707b6))) (q (q (w 0x134a256c071095a 0x380472984ef8936 0x13ba6aac6df08ee 0x10b42bf8e010a82) (w 0x22b449285bd0a0e 0x2f407280ed0066 0x24b409281230316 0xfe422f844f1aaa)) (q (w 0xe6c256806707fa 0x3bc71f44ad8dbe 0x355635885b88aff 0x24f636b80db1279) (w 0x38fe17688f91cd6 0xff2729c2bd05cd 0x389416d4e698906 0xad436b854b03da)))) (q (q (q (w 0xe6c1ce82ed11f2 0x14ea712c4ad1252 0x334425b85b9086a 0x2fac07786b1092e) (w 0x382436b82b51342 0x22b426287d913d2 0xad436b89a10a96 0x12b4494839f073a)) (q (w 0x37c44944e09925a 0x12b471a4df1895a 0x7046d089e49c6b 0xe6c6f88da1915a) (w 0x243c71a8e0911f2 0x24a4496839d1c4a 0x62c4f84df1895a 0xe7425b812109ea))) (q (q (w 0x38262568929073e 0x3824712c0dd1cd5 0x37c4492892d1c6a 0x62c5a385849be3) (w 0x268c3f78df1024a 0xe744968e35098a 0x2d1e2568929073e 0x12ac1768e211249)) (q (w 0x2f41cd839f0f96 0x268c2ae84c49be3 0x734464890f1be2 0xe7409281231396) (w 0x2d1c2568929073e 0xe7c05e857e895b 0x1c4256457f8736 0x2d1e1028226895b))))) (q (q (q (q (w 0x35526f8c0dd1c95 0xb645f584b70e12 0x249447c82b501de 0x1aec35f86c1128a) (w 0x12b62fd84ad0d72 0x243c0f682ed11f1 0x2bb657686e097d7 0x1afc704c39f073a)) (q (w 0x38d6176890e9c43 0x2e42705ce0b11f2 0x2bb2608c9271822 0xe7435e8aed8bce) (w 0x392e2568931073e 0xa5c12282bb05cd 0x8140388229053e 0x268c41c86e10bbe))) (q (q (w 0x24d436e854b098a 0x25041cf893b073a 0x178c7044e758d7a 0x392c704c6bd1cea) (w 0x381a725c4ad1262 0x24a424a8a5f1cb6 0x15ca73bce4b1ceb 0x178c7074e7989c6)) (q (w 0x29ac70581209c1f 0x141c05e8945115a 0x2a9c6ad84ab1bda 0x1af41cd839f1c1e) (w 0x2bdc4564e0b924a 0x141c4a286110e26 0x356c6f685af09ea 0xe6c49d89e9133a)))) (q (q (q (w 0x1af45ef89250742 0x178c10289349bdb 0xb9413f8ded1cf7 0x1ab434f86b5151a) (w 0x1b826f6c6df1c16 0x39f66178e0b9a0a 0x392c4948e771bd9 0x272a725c4ad1262)) (q (w 0x1c41fe4e7780e2 0x179c4a084831cff 0x392c49684ad1262 0x3a0e03881249d03) (w 0xbb44878e85839a 0x392c744c92d1d0f 0x3a062ef8e809c97 0x3a2e29286d10969))) (q (q (w 0x2514255851101a9 0x1b4c3a889251ab6 0x78c16d87670db2 0x16bc2d981dd04a2) (w 0xe7c4f4899d0afe 0xe841cd800b000e 0x12b449886bd021e 0x2f7c72588f9056a)) (q (w 0x1e25689310d7a 0x2e07786d905b5 0x2512003ce81000d 0x24a427a8e031372) (w 0x1b7c1a789d31876 0x243c57d88c90d4e 0xc2409081cd036e 0x24ec07786d905b2))))))))) (q (q (q (q (q (q (q (q (w 0xfa45c244ad856a 0x1b7c6c9812319ce 0x36c1018ce68aff 0x1b7c17380070afe) (w 0x307416b457f856a 0x38e46c8869f039a 0x1d4636f82b514be 0xae01580350245)) (q (w 0x1b7c02280471b55 0x26e620485728ecf 0xbb471f8a2711f1 0x30ee1dd8006983b) (w 0x24c436186f5194d 0x12b44964c3b9876 0x2bec36f89291c12 0xbb447c80ef0db2))) (q (q (w 0x12b661d893b121e 0x7340908e250249 0x23240c88d989ab7 0x3a447c8a45115a) (w 0x150470380ef1cb6 0x1b7c24a84d31c1e 0x356c4968e091252 0x1b7c3e94c3b9876)) (q (w 0x37e461d84ac9ab7 0x1af463244ad800e 0x23e449882b50016 0xe841cd82ed183a) (w 0x267435e8bde9877 0x307660e8c3b1262 0x361261dc0ef19a1 0x24b446481cd0e4e)))) (q (q (q (w 0xe742628ad10aba 0x268c73a839f1276 0x23e436086e11072 0x251460e890f1876) (w 0x29942ec44ad895a 0x178c17389350d66 0xeec1de89311cf6 0x307625685df000e)) (q (w 0x1b7449a85e31bf1 0x12b62568007183a 0xb8415d82870489 0x24ec10281e905ce) (w 0x319627a8712983b 0x307415e8e6b044d 0x1b7410285d705ce 0x1b5c16d4c1d8b4a))) (q (q (w 0x2adc5f54d93856a 0x36c16d4beb844e 0x36826fcc6d703da 0xbb4487854b16a6) (w 0xe6415e8df911f2 0x17944a08beb0406 0x24941cd839d1c42 0x1c400383bf095a)) (q (w 0x2cfa6d0cc1d126a 0x36426988ad0a82 0x2fac1018399093a 0x20ec37085e51282) (w 0x62c25589e90fe2 0x1b7c0918125017a 0xefc0388da11252 0x1afc003839b073e))))) (q (q (q (q (w 0x307449a84ad124a 0xaf46fc88f91d12 0xefc0034beb8732 0x23e41ab8e34983b) (w 0x89c11481ed14b2 0x2fac101805905c2 0x2fae2fd893b183a 0x2fac49884ad1bd9)) (q (w 0x24a45768e08983b 0x1afc1cf839d183a 0x2fac49884ad124a 0x27962ae89e4873f) (w 0x1d42576c39b073a 0x232457689290afe 0x36c1cc805b1396 0xac4928e07017a))) (q (q (w 0x1c256839f125a 0x1c74388f8800f 0x2ea003c39f125a 0xc1a09bc49f026e) (w 0x7b46c9439f8276 0x12b602e8226893f 0xf1a031c06307e9 0x15fe1f98d450862)) (q (w 0x1d4606d80eb0f8d 0x134426983e31aa1 0x9f432e4aed8db6 0x7b415b82d697d7) (w 0x285e14a8a16983b 0x354610082970451 0xf926c9c6dd05c5 0xfcc1fe8459008e)))) (q (q (q (w 0xd425883c69b43 0x2c0c0c88b089bdb 0x1b6c6764b098a0e 0x141437289a899db) (w 0xcfc4554df98d8a 0x173c13a81fa9c07 0x16944934e098b96 0x184c66585ae9c1f)) (q (w 0x1b946a94ccb8d7a 0x6644354e218a0a 0x1c943884e258356 0x2bdc68c4e358672) (w 0x34c39f4d19848a 0x644194e3f8186 0x392e44f8013002e 0x396e24c80e30e81))) (q (q (w 0x393e28d849b1c9d 0x39ae2368477002d 0x99473ac2fd0489 0x34e273dc70f0e16) (w 0xb8269cc9870026 0x1b546e84e818fd6 0x1b9418d8abc9ba3 0x3a1e18c86fc957b)) (q (w 0x1c32707c5ef1c1d 0x3a2634e86ab0672 0x1a74501c5231405 0x10fc1e84e8d8d62) (w 0x20b406c87bc9d1f 0xc5c5724e918242 0x3ac6074e938a16 0x3a5e32188ee9d2b)))))) (q (q (q (q (q (w 0x358274cc2570441 0x17f44794e9b86b6 0x3a7e0778e069d3b 0x23ba750c05b0f79) (w 0x17b44798ea397d2 0x177c0ed81d70bee 0x327c3098e9c9d4b 0x2a244ce8ea511da)) (q (w 0x177c370883b1072 0x3dc57f4e9d8d76 0x17d47514aff8db2 0x1b8441c8a891d47) (w 0x177c0ed81d71d4b 0x7b44768ea78d7a 0x3aa674e88f519a6 0x3aa44798725179d))) (q (q (w 0xccc66981e5043a 0x2f3e74e88f511e2 0x177c0ed81d71d45 0x1b84420880f11e6) (w 0x222274ec5fd0bbe 0x7b40058ea385e2 0xad474e86bd11da 0x3a925e7cbcf11c2)) (q (w 0x23cc5e788e70d7e 0x177c0ed81d70bfa 0x341668285cc979f 0x48a5b4c0eb16d1) (w 0x184464f4e9d843e 0x13d441d8713133a 0x1f3454388f50dc2 0x296447683610bc6)))) (q (q (q (w 0x89c1a482d103da 0x80c02c82e10452 0x3ac47387bd0d7e 0x2f407780db01ce) (w 0x1a8c34c8bcf11e2 0x1b7447786df11d2 0x95c73a4ea59c0e 0x7ac03282d50456)) (q (w 0x1c41154ea991e2 0xbf41a282571d57 0xb54369885b0676 0x304c5e788f105b6) (w 0x3ab675282b51322 0xc0c57d869f0175 0x3ab40f2824506ae 0x2f3c4788ea90f7a))) (q (q (w 0xb9c10189911826 0x1ef2754cea5056a 0x80c75480db01d6 0x3a9615a8ea505ce) (w 0x7b412285a71631 0xb4e47882d303ca 0xd5c58cc2f111c1 0x23a2754cea51112)) (q (w 0x2f4c3e6854109a6 0x178c17888e106ba 0x1b5c36988ed11ea 0x216c58c47cd8692) (w 0x239c16987cd05ae 0x23c407180b901be 0x304c05e8ea51112 0xb9c10288ef1322))))) (q (q (q (q (w 0x1a7c3e642d3856a 0x3aa41228257165e 0x3c401388e70456 0xb4c3de8aff03d6) (w 0x2644101820511de 0xad447882e71826 0x2f47528889179e 0x7ac013822685a7)) (q (w 0x190c68286e08f9b 0x152c0d385849a0b 0x120c43688eb1d53 0xa9c340845f090e) (w 0x1844320864311e6 0x2a243fb8c9f0b9a 0x20ec41c8843133a 0x1af40ed81d70dc2))) (q (q (w 0x7b4756c8ed0bc6 0x23a47528889179e 0xb4c36e88ef0dbe 0x3ac61ad8a6c9d5f) (w 0x23c475782d710b6 0xb4e1698699056a 0x2c62757c27b0445 0xb4e752888905a6)) (q (w 0x304a58ccea51d45 0xd5c4c84ea38dbe 0xb5434c81e5048a 0xad4478885b05b2) (w 0x3ace58c88e105a6 0x364c4748ead11dd 0x3acc1ad81fd1d46 0xb4c24f8b1911c2)))) (q (q (q (w 0x2f3c15a8ea51112 0x2c66241868085a7 0x20725cdc20b1735 0x1afc543481d8f5e) (w 0x27fe4ff84c6950f 0xf241ec8c2f11dd 0x1d9c0924bcf83ae 0x14a431d870c9d47)) (q (w 0x3ab60da83909d4b 0x1c4a759c4951ae1 0x2fca75ac6110612 0x337a5f9c1ed0bf6) (w 0x34144794cdf8b4a 0x34160ed81d70e4a 0x3ade38984f50af9 0x21b275cc1a11621))) (q (q (w 0xa2c152866d08ce 0x3af60f282229d77 0x173275fc0eb05a9 0x15045ba4d1b9a36) (w 0x1b942a58b749d83 0x76c0eb8be89d87 0x1b942a5871a83af 0x2c2e2828b0a97d3)) (q (w 0x34a2750c0651d41 0x3bc3fc4d298402 0x6d47174ec5839a 0x1b5c1918c1c9c5f) (w 0xb3c18d88a69d8f 0x7540ec80bd01d2 0x3b2616988df0d8e 0x1e1e47387871c0e))))))) (q (q (q (q (q (q (w 0x1ef2765c0590239 0x3b361738065057a 0x1b741028ecb023a 0x1b541dd84bc9d97) (w 0xb4c17788de9d9f 0x1e1e3c388891da3 0x237a736c1931cd9 0x1762769c2d305da)) (q (w 0x8aa76ac20707ba 0x31244614ed783ce 0x229a76cc34906ba 0x70447588c316b2) (w 0xb4c46f81cd036a 0x3b7607481209db7 0xb4c46f82ef1112 0x3b2470c886c9dbf))) (q (q (w 0x2b9446187490342 0x2af42858b5910ae 0x23ac2a58edf114e 0xe541c687290612) (w 0x222436386e51db6 0xbb447082a705de 0x238476c82d311be 0x239c16988df05da)) (q (w 0xff2764c78710ba 0x1c456e85b9085a 0x3b7e36a83bb0b4a 0x23ba770c42d0b71) (w 0x179c2f288ed1dbe 0x1b8447988f10bbe 0x1bd476482ef1112 0x239c16988df0d8e)))) (q (q (q (w 0x23ca3c3c7871076 0xcd42f2838d054e 0x23c410281fd11de 0x3b6462088a705c2) (w 0x20ec42e87cb0dc2 0x76437286971062 0x1e1c24686c703b6 0xb4c46f82ed11c2)) (q (w 0x229c2a68d9e9d93 0x6d40e088eb1186 0x2384764818b039a 0x1e1c16988df05da) (w 0x3442888b568f0f 0x1b1c0ea81d90636 0x22225abc2d311be 0x237c3c38d9f85de))) (q (q (w 0x2c1c50b478785a6 0x23c455c81c1160f 0x3b6658383969d93 0x229c28388eb039a) (w 0xc241658ec90952 0xb4c46f86cd11e2 0x3b8e17688e09dbf 0x3b9616988df039a)) (q (w 0x229a773c7231442 0x13d429584a901a2 0x3ba616988df0d9a 0x1c3c1768c3d11c1) (w 0x237c47888ed0d9e 0x30f637188f505a6 0xb3c64f83091505 0x211441d8749133a))))) (q (q (q (q (w 0x30f42d485e70dc2 0x23cc3668ee503b2 0x1e1c47a88891dce 0xb4c46f81d501a2) (w 0x30f63938ee29507 0x76c0ec88311506 0x3b4416988df0d9a 0x1e1c47a848d1dd2)) (q (w 0x238419c8ec89507 0x3b2616988df05da 0x3b9621c82670c75 0x2a0c4538c3d1d91) (w 0xb4c46f878711ea 0x23b2541ced11112 0x326a61ec8ef1c1e 0x1fe44444c9b8a06))) (q (q (w 0x7047714ee79da2 0x3a5a774c2d311be 0xd241c087211536 0x3b2410182e10a96) (w 0x3b4c4708da311e6 0x3b9c07280d90f7a 0x23ac58188a71dd2 0x26cc76888891506)) (q (w 0x12343c388f511e2 0x1e52541c2d311be 0x179c19083b30f52 0x1c9447588f31606) (w 0xb3c2118edf0e4e 0x140ec84a90956 0x23d4119822d03aa 0xbbc44488e10d9a)))) (q (q (q (w 0x23ba002c2d311be 0x1c9447985e51d96 0x3444538ec90382 0x23844448005017a) (w 0x23d437082ed05de 0x237c366848d0f0e 0x2a0c3c2883905a6 0x8ce2a68b3e800b)) (q (w 0x7340da88eb1186 0x3b244538ed90316 0x237c177888911e2 0xf2461e432185a6) (w 0x23cc59e85e50bce 0x1e16393872511d6 0x229c18480d1059d 0x22243c28ec90642))) (q (q (w 0x1b8417682ef11c2 0x1d244d187f11076 0x143ea87cb13d2 0x1e1c47a81d503b2) (w 0x1616988df0d9a 0x1c3a190c54b0af9 0x11442ce47858a56 0x1bbc6ec89328f2b)) (q (w 0x10a42288575092e 0x38dc6c2859d177e 0x149436888f1039a 0x3b406e87bc8f53) (w 0x2efe37586969507 0x327a5cdc6dd1735 0x237c36088ed0bce 0x147425a4c3d85a6)))))) (q (q (q (q (q (w 0xf94007801718a6 0x17ec1fc83fd089e 0x171403883bb1be2 0x239c36884c111e2) (w 0x22243c388f5000a 0x361616988df05de 0xf7456781ef0f79 0x383c2f785a51be2)) (q (w 0x17ec6aa8c929d2f 0x23bc6c283c10c66 0x1447386d11d2e 0xbbc444878711ea) (w 0x1ea2649c2d311be 0x199475b47a98e4e 0x1c7c3908c3f0dc6 0x152c170834906b6))) (q (q (w 0x18440eb88ef040a 0x2a244d987f7187a 0x20ec41c8843133a 0x324c47685e70dc2) (w 0x23ac36086d111e2 0x222417688e10f52 0x239c16988df05de 0x13043c388f5000a)) (q (w 0x8a47118ecc987b 0xa9c2f986dd040a 0x109427d8cba9b0b 0x327c2d98ccd0b02) (w 0x210c4ce8a890fee 0x178c370883b1072 0x23b42a68d8511de 0x6d44538c931186)))) (q (q (q (w 0x1c946d18ec90316 0x1ea44758c3d11e6 0xbb417788e11112 0x23d400288e70d82) (w 0x76c0ea88f10f0e 0xb4c46f88e3045a 0x2f470340058982 0x8b627a871083b7)) (q (w 0x327c2c183091909 0x1d244ce87f7059e 0x764409880b1022 0xb4c46f86c103aa) (w 0x23bc1028daa8f0f 0x16a43c381d7179e 0x48c05e818b0dbe 0x23ac0e4886d08ce))) (q (q (w 0x23a40388125039a 0x16944f94787800a 0x3aec69087208f53 0x1d244128861059e) (w 0x190c4098a89101e 0x23b43d488ef03ae 0x1b040ea81d90f0e 0x230c2a98123017a)) (q (w 0x4940e688eb139a 0x238400288e900e2 0x75616988df05da 0x179447687a911dd) (w 0x1447481d50bce 0x26b41ad865c83ab 0x36ac17382e107be 0x23ca0ecc6df040a))))) (q (q (q (q (w 0x114c32f41d583aa 0x18bc3c3c67f0d0e 0x23c41ad8357048a 0xb840fe8c3e9027) (w 0xa9c6c28813071e 0x237c47882ed11c2 0x1a1a0eac1d505a6 0x367a409c62d08fa)) (q (w 0x75616988df03aa 0x1c341308ea10441 0xaf461f8245142e 0xd6c1ab86af0d42) (w 0x238410282e105ce 0x23c4768888905da 0x23a436d82d311be 0x1274629486d800a))) (q (q (w 0x75a471c82d1187 0x23cc43688ef1c16 0x177c16988df0d82 0xce452d41d783aa) (w 0x75c2fe81d490db 0x2a0c09141d591ea 0x23a424a807114be 0x237c1778889000a)) (q (w 0xcd458341d785a6 0x229c0e08c2d174a 0x22240eb88e716ae 0x23c417682ef11c2) (w 0x7560ea82d311be 0x229c06e8b5711cd 0x4943b38e910f7a 0x23a476d8121105a)))) (q (q (q (w 0x179468241d7800a 0x1c9447981d911de 0x1447481d711ea 0x75416988df0d82) (w 0x75e5bd8b74800b 0xb4c46f80051b3d 0x4941c182e0800b 0x23b42f788ee83b3)) (q (w 0x1c944798ea71a0a 0x75416988df0d82 0x17f439547bd8bbe 0x7563de81d50aee) (w 0x23ac7688e851111 0x237c771800503aa 0x1c447400585a6 0x7561d08416800f))) (q (q (w 0x1d42169c42f1bd9 0x1b6473943a181de 0x1d46392886c882f 0x305a3dec5e3185d) (w 0x178c670486d8bc6 0x223e36e8bc09113 0x3762453c2ef000d 0x10ac21448df8daa)) (q (w 0x23863678d248853 0x28ea473c6df1b85 0x1b7c51748e98da6 0x23b62f98d5091d7) (w 0x3072477c3311cdd 0x17cc69448f18dae 0x1ea62f787a891e7 0x36aa47ac50d1331)))))))) (q (q (q (q (q (q (q (w 0x378c00349998dbe 0x28ee36b8bf293e7 0x24da541c6c71579 0x1a646344937801e) (w 0x2c1e3008c78957b 0x1ffa5abc6c5198d 0x10745be47ff8d92 0x2f0636c8d5696fb)) (q (w 0x2aea5e7c6bb154d 0x31546534abb8d16 0x30762f38cca97e7 0x2012617c6c51a11) (w 0x67469948058a1a 0x31a635d8d6a987b 0x40a63cc7231c25 0x24da07ec0fd0022))) (q (q (w 0x14345ab410380ba 0x1ffe20e87fe926f 0x2b8a5abc50d185d 0xd46a14ae38d8e) (w 0x314c26a4c2f87f2 0x334a649cb850dbe 0x140c2014c9f83ca 0x646974ca789ee)) (q (w 0x332e772816c998f 0x14ac4554ce18e22 0x34262d386b69a0b 0x1662690c4310e21) (w 0x27f45bb45998906 0x1b1434886950dfa 0x33ae4bb8cea93fb 0x3496317833d0e21)))) (q (q (q (w 0x89a694c105098d 0x298a697c0590406 0x298e26a84d308ae 0x34ce370853f0b0d) (w 0x354600a800f0201 0x131408283cb15b1 0x51256cc005132e 0x5160c38189035a)) (q (w 0x27a42868b150949 0x843c64189934a 0x27a425484a50dfa 0x3523c6c005134a) (w 0x35600287330e9a 0x482399c0eb1b4d 0xad457f474d81b6 0x36160e681269aaf))) (q (q (w 0x104c1d1853b0979 0x1a4c2634d9f880e 0x36ae389872a9b4f 0x23ea6ecc1ff0441) (w 0x86c0934aeb95d6 0x1c41144de3870a 0x378e0778de31bdb 0x16450b8dd90489)) (q (w 0xae46818d9f082a 0xccc19183310d6a 0x1b6416a82db065e 0x48a681cd5701de) (w 0x3bc6818d9f8426 0x36e474e8de29bb3 0x340e0778d031bb2 0x36e643581a11149))))) (q (q (q (q (w 0x36e40c8819710d1 0x16bc12886229b73 0x3766349868b0b66 0x5c00980191091) (w 0x1e542cb4de390fe 0x384e29587128f2b 0x9b613682750cd9 0x2c1a6e5c68f1b95)) (q (w 0x2c1e334866d049a 0x39d24f1c9e316e9 0x59c0b4828504c6 0x28b20b3c183143a) (w 0x16cc2d884250c2e 0xf645c14a1d800a 0x155438d4e6f8db6 0x15744ff4e738dd6))) (q (q (w 0x155c2634e75820e 0x1ed41e84e91820e 0x15542ad8a2c9d2f 0x18d43854e9d800a) (w 0x10742c04ea19266 0x145bc4ea78b0a 0x2e560028b9496f3 0x1cfa006c0050019)) (q (w 0x1439c473f800a 0x1cf6002873c8e73 0x12ba3bcc0050ef1 0x143bb44af800a) (w 0x1cde00287368eef 0x345211bc005046d 0x145164d15800a 0x1eb600287ac945b)))) (q (q (q (w 0x3a2a002c0051c7d 0x11aa71fc4950776 0x1e0451687c5051e 0x3aee10182289d6f) (w 0x77c5ca4ec980b2 0x337e2f68cde9d97 0x3ada766c73d0ef1 0x175a768c5851d4e)) (q (w 0x3b4e2d282050bde 0x219a2edc2050bb5 0x197c3404ed980de 0x1abc0fe82e69db7) (w 0x3b7e3898d190d46 0x1bc417381fd0489 0x1a02771c6a30d5e 0x346a772c26104aa))) (q (q (w 0x346e2d086430bc2 0x1dde3bb876b03f5 0x640098017106d 0x11e433e4ee792da) (w 0x1cfc2014ee98c5a 0x14cc2908e4a9dd7 0x2f5c15c88329ddb 0x1a2c6b34eef85ae)) (q (w 0x12746894ef18fe6 0x141438988a29de7 0x10bc6904ef589ea 0x1c4437785369a43) (w 0x1a44194ef78e1a 0x3be62fa8a9b0452 0x3bee11480290445 0x22c2552c6af1549)))))) (q (q (q (q (q (w 0x175a063c0cd018e 0x3bf635986a90bea 0x3bfe133826502d9 0xb92780cb1d14cd) (w 0x19a2781c6b50d4e 0x26cc324871b0882 0x3c16420882b1072 0xd0a006c00d0ea5)) (q (w 0x17623a9c239047e 0x3c1e36d820707c6 0x21206ac0af01a9 0x141470e408584ce) (w 0xef407684b69c3b 0x12dc01383f49e13 0x41c2634f0b877a 0xd7446c8f0d8aba))) (q (q (w 0x1772787c7cb1346 0x17d462e4f11840a 0x261a789c60d0c16 0x3c5e2f38f15854e) (w 0x3c4c36d8a8712c1 0x334090889e9e27 0x33d44c54f19817a 0x3c4c27a87110b2e)) (q (w 0x3c5c1c083490c12 0x3c6e1bf83791e32 0x182430584830cf9 0x3c3c741889e9e3b) (w 0x18342f68dff12c2 0x1a642eb4f0f8c16 0xeac2de85b90422 0x25842468f0f0956)))) (q (q (q (w 0x182c2f68f191bfe 0x1b041bf860d0c12 0x3b4a787cf1b12ee 0x3c5c4bb8f1b8dba) (w 0x1c444c54f1f8c16 0x3c4c30484f50a0a 0x3c3c7738f191e3e 0xdfc20a84110816)) (q (w 0x387a787c3790702 0x183430486d50bda 0x26cc2a589949e27 0x1b041a486e11072) (w 0xd742b98cc09e3f 0x3c7c68684150822 0x10447738f0f12a6 0x1c32790c4150816))) (q (q (w 0x3c8e304860f0da2 0x254c7918f211315 0x3c861c083791e1e 0x269437e831b1179) (w 0x165c42e84f50a4e 0x23642ba86e51892 0xd2420a841106ba 0x3c9636084c112c2)) (q (w 0x102c7928ced1a19 0xdfc79084150822 0x3c3c4a98f231316 0x25da790c38106f2) (w 0x254c7908f171e26 0x1b7462e4f0f9e1e 0x177262ec60d0c16 0x1834305820f171e))))) (q (q (q (q (w 0x1adc05c879e9e27 0x18343078b2f05b2 0x3c8e073889e9e43 0x15042ae84d31a19) (w 0x2f4c20a84110816 0x262c78b835d11b2 0x1a7c36b86d319d6 0x10442058f131e42)) (q (w 0x24241bc8349082a 0x1ebc1e84f139e1e 0x1b747894f178f76 0x39c60f88bc9e27) (w 0xad47894f25817a 0x1c32787cf0f1212 0x3c4e304860f0da6 0x90c12085e31409))) (q (q (w 0x3bc79289529e4f 0x3ca61bf8e829e4b 0x3c52795c35d11b1 0x119c6994f2d8bca) (w 0x3cc637289ae9e5f 0x3c3c4bf83491e2a 0x242278ac6bb1796 0xe047898f3385de)) (q (w 0x10547948e4b06f2 0x262a1bcc40b0822 0x16e21bcc3791e2a 0x183430483bb0daa) (w 0x2a663218a989e2b 0x3c3c4bf8f2d06f1 0x6842838d3286f3 0x3ca60fc82e29e1f)))) (q (q (q (w 0x156c20f87c308d1 0x27fc3368e730a96 0x24ec2ff86431752 0x186e30d8a2c88d3) (w 0x4823e1c0dd0f3d 0xf245d149ff81ba 0x36160768d849e6b 0x183c3868ac31e65)) (q (w 0x3cde4c586090482 0x319279cc6d31e65 0x1fdc37085870d72 0x279c414882f150a) (w 0x1c9c7738467034e 0x1824307828b070e 0x105420882a51bc6 0x261c79686430816))) (q (q (w 0x3ce479b4829854e 0x1672414c98b1052 0x25b40e683910e0e 0x305a383c45f08ce) (w 0x279c4128a891e52 0x1a843678ceb0e0e 0x1054208840b0d32 0xb8410b81248e0f)) (q (w 0xa2c383870d070a 0x378c1bc86090c1e 0x102c20a8411054a 0x261c796898b0c86) (w 0x1c1e414889f054e 0x20be17085c30249 0x227c38383870716 0x14f2383c3791052))))))) (q (q (q (q (q (q (w 0x3c542c9859b038e 0x119c4bb896d0bf6 0x279c2a0861308be 0x26cc4158b751752) (w 0x105420588391082 0x14f637286f50c86 0x183c24a86df0d6d 0x1b64414c2b50c1a)) (q (w 0x31967628d0293cf 0x1aec796853d0dc1 0xa946f182a7130e 0xa2c20584150822) (w 0xde4417453d8e0e 0xde629e838b070e 0x184c4bb8a3b1e65 0x1b84420882b1752))) (q (q (w 0x261c30485e50d76 0x14f41c383791c96 0x102c14582a70e0e 0x364a1bcc4150822) (w 0x1cfc74b43879636 0x81417783868717 0x9045618f12870f 0x31744bf453d9316)) (q (w 0x1e7a417c3790e0f 0x17d44174a3b9492 0x1e7a1bcc37912fe 0x512417c0db01d6) (w 0x492024c0150092 0x2b1456141458392 0x1c4c4c54ac58612 0x14dc3894b1b89ea)))) (q (q (q (w 0x262c29e87270da6 0x182420a840b0c1e 0x3a5e06e81229bc7 0x3b1601a80b50749) (w 0x16ea796c54b12c1 0x90c1208977140a 0x22f279bc60d0c12 0x12547454f239e46)) (q (w 0x1b4424a8dea9e73 0x2a342694f3b8a4a 0x3cf61768908951b 0x3c4279fc5f518b9) (w 0x3c46306860b0dba 0x227a3e1c0ed0f85 0x3cda7a0c2f11cee 0xbb437089090d7a))) (q (q (w 0x1cc47988be29e87 0x6ac43f82a9130e 0x247c304860f12da 0x2f8e79f897f06f2) (w 0x1a342e584c308d1 0x179432189af0e42 0xa2c43f82a9130e 0x2a244d18f3f12fe)) (q (w 0x3d041b244699366 0x247c121824105c2 0x265458d4f4186f2 0x25b45f1854b0b02) (w 0x182430783091e82 0x2c6e36f89610d32 0x39c08e821b05b5 0xbb445e889f1212))))) (q (q (q (q (w 0xddc0c5819f034a 0x247c14584691636 0x26cc354869906f2 0x210c3fb88450f42) (w 0x1b7c4b088411056 0x2c6e178889e834b 0x3cda0d2cc230349 0xbb47a189090bc6)) (q (w 0x3cfc4bf8379123e 0x262c2468c9697c7 0x2f4077831712a6 0x183c6bb82d9117a) (w 0x20e264bc3090c12 0x69634c8be3034a 0x2f8e1bc82ed123d 0x2f8c48481a5172d))) (q (q (w 0x25dc36b8f36834b 0x93c12985b097c7 0x3c5678a89769e6f 0x9dc5164f418bc6) (w 0x2a662f08a989e8b 0x3d1e03281eb044d 0xb5c16d80e70689 0xfea1a2c243047a)) (q (w 0x3c544a94f4980da 0x3c8a78ac6bf0d7a 0x3643cf4f238346 0x1b9c27e86f89e97) (w 0x1a6435482d69e9b 0x242441489529e9f 0x20a635c86c10d7e 0x1b7c1768b971211)))) (q (q (q (w 0x22f27a8c379123e 0xcfc2348377033e 0x27a44158345192e 0xd2434c8f4f0f42) (w 0x211441d88391082 0x1afc37082e105ce 0x227c15a800b12a6 0xbb4178821d1212)) (q (w 0x247c0d285df0516 0x6967a8896106f2 0x1b8435c82191e85 0x8760d28379123e) (w 0x182410c82110b75 0x1b541a2c1a50c1a 0x32ec185837688d3 0x13742138719172a))) (q (q (w 0x16bc699858504a2 0xfec1d5845f0b66 0xa2c49d81ab07f2 0x1e842d08f15042e) (w 0x1fdc41d899d108a 0x1ef41e4864d1086 0x190c4c382a910fe 0x87441c8a89182e)) (q (w 0x8647a08379123e 0x11a44bb81a503f2 0x25b2185cf3f12fe 0xf244c3830b1286) (w 0x2a2460b87bd0c86 0x3d044bb821d1072 0x85c0fc821908d2 0xc2e79f897f034a)))))) (q (q (q (q (q (w 0x25fc3de83c91285 0x3cfc0d2821703f2 0x24242c58f1888d3 0x1a4c5f18ef30956) (w 0x12c2e783e50f3e 0x39a41fd83ab0792 0x25dc2fb88e51e3a 0x7e4208848308d2)) (q (w 0x3cfc4bf81a5042e 0x11a618589530d7e 0x1c6610c82110b79 0x2a2441d89e908d1) (w 0x1292234c21d1072 0xeac2a0872d1732 0xd1438c8b750d9e 0x25dc346869308be))) (q (q (w 0x190c60b85cd0cda 0x26cc4158469130e 0x20e442089e91512 0xa2c304821d1076) (w 0x3cfc4bf81a503f2 0xde418589530d7e 0x11a65f18f3c868b 0xd142ef87198bc6)) (q (w 0xde448f8f3f12fe 0x2e6610c81a4868b 0x11a21a2c34512d9 0xde448f85a91732) (w 0x191e3238a2c88d3 0x68c44f8e5d1179 0x247c1a2818b0352 0x3d141bb4b9986f2)))) (q (q (q (w 0x1c0c5cc86e70c3e 0x141447a8cb10dfa 0xb6c18486d31316 0x80c15a882f05aa) (w 0xbc41088909113e 0x305c3de844905da 0x20e43d089a51512 0x178c10e88451076)) (q (w 0x1afc1a2846912ee 0x24ec2ff830b12a6 0x25fc1bc891f0516 0x6960d281f91e7e) (w 0x2b6210ec1a91e45 0x13e45ca430b875e 0xde628588bc868b 0x23ec335836b135d))) (q (q (w 0x203c4d2882510c2 0x190c309880b1512 0x1854516436b8dca 0x2b5c5ba44698c2e) (w 0x6dc4168aec8bff 0x182c2fe867e9277 0x2b5e4c381a50c12 0x254c45e8ce512c1)) (q (w 0x13d4282850b0a96 0x21fc0d38d330b0a 0x14fc22f86bb090e 0x2f8a29fc6bb0dc2) (w 0x694340853f0bc6 0x25fc79986090c16 0x25b4392898b18ba 0x14fe4c3891f0e52))))) (q (q (q (q (w 0x2e662d98d630b5d 0xc2419883791785 0x153c326871a86f3 0x2b5c2fe853e992f) (w 0x205a29fc987113e 0xaf45a84ad78e6e 0x1b4451f4b518932 0x227c178853e947f)) (q (w 0x18543ff866e8a7f 0x10fc6e584c499cb 0x1b4c19f8e129e2b 0x19b2709c6090c1e) (w 0x384278cc4410c92 0x67448f88bd0672 0x3c76304860f0352 0x2a1a791c6cf0e25))) (q (q (w 0x31b27a2cbed0222 0x3d462c0858509f2 0x3d4e08281090e7d 0x3d56374830d0df5) (w 0x3d5e4bf83c91e21 0x3d662ef85e50e0d 0x247c393853d1e65 0x262c4b6889f1636)) (q (w 0x3cce7ac853e9637 0x25fa7acc6e516e9 0x20e44d98b75070e 0x14fc35d889f0dc2) (w 0x2c6c1a486e51e66 0x3ccc5e98b1a870f 0x3c744a94387870e 0x13d40c58d6a9637)))) (q (q (q (w 0x2814389838d0d7a 0x24243698cd31586 0x3ccc17882ef123e 0x182412182410c1e) (w 0x262c44f8387034a 0x12a458d4f1d8692 0x26cc3fb899b0b02 0x20ec41c884313d2)) (q (w 0x2f427a86bd0dc2 0x33445618713140a 0x247c48486d319a6 0x3c7479982f105de) (w 0x90c120860f1316 0x2c6e44f83870c12 0x3c762828f45176d 0x22f45a0c50b1681))) (q (q (w 0x1fdc78e89531a3a 0x3c7635d86e11086 0x64c7adc50518d1 0x31f44f388d912a6) (w 0x247c4848f1d12c2 0x2c6c79982f105de 0x3c821c3c89f070e 0x1b7c36982b511d6)) (q (w 0x2c6c796896c9637 0x242429e8ac30e4e 0x90417882ef123e 0x14f64c58387113e) (w 0x19a2337c41d0cdd 0x269430c86f9083a 0x1076420882b1076 0x9041988ac51179)))))))))) (q (q (q (q (w 0x25fa562c53d0d76 0xe341a48f311bca 0x1be428888bd038e 0x3c8436b89770c26) (w 0x1b7c4758953158a 0x1aec0d282b513ce 0x2c6e29e86e50a7e 0x3c761a6834b0ef1)) (q (w 0x1e7a790c35d0729 0x25dc57f849f01c6 0xc2456288fb12a6 0x29140de89a5071a) (w 0x157437088d91076 0x3ccc29f86bb034a 0x1b941778909056a 0xe1c44f82f1123e))) (q (q (w 0x26cc58d4ac58a7a 0x1b8441d8839134a 0xbbc484853d0d76 0x227c178891f1e66) (w 0x15747958ac49637 0xbc448f8b1b12c2 0x2362562c387113e 0x1cac2a983791a22)) (q (w 0x24247998ac512da 0x1bd417882ef123e 0x14fc33083870a7a 0x26ba1c3c1a5113e) (w 0x20bc70c453d9756 0xb840c380490fd6 0xe1c20a84110486 0x62624681888a7f)))) (q (q (q (w 0x88244fcf25070d 0x3cc5a54ac583ee 0xfbc1f485bc9637 0x49402c882e87df) (w 0x1e7a5a5c3870242 0x1a9c101882f0e82 0xd940a1899105c2 0x384c5b48b4b036e)) (q (w 0xe1c20a82430482 0x1e7c6108a3a9a23 0x16403283650286 0x2d2c09181b70386) (w 0xe1c20a82430482 0x227c4c54c21856a 0x3082688cd111842 0x34444b088eb105e))) (q (q (w 0x2d2a610c387056a 0x2d2e1c38c21039a 0x247a610c1f90ba1 0x2d2c48482ed1d0a) (w 0x261a5a5c96d070e 0x182430585e51632 0x2d2c2ef896d034a 0x25b65a585df0e0e)) (w 0xccc61d89a11bc5 0xad41c386f50da6 0x1343 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,548888),(5,959366238378950809),(6,19948382936384840604368900),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,515044718053547161499015979150),(21,13221699717),(31,13208337187768711176199),(36,549711270910478348705445650567),(49,936857587298738309),(59,62870636594536924620849285),(66,1067465272343003277),(75,67102983767833649421090950),(99,954848886466486293),(106,163423802254450953630540414980),(126,954862087519273109),(129,127008895303815),(155,986386185466314899),(162,106113140924552),(166,5801001907481576369783034735730710),(179,4746633559128757341112566428147860),(187,4612109403525766094877),(192,7708226811039982178460666096820289),(196,126035128930346450903801933),(210,1925297),(234,222108194734179),(235,1616859344019447902),(236,1157531218247622792),(237,1253397),(241,1315079681447600132),(253,161631296610310),(270,8670784948096169680929),(278,1153060608666992733),(281,106389051186297566000308253),(283,1769972931565568044),(285,105565935476894),(300,66800826099900788803485832),(301,633901773675270397285614624942),(310,13577312602188096593959),(312,210013029539887),(320,122057536045215),(336,1053948428160475281),(342,8855301951524280041616),(345,1819486138784964626),(355,37782695435645196773670965),(361,125359158239381),(362,103366241058964),(367,9445872482560035258516),(368,1556646),(372,99517413433477),(389,255924466300163609241788862052647153520837195420868614),(400,1585320401323090000),(410,1053948428361777309),(413,1053946228801650845),(418,2535576054278599099717986134999084),(431,1053948428495978655),(437,108505704505395335228334145),(438,4612122915425703477313),(444,71031513196851759665709153),(451,1925272),(453,30830486412040401280090116),(460,80273342496835),(463,75564874335441879278280851),(464,815235655193903188),(465,108311694327940),(466,109411205955716),(467,116008275722372),(468,124804368744580),(472,1459212464192790532),(473,1459221259950268420),(483,1026937276964839556),(487,1468220762757849127),(488,1468229558850871302),(498,1035945575865442438),(503,1062975419496824969),(511,1513271053555212304),(512,25636462686),(513,15053020595190753755202),(515,112709740839044),(518,113809252466820),(521,120406322233476),(523,990910129817165977),(526,933444573054567718107344601165),(532,1153060607123661005),(564,2292182188181463838263381710028846),(591,15369412756),(595,1531274456545656852),(598,127554490237063),(599,1842030525603495980),(603,120960574849172),(607,77380587588826834210037908),(616,14899929286),(619,15101255887),(623,12544308439912179998740),(624,126941712488478997090025498),(631,135254830178519),(668,1135030266232471708),(670,945894393044345653132953960510),(671,8670969618226518163615),(703,8744801651410431770822),(712,9482639885309171630216),(716,9445818456959444811936),(721,1153060604975915181),(723,15436906723),(734,1062977070777794724),(737,7121298999746388820105),(749,15973802199),(767,36876406926329292692013126),(781,20771479616327491572077834781940203566),(784,2271899778577775274351287710793772),(785,13429788193594314162220),(786,13429788191944442740780),(797,1080994217999302828),(798,9298240007367881752712),(799,1135037413527748780),(803,18777597050402363529304283675741339692),(809,13503521126143398363182),(814,131957436039342),(815,131407076245678),(823,111225344855152483034046512),(843,15385134060406556999730),(889,138555311210682),(895,1711436585126035516),(896,103065538357668497993728060),(899,15772483686),(904,1153060608667254972),(906,12618009843414641926169),(908,1058473462828163137),(921,815239503753126021),(922,1135013221788254238),(923,1751958533056086060),(924,1787965337157812228),(925,11400650838089163833364),(926,1823994134176776196),(927,1842008532686258180),(928,945855437886095507),(929,1878069771875614780),(930,35062427851553545898213396),(931,1153027620096827559),(932,3547445),(933,1711436585663037532),(934,99516540985491),(935,3252501),(936,1139543210634780829),(937,864795044384989340),(938,3252503),(939,3350807),(940,3547417),(942,3547421),(943,3547423),(945,3252517),(946,3285285),(947,14429528199),(948,3350821),(949,3252519),(950,3285287),(952,3350823),(953,1801471740275482642),(954,1769946542883889170),(955,3910970977696532979718),(956,1819512527466643500),(957,135256373649606),(959,14352044320389790793794),(960,14499618272979467206722),(961,14794766178158820032578),(962,77380587633871626576560285),(963,77380144848956866029813934),(964,5192920853161189796119410466226348),(965,117658348167263),(966,312047864918742110069964456201002068973286597073190918),(968,3350841),(969,117268165960611931365933084),(970,1153045214430617760),(975,129202415255684),(976,3547457),(977,3187015),(979,262473514794756239832709087236),(980,15504023767),(981,3318085),(982,3431436709216217350150),(983,3252551),(985,3318097),(987,14942340130748496445506),(988,126035018123768025208995866),(989,14610298737421724516418),(990,1612345298226036774),(991,80273342496875),(992,1026900988382969956),(993,1058463020689301638),(995,954843394345042004),(998,1044934630493560965),(999,1535796200195457084),(1000,19275996696640531701791571590420660244),(1001,135254830145749),(1003,114852565098911132782338093),(1005,1724926491542208543),(1006,272378244514564324466885181462),(1007,12950091770787864870978),(1009,864771401797632064),(1010,1134987379439861884),(1013,113260906021007),(1014,1080944183911415920),(1018,3023201),(1019,3514721),(1020,10738671764),(1021,963850593599782998),(1023,15385052987366054699085),(1024,3449189),(1025,3481957),(1026,37782769240641937435402317),(1028,3121511),(1030,3449191),(1031,3481959),(1033,77380587593332632860598448),(1037,2271904730338006202848682145497134),(1038,3006791),(1039,1035908187637710950),(1041,15053047628335000698926),(1044,15772344437),(1045,3481969),(1046,10738671749),(1047,1058445428503257222),(1048,15237560107816880586802),(1049,684627416702812184),(1050,7084252354570109820981),(1051,1008886589873487968),(1054,25569427560),(1055,12544348967910376710164),(1059,810728206269186100),(1060,657604719426961424),(1062,3579082729299630407712),(1063,128658364154028),(1068,3137877),(1069,1053948428361834670),(1078,1612349146651205670),(1081,1139534415078260870),(1092,1612345298225651719),(1095,127005539819679),(1096,1085493419378909320),(1103,8670784948098049048663),(1107,548917),(1111,126034796825896133218549796),(1121,14430134404),(1125,711649014467035166),(1135,125908847075538),(1136,9445872508951535780027),(1137,118211661267097),(1138,1085493419378278533),(1139,14430150854),(1140,9335178524913699397813),(1141,14429864071),(1142,132506654728328),(1143,8117436686676624883865),(1144,125906699378869),(1145,1108018014988058799),(1146,1878069770868924493),(1149,14020088513050473963580),(1160,1044962122311188646),(1171,127558852821190),(1173,5192923329040936262423042153939100),(1175,115465624150917801633947742),(1177,633901773896676373164203933900),(1179,15385147564608570695757),(1181,8523409194030191599769),(1182,125906229338259),(1183,132505111412872),(1185,132506252263560),(1187,15302557813),(1206,1925216),(1223,12618036870511105556559),(1224,16510337205),(1225,103366241001605),(1226,210015110283326),(1227,1540282755446382614),(1228,14430027942),(1229,210013029818430),(1230,3416421),(1231,13171484234767120597040),(1232,139103993077941),(1233,3383639),(1234,3416445),(1235,14056855885013754445856),(1236,309521886338974382107604516896),(1237,37783433323428041827393568),(1238,1071984270166614182),(1239,1720442135448969278),(1240,837758051981418645),(1241,3383679),(1242,3137917),(1243,134152565792805),(1244,1008928925903593630),(1245,135802303979668),(1246,1098995421160833157),(1247,117112082702469),(1248,3121521),(1249,2535603292889062664220725840937040),(1250,8744567407048492089396),(1251,9445872512251077689564),(1252,9297884160865784561694),(1253,123705729687688),(1254,106113543643272),(1255,13208364209916567396422),(1256,3137913),(1257,990909030104211609),(1258,37783101322570959992520752),(1259,35062317171089103640510484),(1260,623995531359238162279860240532),(1261,869283249036984350),(1262,689125516221349918),(1263,29319919527919614859411478),(1264,3137889),(1265,36876406926330942429200416),(1266,3210116313281259102228),(1267,129207046414517),(1268,3416405),(1269,13023923784178958221332),(1270,128105990357056),(1271,1099008066820260036),(1272,29319919527919614859722784),(1273,106110388969539),(1274,1017897085515251736),(1275,14429962418),(1276,15503909074),(1277,210015110414430),(1278,37782326446705681365180436),(1279,117108727029907),(1280,29319661241973535297241117),(1281,1099002018432434381),(1282,837769048171520100),(1283,14899929223),(1284,9334908288592877338778),(1285,1026943867390058592),(1286,689125514073587740),(1287,7121168378863580069916),(1288,309521886228302928163606331430),(1289,7010478906672380321934),(1290,689132662241525788),(1291,128655813984433),(1292,120960574922900),(1293,1153054008711544992),(1294,32519705027659348935003224510071125509804759826468),(1295,76473782561661419192287373),(1296,1153054010859290784),(1297,87971467567237),(1298,9445872508951536042172),(1299,117110136316040),(1300,139104663273524),(1301,8855126288044705611828),(1302,262470492037476332793191841836),(1303,16510238855),(1304,1098995419684708499),(1305,1153054008711561404),(1306,118210855846020),(1307,103366241132692),(1308,16510238783),(1309,1108014713701187716),(1310,9445872513898734166197),(1311,1139531666433941652),(1312,1044944525963886727),(1313,1556615),(1314,12953313415),(1315,720662262310920328),(1316,16510337171),(1317,108861181722759),(1318,9445872513898734067869),(1319,869298093987987519),(1320,716158662683558024),(1321,1139527817807241364),(1322,134153036538004),(1323,127557107761288),(1324,1053947328648847525),(1325,9445872508949925167261),(1326,2353017036080758018233946767392788),(1327,14430126215),(1328,1080989265095893016),(1329,9076807008793224528027),(1330,15503777924),(1331,1071984270166769830),(1332,130857454854342),(1333,139100368904340),(1334,1556655),(1335,3514709),(1336,9297843613625530097688),(1337,6641553030194527731764),(1338,7822144650911939199040),(1339,7895931627206777421888),(1340,1085495066498465928),(1341,135254360244403),(1342,725165861937872960),(1343,76473782561664169179316385),(1344,725165861937872926),(1345,1711436584387518493),(1346,3449209),(1347,468424944620576788),(1348,3383655),(1349,210013029883966),(1350,135254830145702),(1351,210013029646387),(1352,9335052421375286984858),(1353,1157560357117903009),(1354,9445872500154973159629),(1355,1153045213624926301),(1356,4612194981816908103728),(1357,15503589511),(1358,9445872513899069612189),(1359,131407076188334),(1360,77380144857964063808397509),(1361,77379886544987041975279776),(1362,1153060608667254963),(1363,22885073000),(1364,1085495065156288648),(1365,1044941228570157192),(1366,1153054008711561376),(1367,9445872508951737270445),(1368,14429864102),(1369,1153054011731320968),(1370,1085495066498482312),(1371,132504104517768),(1372,9445872482559699689625),(1373,563007134200651836),(1374,77380587620358628872519861),(1375,117111746961556),(1376,87971199090833),(1377,869298644079460476),(1378,68915413338628501955215492),(1379,106389051217826614903808017),(1380,10738671761),(1381,1711436585663037500),(1382,1080990366486618164),(1383,1044961022799683748),(1384,1540284404713799750),(1385,3449175),(1386,3137879),(1387,1643872141999194156),(1388,31240779577655527425639675988981227375052806209540),(1389,1099004215777730733),(1390,5111771407403575510474127448834244),(1391,130307698565256),(1392,1139539361270243502),(1393,4612122919272450531357),(1394,309521886338924840862301519904),(1395,309521886338924839761984585760),(1396,9445818461905300660384),(1397,63145550647122476797166260155119534116),(1398,127008492937348),(1399,1044931881580241029),(1400,1139531116677685405),(1401,76473561146694288360972484),(1402,76473634987712128721838227),(1403,1139539361270186141),(1404,4501442454832206561312),(1405,9076897091229924630676),(1406,139100368904339),(1407,117110136520837),(1408,139100368904325),(1409,12544222866021097578525),(1410,309520072655047512638869700640),(1411,500916249433740747871160036878566971506754),(1412,29319919496391666742583325),(1413,102763306875732796166021140),(1414,5192920853161189796119410466488524),(1415,9445786914166779666589),(1416,12987016787982039646225),(1417,810733700538114069),(1418,114852565098911131373248581),(1419,134153036538020),(1421,1031445275242373253),(1422,1053969318881362087),(1423,210022761488506),(1424,37783433354950489835978772),(1425,135252883710111),(1426,8302025743298779676831),(1427,1098984424098472084),(1428,99515734925349),(1429,7084401004151520624668),(1430,75566055071195379098968221),(1431,1098981675319574661),(1432,1098977826827509908),(1433,1044931881580273797),(1434,9335097462319832473764),(1435,864776896871931929),(1436,869298093987987615),(1437,102762974748764479068282900),(1438,1540284404713824326),(1439,12986944728738130296861),(1440,12987070831177568067609),(1441,16510263359),(1442,7121298999746388861088),(1443,127558852313224),(1444,8560320698775009263749),(1446,9224480056518695886995),(1447,7748434239113395339411),(1448,117108659953811),(1449,3579060210201176481821),(1450,1139527817807241369),(1451,14021056788617746849869),(1452,563003283292282909),(1453,114852565098911132782731356),(1454,75566940623001156840734867),(1455,1720442133703827487),(1456,12581242475301330190396),(1457,113260906135695),(1458,124825649627337670324174870),(1459,9445786914167115210897),(1460,139100368871557),(1461,309521886338902317915691253780),(1462,37783211890433314655543316),(1463,4612068869479717904404),(1464,135802303979653),(1465,12953370783),(1466,1720442135448969310),(1467,12544348966810663755796),(1468,3166850113202627131669033295454382120826470417),(1469,3137895),(1470,37783433336941040001228877),(1471,13171538285660035973180),(1472,9076811512392852299974),(1473,1108009218089869510),(1474,14430027923),(1475,14430126278),(1476,126035128867289459990429732),(1477,7822131103828367581207),(1478,15975024496765919461384),(1479,135253286338695),(1480,131957435981998),(1481,66497856833789775383339156),(1482,33551491928950896100589612),(1483,16510263462),(1484,7221260810945623479514783197593604),(1485,1071984270167023791),(1486,279807698323500495343442067494),(1487,4612194981816907989030),(1488,91819959591047),(1489,1612350795918647366),(1490,9445786914166779674781),(1491,9445818461905300488349),(1492,13577312604388730921008),(1493,13208422760010325221446),(1494,1080947480902557720),(1495,1153060607928934560),(1496,9076838540034976899143),(1497,1135024764445753439),(1498,9445602264932722991264),(1499,12987070831177568526368),(1500,1085496166010273969),(1501,8781442908838572581009),(1502,6896653167013176940455133813817412),(1503,15385107028912718364722),(1504,8634035592734449189021),(1505,68726456811580),(1506,4280113051144748154902),(1507,563007133730701341),(1508,13208765030283403370534),(1509,25703645288),(1510,468422195706847257),(1511,22885146728),(1512,114362497957957),(1513,68726456827966),(1514,107601666485341776270606372),(1515,103366240837765),(1516,16443228341),(1517,15503704245),(1518,123708011389076),(1519,27918237800),(1520,9445872513900143747260),(1521,129208187002980),(1522,1080990368634101844),(1523,1035945576267300947),(1524,1720443784515035223),(1525,131957436039345),(1526,468426044132204566),(1527,7221003339064120070193309094289476),(1528,124807187701924),(1529,138553766846531),(1530,124806717800596),(1531,9445818464106740195504),(1532,1067447680156934276),(1533,9445818439364506919072),(1534,135251876716679),(1535,15503605895),(1536,6896643259562672859308497589387284),(1537,954849988797194324),(1538,8191210148874247463057),(1539,7674638256169192398983),(1540,864796144500588702),(1541,37783211921961261162004511),(1542,114852565098911130903347229),(1543,1031423832416747653),(1544,74357793419942944623575218),(1545,16510263471),(1546,1139548710138978476),(1547,13208364209916567396390),(1548,127006345150639),(1549,27649802344),(1550,563012082607079492),(1551,4612154440623094734868),(1552,13208620918393929523270),(1553,1359935),(1554,516135),(1555,1080989266974941236),(1556,4612077878328575647773),(1557,37782141889192951520952351),(1558,140750441799840),(1559,8560316187477793742984),(1560,520012606275053889263090421656877483671632),(1561,9445872497403912102053),(1562,1085494518889906311),(1563,4612077878328240087065),(1564,77379886544978794094362783),(1565,1139527816666587289),(1566,35062427860559644097486873),(1567,1139539361538744494),(1568,12544348966810663952413),(1569,1135011022027219100),(1570,135254360342599),(1571,1720443782971269151),(1572,1720443782971244575),(1573,1135039062794535017),(1574,1080989269122424916),(1575,131956831232101),(1576,810733703222796349),(1577,14161166468),(1578,16913301621),(1579,9445818456959444811983),(1580,15302295669),(1581,42540427933790804778730348264128422098),(1582,15772483815),(1583,9445786914167584981137),(1584,1153027619291521184),(1585,1747442840008957956),(1586,117110941851801),(1587,1080994217999302821),(1588,4612154446121257369632),(1589,210013231210558),(1590,123314603042287727034376258),(1591,64079746868077093224218708),(1592,138005219827910),(1593,1657386792460812336),(1594,968373436022988947),(1595,968373436358566035),(1596,626470506219350395132292153520),(1597,4612122919274463871008),(1598,118210453479583),(1599,12544308441011691626564),(1600,1585320401255530525),(1601,1585320401255964704),(1602,1153060605445120093),(1603,287231409033736142290602426388),(1604,1022575348967357926247345201202),(1605,9445872510600199241915),(1606,887303695062114436),(1607,936862535100989575),(1608,9003002017000365400221),(1609,14430027908),(1610,981897982156210240),(1611,1720442134777831503),(1612,13577871053491706593360),(1613,12987016787981436035104),(1614,1720442134173540383),(1615,139101174407341),(1616,1031423832416821381),(1617,13577312604388730921040),(1618,107599010140684363347304516),(1619,123314344747336099095494722),(1620,1711506404651393084),(1621,1711436585461653564),(1622,76171182081789450612244640),(1623,118211393142943),(1624,14020088509750529499195),(1625,14020088509750529450013),(1626,1711436585461653596),(1627,210014908588079),(1628,1531287651155091523),(1629,307042983687519092713074475052),(1630,277330608654923736974124138512),(1631,72539681652918763341316112),(1632,127008492937429),(1633,13134604256868827963428),(1634,1139542110049312935),(1635,8634058124478226407589),(1636,107598678076773038438522948),(1637,594282856124500891624589729940),(1638,886471457437845056170932953120),(1639,869298644079050780),(1640,139101174407316),(1641,139101174407332),(1642,210013029670971),(1643,7121258454154327588892),(1644,881448370657337264750505599044),(1645,134702322122836),(1646,8892402629997260832913),(1647,1108016365720871127),(1648,5192923328738667914020240177209492),(1649,14094897806459651350560),(1650,1032553218108844285700589854768),(1651,108312969494662),(1652,1585320401322639391),(1653,1026940575633997924),(1654,15503909077),(1655,563007134536024095),(1656,14429962421),(1657,76170185763930494244798588),(1658,122603935957054),(1659,210019539697758),(1660,14430027871),(1661,135254830145715),(1662,103912238284892),(1663,14429184071),(1664,210014103388219),(1665,1008923427472842905),(1666,9335065932722111774748),(1667,8634058129426028748932),(1668,75566940623003356736667826),(1669,9076883579334148505775),(1670,981902380337037398),(1671,1153027620096835759),(1673,14899929298),(1674,63472786966907651102848931733105393708),(1675,194071185047614),(1676,626471413061316077540284399773),(1677,4169428086951623770150),(1678,117110941851805),(1679,1153027620096835647),(1680,1153060606586691772),(1681,1085494518219407496),(1682,9445872508950931742893),(1683,1134993975838253151),(1684,12617996332616565071891),(1685,37783211944483109401493536),(1686,37783211944482007742152735),(1687,127554355929223),(1688,14610298741271156064322),(1689,4280113052794351124512),(1690,9445602263833278390417),(1691,959366236432547868),(1692,1080983771162443888),(1693,118211795656837),(1694,1044949476517675141),(1695,14020088509751603462235),(1696,15503966423),(1697,8560316187477793636484),(1698,127557309087877),(1699,8560316187478465282246),(1700,9002970490152766840979),(1701,287231409033736142291944603668),(1702,227057339318334),(1703,112713230590085),(1704,954862087519248519),(1705,4501501003276764282912),(1706,9003074085041039106244),(1707,14295670917),(1708,12544348966810663755801),(1709,14899929301),(1710,968389931717247108),(1711,13208337187768711651407),(1712,135252682358959),(1713,1315111018065862660),(1714,12544240884268098854917),(1715,28253782120),(1716,23690379368),(1717,4280113052794485440544),(1718,114852565098911132446892085),(1719,139100368904345),(1720,125908377288852),(1721,12986944728738130567197),(1722,1556519),(1723,9002857884217955819673),(1724,1153045214564835488),(1725,1153045213557817503),(1726,309520072839546484622080311376),(1727,1035950524204638342),(1728,99516540985477),(1729,9335065917328211574932),(1730,8301994206003068993669),(1731,76473782561672966145056988),(1732,1139534415078654100),(1733,9445872513900143747292),(1734,1153027620096704671),(1735,77380144830940816776732848),(1736,10738671751),(1737,127006345150630),(1738,14430150791),(1739,4280113052794485342240),(1740,37782769222625337754779677),(1741,120960574529669),(1742,12752117895),(1743,91820295135380),(1744,8818588628804915822788),(1745,1139543212580937888),(1746,12953264273),(1747,1540285504695230486),(1748,287231409033704604446813822996),(1749,636376747059503477259805360316),(1750,950343643813716100),(1751,106113409425556),(1752,86321931649169),(1753,87421443252359),(1754,1720437186975481918),(1755,35062686128492424259174429),(1756,711654512695975969),(1757,1044943978355556433),(1758,959370086871089300),(1759,12986944724889504325663),(1760,9003074085041173471396),(1761,135254360367302),(1762,1720480069405302815),(1763,194072191836261),(1764,2687563784453180771310811903937357165066682520),(1765,1720437186371412047),(1766,307042983687519092713074475045),(1767,32519794234724528482963367466893020315057903927362),(1768,125908847091925),(1769,70729281746455554384191633),(1770,135254830145726),(1771,563006585048891452),(1772,7383678546518012172228435154403396),(1773,9445872506202488479932),(1774,9445818463007429894320),(1775,107598678099293235598630948),(1776,4612122917624860639254),(1777,71032214191144811187372156),(1778,1892530),(1779,633896029395852145253445492884),(1780,75566940623003906559590578),(1781,1098999269653364869),(1782,127555161342105),(1783,12544222866020157857817),(1784,125908376821907),(1785,12986944724889839869981),(1786,12987016787982039638033),(1787,1153054010859307228),(1788,4612172460519766794272),(1789,9076870068535266394319),(1790,125906699329684),(1791,1071984270166999255),(1792,119860593524803),(1793,9334917296341484306460),(1794,127008023134406),(1795,1253524),(1796,108209708009455645025157126),(1797,24093032552),(1798,77380587633871626241056925),(1799,15504023750),(1800,9335178530960543547549),(1802,1139534415078768788),(1803,135254360342735),(1804,87421443276945),(1805,1098995421161300116),(1806,106390084249006641368277023),(1807,9003074085041039229141),(1808,4612181467719021535264),(1809,1044931881714524295),(1810,711647912471830561),(1811,139102516822221),(1812,139102651064525),(1813,12987016787982039588881),(1814,1139528917520195737),(1815,70729281737441757120159897),(1816,1085495067438252168),(1817,12986944728738600050713),(1818,9335137998564367016093),(1819,9335065933273747693721),(1820,123709487833223),(1821,1013431976714674336),(1822,12544799401545225371715),(1823,1139536614907371733),(1824,9445818463007429755073),(1825,125908847075476),(1826,206715971493989),(1827,1098999269652856979),(1828,563007134200504349),(1829,981897982155882520),(1830,9003056070092773687460),(1831,1139534415481462938),(1832,76472675473257231524511892),(1833,16510140563),(1834,127557309087897),(1835,9445872510601273245907),(1836,68010305583082145873928345),(1837,117110136324243),(1838,99516541018265),(1839,4058720597062372016160),(1840,9445818463007429746864),(1841,1085493418707820751),(1842,1004416529646256264),(1843,7933032305682778628231),(1844,1085495068646211720),(1845,1053966022494265479),(1846,12986944727638752878617),(1847,127008694296791),(1848,4280113050045102309444),(1849,210014103625815),(1850,14094852763865636397081),(1851,15100797081),(1852,1008928926910234782),(1853,633901773896676369865131942062),(1854,4280113056093489905702),(1855,127557309071513),(1856,113262449524879),(1857,1310873),(1858,15101075609),(1859,114852565098911131373051949),(1860,9445872506202622533789),(1861,1139534415078768836),(1862,124809670992077),(1863,1468229559052197894),(1864,12617982821817683009561),(1865,309521886338924840860489351197),(1866,1031423832416788613),(1867,117108257218696),(1868,851275448470241416),(1869,135252883685551),(1870,262472003526792244406432153644),(1871,14295670937),(1872,633901773896676373163666931885),(1873,118208238657671),(1874,42540427933790804778689814218281549996),(1875,1585320401457225760),(1876,12986944724889503997969),(1877,127555161325721),(1878,9445602264933595340953),(1879,1044940128655818916),(1880,1581231),(1881,125908511531156),(1882,9335178535359059173437),(1883,152464114477142015958780054190553332850734),(1884,12987016787982039621649),(1885,127555161096327),(1886,1044934631164846246),(1887,846776246755074181),(1888,1720497661390233703),(1889,14093875484396838723671),(1890,896324638145159302),(1891,125907034923189),(1892,127555161235591),(1893,2251602512182125906907287949582373),(1894,262463237744553761983627837444),(1895,1031445275242807444),(1896,32154285007306824286073148460228420721737407512608),(1897,135255904018661),(1898,1108013067185963143),(1899,1044931882184147077),(1900,83572077821968),(1901,596758434119235748101247860910),(1902,117108727062681),(1903,626471413061316077541223923869),(1904,73753035317191154398240964),(1905,139105067155628),(1906,8892402627796626940069),(1907,1008926177124515936),(1908,9445872508952140120269),(1909,262470492037476332790507159556),(1910,9335047910074916995096),(1911,604171565363247490315808981016),(1912,23690281043),(1913,14899929235),(1914,5071206586985648889196275609280536),(1915,5192923329947888899567644306800796),(1916,8523188486857896902680),(1917,127555161342085),(1918,130857387319462),(1919,8744747577974843482260),(1920,71939720388259052397215916),(1921,1728702),(1922,13909394532861196697679),(1923,1044962122311327879),(1924,120960574496901),(1925,990909029970133125),(1926,1540278906819698713),(1927,35062686128487476121280529),(1928,15772475590),(1929,1153060608599883957),(1930,115465033855101944296251471),(1931,262474119257666047147430658054),(1932,13577312602189103489072),(1933,15973802213),(1934,1819512527936544812),(1935,7047219243291584946229),(1936,1153027619291398303),(1937,9335178530961617551548),(1939,1058445429308203111),(1940,135252682358823),(1943,35063018201412598159900689),(1944,1720443784716410942),(1946,1612398075589746789),(1947,107598678058756990325727277),(1948,1139534415213011140),(1949,1139534415213011077),(1950,15772057665),(1951,1925351),(1952,1058473470075936871),(1953,13873050550946847588417),(1954,31435539712245216116482073),(1955,1044934630493593733),(1956,1044949476048052369),(1957,8670676863907626270852),(1958,14020088509751603454037),(1959,135802303979684),(1960,8276094665860639745236720700375072),(1961,15089828501747556081668),(1962,14020088509751603191861),(1963,15771418695),(1964,1720443784716410974),(1965,4612154446121257312288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691014,get4 s2691014 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691014 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c2c281ab10fd 0x293a58cc96d08be 0x25b40d28bd306f2 0x2c6658c86809697) (w 0x190c5ba868d0b99 0x3cfc0fc897f1a23 0x2a244b6854b05c2 0x3d5c5684e139366)) (q (w 0x384c1a4899b1b6a 0x26cc4d1896d0a96 0x182c2fe8b189c27 0x384c4c381a50c12) (w 0x1fdc41c896d0a96 0x2cfc4a94b199086 0x724588887e9e4b 0x3cae4b683870316))) (q (q (w 0x2c4422f802510fd 0x22f45b181910b0a 0xe54395833905c2 0x8f43308f2b071a) (w 0x15dc0d284110816 0x262a795c8d912da 0x19fa796c6830e4a 0x36d44c385fd0e4a)) (q (w 0x2b441e48f1112fe 0x1fba788c99b1316 0x6cc43f8b111c26 0x15c41c3853f0316) (w 0x130420a84110aee 0x3cce1a4896d0a96 0x1b043708e131071 0x1af4502800a9c27)))) (q (q (q (w 0x1c2c370833f0a6e 0x247c3988b191e26 0x90430782b51342 0x182420a840b0486) (w 0x1b4c3308577070e 0x152c7998bd31316 0x384e709890912da 0x247c10a8b191e85)) (q (w 0x20bc0da869905b6 0x12415a853f1322 0x15dc2b8838705c2 0x1054260841112da) (w 0x17f466e40498486 0x247c0da81871d02 0x182c024890905da 0x15dc2b881a50c12))) (q (q (w 0x25b426084150822 0x1261c38e13130e 0x1af47a185f912ed 0x2c6448486e10da6) (w 0x2f4c48f898b05da 0x152c024834906ba 0x126709898712da 0x1b6445e87f71e49)) (q (w 0x29540c581c11086 0x227c1bc8b4b0dc2 0xe1c4d0898b0d76 0x2ea1bcc96d0a96) (w 0x20bc3cf8a6b0286 0x1a9c4c5820316d2 0xd3c4c88bd305c2 0xad41bc891f06ca))))) (q (q (q (q (w 0xe1c20a82430482 0x12446c896d0a96 0x1242a58f2a8483 0x210c3fb82ed123e) (w 0x24244b686c10dc2 0x3b744a940498482 0xd1c4c58bc30a0a 0xe541c687250612)) (q (w 0xe1c0d28243047a 0x2424176891f12da 0xd1e02489870482 0x22f422f8a831e59) (w 0xd1c0c581c10b0a 0x18243058049130e 0x247c2a58387034a 0x1fdc41d89a505da))) (q (q (w 0x242436086e11086 0x3c42024c96d0482 0x26cc02483491e3e 0x1b8448f88391346) (w 0x90448486c105da 0x152c0d286090c16 0x9dc2e6404992da 0x31dc3cf424184e6)) (q (w 0x22f443f804500be 0x6ac10e811d11b2 0xe1c0c581990346 0x29ac4c5421d92da) (w 0x160459f8505117a 0x20bc37088430fee 0x254c173821d11d6 0x20a44b689e7056a)))) (q (q (q (w 0x1244b086df070e 0x9ce0768122843b 0x87648f821d1e79 0x1244b0834919e1) (w 0x2f47038386868f 0x25dc1e487bc86f3 0x14fe11585fb09aa 0x2a241bc82cf03ba)) (q (w 0x1b8442288390e92 0x7e478186c1034a 0x28ec03282e5055e 0x8144bf86df0406) (w 0xd24024896105c2 0xabe1a38909070e 0xd1e0248cf112c1 0x8744d08bd31315))) (q (q (w 0x50c63a4571855e 0x19c0da81c10f3e 0x90c091812100b6 0x22f2121c387082a) (w 0xe1c0c581c1167e 0x19429f479f92da 0x80c1028a3b12fe 0x6941708f0303f2)) (q (w 0x1b7c41c8a89070e 0x4943cf89528a7f 0x15cc1c380710fa6 0x104429f87d386ba) (w 0x1fdc4b68577082a 0xb3c0ee86df1086 0x21143a486c106f2 0x258441c89b3151e)))))) (q (q (q (q (q (w 0x15c448482af0092 0x242436086e1043a 0x20a437042af8ae2 0x378a1bcc04912c2) (w 0xe1c07780e717a6 0xd1c1a482af0612 0x258410e8243043a 0x3c8c4c542438092)) (q (w 0x183c45e85370636 0x15dc30484150816 0x15ca1a3c30912da 0x10446ad82e106ba) (w 0x102e4b68577082a 0xe3229fc7c3070d 0x210c3fb879f0fa6 0x105420886df0dc2))) (q (q (w 0x1244b08577034a 0x242436082af0612 0x90e4b6821d0486 0x102c101853f1c0d) (w 0x70476e42af870e 0x90c15789528817 0x87610e804912c2 0x90e1c380e51e95)) (q (w 0x381a157c2bd169d 0x247c79e838701ce 0xeac1ed83f48a7f 0x2f441784a700b2) (w 0x381c0248961070e 0x27a43fb858708be 0xe1c1bc883b1086 0x22f4283891f0346)))) (q (q (q (w 0x247c79e896d0a7e 0x14fe0da8e8286f3 0x25b410e855311b2 0x254a1bcc38706f2) (w 0x1244b083791ab6 0x25fa024c21d0a82 0x1242ef8c5d0e32 0x6947648242843b)) (q (w 0x1fe41c380490bbe 0x247c121c3870382 0x178c3834379843a 0x15c602485df17c6) (w 0x3c844c58725130d 0x1e7c4fe85e511b2 0x152c167897f1612 0xcc0fb834718ba))) (q (q (w 0x177c0d2823d03ba 0x141c35f84a10092 0x1fc43ea874901a2 0x22f44848b0313d2) (w 0x694755896d091a 0x8f61c380490bbe 0x62c0da823311b1 0x27a43f88387023a)) (q (w 0x123445e89091606 0xde42b8823d12da 0x1c410e891f12c2 0x15cc7794233870e) (w 0x27340198f270202 0x37fc703822b12fe 0x1054208860b00e2 0x25b42bb81a50c1a))))) (q (q (q (q (w 0x90c1c380490bbe 0x128410e891f0466 0x254c7a08706834b 0x12602485df034a) (w 0x13220d2c04101a9 0xf34264421d9e2e 0x1e12119cf530e7e 0x129211ec723067e)) (q (w 0x20c2121c3ad19b2 0xd1e30382350ee6 0x13141bcc44913f5 0x1fa428b43878ab6) (w 0x3a3c26244118f06 0x39cc3098410882b 0x2e8c3218ba90796 0x20ac41c89b31512))) (q (q (w 0x18141a345179082 0x15c630f86fa868f 0x166452d856b1929 0xccc70146099242) (w 0x183617d82b28c17 0x248c46e86dd1645 0xcc07d460f9306 0x3382383ccd119a6)) (q (w 0x71c393852b0b32 0x1ba637486fa8e33 0x2ce41cb872711a1 0x2dcc46e47738666) (w 0x6bc0e388d08f0b 0x1cb40998e508f3f 0x11dc23684831c02 0x25ea3e1c5970b2a)))) (q (q (q (w 0xde420147d399a2 0x1f56483839d09fa 0x2f4c17b827706a9 0x1f563ea8bc313f6) (w 0x1c6239ec73d0565 0x62420147198672 0x1fa62aa855b0dca 0xfca414c3150ae1)) (q (w 0x1a1a417c5f10906 0xe5a43fc6270bee 0xfca44fc3330e4e 0x293439886730ce2) (w 0x1b4c2bb84f51dea 0x228c2838885067e 0xc08646718a0a 0x1c65387a70eae))) (q (q (w 0x36d245ec4f70846 0x305246ccd11184a 0x33dc17249098092 0x91248fc6a30dc6) (w 0x124172835706b6 0x13fc2878eea92a7 0x72c435450f819e 0x11243344961836e)) (q (w 0x1d2c4c4496d887e 0x2f6452a49778c02 0x32724bfc3090692 0x1bac20149878dda) (w 0x262e390871f0892 0xf2c3218e730f4d 0x1bac22484109343 0xfca4f3c71f0e42))))))) (q (q (q (q (q (q (w 0x324fec4830bee 0x1c59f80cf0322 0x33444454a3b815e 0x183422487b694b7) (w 0x10043488a8f0e36 0x10fc0b985848c1b 0xbdc38f4a8f9316 0x2a3c6534b198dda)) (q (w 0x2882547c4010a06 0x13f43dd4b238386 0x17dc2de4b4b8a1a 0x341448b4b4f8c4e) (w 0x143c225817897b3 0x24620a5c14f0296 0x53e48b892113fa 0x129426280210349))) (q (q (w 0x20ec41c89e91346 0x123435f86e117da 0x10451d4179800e 0x210c4d187f7098a) (w 0x1afc3708bed1072 0x2c8a0bcc179091a 0x6dc45241a58a56 0x1c8c39289168897)) (q (w 0x1044213866e8a1f 0x2402213cf1909ba 0x13764b8891719a6 0x19be48087231215) (w 0x4824fec6ab0b71 0x17ac2dc4a3b836e 0xe2e010838a9647 0x912591c5a51645)))) (q (q (q (w 0x12455142458092 0xd7e024835e9547 0x2c3a427c049109d 0x1243c44b0f8092) (w 0x2bde0248af68f13 0x2b7219dc0490675 0x12442d4add8092 0xcd6024833490b7)) (q (w 0x2e92586c0491619 0x1245744ba58092 0x29660248a5895d3 0x30fa5f1c0491871) (w 0x1245704c158092 0x2bee0248afa95c3 0x317a009c0490025 0x12412d4c258092))) (q (q (w 0xa8602482a084b7 0x6200bc049002d 0x1245e040198092 0x2d9e0248b669783) (w 0x368a5dcc0491771 0x1245d34c398092 0x30fe0248d06974f 0x379a62ec0491ba5)) (q (w 0x12473d4c5f8092 0x285e0248a16993b 0x346266cc0491cd5 0x1240b34cdd8092) (w 0x33860248e2e82cf 0x3b7a663c049198d 0x1247804cf78092 0x2c760248b1c9a0b))))) (q (q (q (q (w 0x32024c0491dc5 0xb52683c007015e 0x6f44434d1990b6 0x22d26d1c9db112e) (w 0x22d26e9c1c1039a 0x1ca45744b27964e 0x2a1a6f1c8bf15d3 0xa2c1c64de78a0a)) (q (w 0x380600988469bff 0x2ca65c48b290e05 0x322218fcf37063d 0x1cdc3c946f78dee) (w 0xeb411984028f27 0x12a42528cb9017e 0x322635f848d1aca 0x32e649081af117d))) (q (q (w 0x286a594c9a51651 0x20ea6b2c331038e 0x2ca630986e11652 0x1ca41538bfb17c5) (w 0x1c42fe8e6897f7 0x22d40de88a49c07 0x7f442d4e138f3e 0x6400b8e009c5f)) (q (w 0x7a431585ba9c03 0x17e41114e518bf2 0x7a431585bc9cd7 0x285c1c64e7b8bf2) (w 0xc9c50b4e8186be 0x283e0da8a0e9d57 0x338476ec1e90455 0x3b1c3788ea49dbf)))) (q (q (q (w 0xa542d18a1704b6 0x1b4c199889f1436 0xe441ab8a168b47 0x285c630489f872e) (w 0x318644f8327182a 0x2312752c1ef044d 0x3822771c887019a 0x121c055403f807e)) (q (w 0x1c0e18887029deb 0x1fe2726c5ef1c99 0x1ef44c14f018386 0x1c44a14f1183f2) (w 0x3c4e2d085b29287 0x3c6645080cd1215 0x2c4c44280d11115 0x1e403d863a9e3f))) (q (q (w 0x22d2791c16d0e26 0x21a2225ca810896 0x3772540c1ad0366 0x17f41144f258bfa) (w 0x39441b4f278552 0xa7c1224f2b81b2 0x17f41128f2d852e 0x283c0d688c6844b)) (q (w 0x248c52287e49e67 0x71c4634f3d91ba 0x70c4554f3f8362 0x7b458b4f41839a) (w 0x7944a94f438dae 0x9127a5c2d51376 0x38227abc36306c2 0xce444f4f5d8b42)))))) (q (q (q (q (q (w 0x3aac7904f5f838e 0x11b414280989d57 0x3c8a04cc3f5009a 0xb6416a86af03da) (w 0x5e27b0c6d3067e 0x5e66f38f5b1e8a 0x17d41d78ad91235 0x341a7a2c48d13da)) (q (w 0x17f41fb4f5b81a6 0xeac1e480711ec7 0x62c3fc4f6588be 0x2f43fb85811ecf) (w 0x1afc3708a871086 0x3dae2908c949ed3 0x2b827b6c641139d 0x3ba4386868704fa))) (q (q (w 0x3dbe369862d08f2 0xfdc0d5848710dd 0x7fc049804c9ee3 0x37c07888328127) (w 0x1b9c3dc4f73910a 0x21ec49e88489eeb 0x3dde02c806b00ca 0x19402c812f108d)) (q (w 0x240a0b3c11d02ce 0x17f43424f798bf6 0x12241fe4f7b8906 0x3dfe15e8de49efb) (w 0xfe27c0c3570489 0x8661c685c30432 0x3da22e1c0c9107d 0xebc7754f838a0a)))) (q (q (q (w 0x3e1e15a8de49f0b 0x22f42fd8dbb1b7d 0x379435989269b77 0x5e27c4c5f51b7f) (w 0x228a0bcc54b0a0a 0x100a7c5c88d14b6 0x320c7538f53087e 0x152c08880cb0b0a)) (q (w 0x5e47c54111873a 0x152c5f680bd0222 0x268c56888430fee 0x123435f86e11072) (w 0x2b64668860e82f3 0x333c6fe87d3075e 0x29ac4554ad9891a 0x41c56c8f8d9246))) (q (q (w 0x18442d84ad99f16 0x327c67b85a103ba 0x226c44c86d319a6 0x3d0c7c388a3110a) (w 0xc2c4bd4f8f999e 0xfd2185c48d0c1e 0x18ec216857f043e 0x327c51e87130e4a)) (q (w 0x41c18586d319a6 0xad47a1891f1f1e 0x26745f684a1199e 0x20e44d989a31076) (w 0x87e1d586bf0dc2 0x37c1fc805d0fc5 0x248c4558f451602 0x20e44d1821f111a))))) (q (q (q (q (w 0x2b641d586bf0dc2 0x2b4402083c9073a 0x152c5f688391346 0x13d425584231bce) (w 0x5e4254850709ee 0x1b8441d89e9091a 0x8645b9421f8d7e 0xce4462835d035e)) (q (w 0x222c48688a9020e 0x152c5f6821f11ee 0x20e44d18ad10792 0x141c25583ab1bce) (w 0x27a424681790952 0x5e635f86e11076 0x79404186af143d 0xb540b682d91ec2))) (q (q (w 0x2fba10cc9930da6 0x23ec5ad83090946 0x2fec44c88a10c26 0x225c4438da3093e) (w 0x249a10fc0bd0d7e 0x287e40f830b8bea 0x2b6615a83311e95 0xd745f7c2051b25)) (q (w 0x2b646f3c8a51172 0xe743f48233056a 0x2f441c89a3091a 0x87c2e180cb017e) (w 0x27a4372899d134a 0x5e435f86e11076 0x3d4c3f44f458aba 0x127c5f94f4b8d7e)))) (q (q (q (w 0x3d142648f4b13e6 0x5e4246821f0196 0x267437286f50aba 0x20e44d1883b134a) (w 0x87e05e86bf0dc2 0x8cc4f9cf871235 0x22343f480bf0196 0x20ec246821f121e)) (q (w 0x1afc37088391346 0x2ce410882e2843f 0xcc47b982d51376 0x221415a8a4506ba) (w 0xad44a94f45910e 0x3d8616a89bb03ca 0x168479882f7063d 0x379c45b88fb063f))) (q (q (w 0x2ba415a849f1802 0x384c37286f5116a 0x26cc4d2899d15b2 0xe6c3db87971072) (w 0x156c4f4848d0956 0x1b94370883b0312 0x307c2ae85550d7e 0x145c5f7881e95b3)) (q (w 0x1f0414582a70fda 0xad4522835d1672 0x3d2c10e4f8f9e86 0xec46d88fb063e) (w 0x234c4658ae9075e 0x3c47a18f8f11a2 0x2674246833101be 0x20e44d989a3134a)))))))) (q (q (q (q (q (q (q (w 0x156c1cd87b70f2e 0x1b94370883b0312 0x157470985550d7e 0x22dc1458516843b) (w 0x2dca18fcf431672 0xc7c42d851783fa 0x2ba415a8c011bce 0x2b6410e88b5114a)) (q (w 0x1b940c486f51e8a 0x1234255839b0952 0x1afc370883b13d2 0x307c2ae81791c26) (w 0x4c4740421d843e 0x4c46098244863f 0xb544dd816903ca 0x246c15882328f2f))) (q (q (w 0x223c37b861f1d3a 0xc2459586fb04d6 0x127c48c83af0f2e 0x268c37286bf091a) (w 0x157446384f50736 0x3d3a158c2b51156 0x2cac122879783ca 0xb9c170836306c2)) (q (w 0x37c07887e30406 0x22ac79f82b50562 0x87448b888d118e 0x12a460f839b0fd2) (w 0x5e4246821f0956 0x6244d289e90aba 0x1b8441c86e51076 0xc7c0b4421d8d7e)))) (q (q (q (w 0xac61c6829d043f 0x60a28bc5170669 0x223e1c6829d063e 0x170c454835d0a2e) (w 0x23dc44588c5037a 0x15040bc821d1202 0x1b8441d89e90aba 0xa94041421d8d7e)) (q (w 0x87c0b2838d086e 0x2eca041c31f06be 0x150404188d10e32 0x22d46c188c0843f) (w 0xb540f281eb043e 0x87e6678e131bfa 0x225c4518da31b05 0x87e05e821f0192))) (q (q (w 0x3cfc357823d0431 0x182c5ec88ab05b2 0x223449180c90da6 0x86605e821f122e) (w 0x228c10fc7270b45 0x33444b84437912e 0x2b0c0fe87848a2f 0x1c667b083330b47)) (q (w 0x2dcc18381fd0489 0x36847bd478586be 0xb4c561c2a70bfa 0x1c9c4748abd0b1e) (w 0x254c024878511a2 0x1c1c7a180b51f0e 0x130425082b5193e 0x1c1e4e483330f3e))))) (q (q (q (q (w 0x20dc50b80b51411 0xad43b9833303d6 0x25c426e8a4506ba 0x2dc4794477391a2) (w 0x2b432180fb10da 0x1324028873f1e2e 0x51c0cd8f530232 0x339421383af0806)) (q (w 0x268c544882b0956 0x2104441875913d2 0xa94422883b1072 0x2ce43708a870516) (w 0x23744bd898d06ba 0x128410f8ae9128a 0x15542ae86bf091a 0x3d0c15a84370ab6))) (q (q (w 0x1c1c3b9821f0b46 0x87426082190e32 0xb820cdc1790aba 0x2b84213c1fd06c6) (w 0x168e3698a55086f 0x1cfc3f080511719 0xebc2018f530466 0x246c2d08a5d075a)) (q (w 0x77407d80ad1f0e 0x3d0c58b8b2f1232 0x155435f848d0942 0x243c44682b50ab6) (w 0x6c40dd8871086e 0x231c2d186d30316 0x2d40c140518aba 0x7947ab8a430fc6)))) (q (q (q (w 0x1e7e15a8b17165e 0x1f865708f5714d9 0x168c02884370f3d 0x245c49188c70da6) (w 0x5e426082190336 0x14610e855d0a82 0x1c9c0de8eab113d 0x23dc48688c50337)) (q (w 0x15740bc80511202 0x216c4dd4051843a 0x2f4170899103fa 0x230210ccbd30692) (w 0x41c5f6421d99a2 0x2f47c587190f3f 0x75210cc0510432 0xbec37b88310b92))) (q (q (w 0x26cc38d8b190dd2 0x172478b41d58dca 0xd54085860d1062 0x1e7413b80410d7e) (w 0x1c6c224839b0f6e 0x12344d184c51366 0xe6c22487b703aa 0x26cc25584c50e36)) (q (w 0x13f44f489a51346 0x2fb441d88390a1a 0x1b945e986e1150e 0x3442374c6bf091a) (w 0x26cc3078b7303f2 0x237437088391512 0x1dcc574821f131a 0x5e435f87190e0e)))))) (q (q (q (q (q (w 0x183e02882190dd2 0x168427a86110fa1 0x12444d88e90e1a 0x3d0c0ee88991f0e) (w 0xccc3938cd3193e 0x1e7c44b88a30da6 0x5e435f848d0c1e 0x86602882190dd2)) (q (w 0x26ea307cf851131 0xb844c881fd1656 0x3247c68bd30692 0xc1c12246f7817a) (w 0x1f8c0fe80b50e0f 0x3d5c0248a4305c2 0xad458b8b2f03ca 0x10dc3e8c5a30da6))) (q (q (w 0x25143cf88c6928b 0x223437b86e91246 0x1f5210cc0510432 0x26cc39c84c50f36) (w 0x41c7a981891346 0x2fb441d88390212 0x1afc24686e50dc2 0x1c9c7af46f791f2)) (q (w 0x32c37b890d0f37 0x222c47b8f1f017e 0x66c5e688c48def 0x222c37b86e9121a) (w 0x14410c890111ee 0x184c6f1405182f2 0x2f1c37d88b5116e 0x127c7b083090662)))) (q (q (q (w 0x1b942a5855d13b6 0x1afc370883b134a 0x8663948d6482f3 0x157405e81790e31) (w 0x6c52288a48def 0x5e407380db01d6 0x5e637b855d183e 0x1bde0bc855d0e31)) (q (w 0x1c663b9821f1e79 0x3b1c2fd8a170455 0x3ac38c477383da 0x276c0bc86f701b6) (w 0x5e62ae854b00a2 0x157448b8e77118d 0x5e602881790a96 0xb841c682170239))) (q (q (w 0x13d40b3421786ba 0xc245e38bc31152 0x231447b8541042e 0x152c0288a730aba) (w 0xa741af416782f2 0x1c6675683970def 0xcdc1938a1717c5 0x211a3cfc7270e32)) (q (w 0x39406c87d5948a 0x59c05e8c1f1152 0x23dc462879f121a 0x15740bc890114e6) (w 0x8720b3c0510a96 0x7047b48f830a0e 0x2f4c4bf8bc682f3 0x7340bc8dd30a2e))))) (q (q (q (q (w 0x8761018ab682f3 0x6c3fb8b11117e 0x1b84283884310d2 0x7240c586bf1ed2) (w 0xd6c7c045178382 0x25fe64f8a430f3f 0x1ba428b883712e2 0x2f406d80eb0236)) (q (w 0x59c02881cd02f2 0x3ac4bf801a82f3 0x39743fc88c101b6 0x145e7b48f830a0e) (w 0x272602881790241 0x25c428b897f106d 0x36443f245178a2e 0x3ac3748517043e))) (q (q (w 0x5e44e480bd01b6 0x3da20bcc16700a2 0xf2404c45178a0e 0x131452182030756) (w 0x20e44f489a30956 0x1afc24686e11076 0x145c48b81b70396 0x3ac08d88ab0fc6)) (q (w 0x381c05e80e701b6 0x3a0c0bc816700a2 0x145c454411b80a2 0x5e647b8a730382) (w 0x46c02881670ff2 0x8a42fc81f692ff 0x36d448249c98442 0x290c7c4890b0692)))) (q (q (q (w 0x211c56883c91872 0x39406c89a31366 0x145c37088a91072 0x23dc35f848d1202) (w 0x1ba4486805102f2 0x46c0b3897f017a 0x28263938c608a2f 0x2f4374890d0a2e)) (q (w 0x46c47b817912fe 0x3582028c05102ce 0xb6c19d8f570d32 0xad40f5899305d2) (w 0x295459887e08237 0xbc444b41678da6 0x145e2a5805102f3 0x1ba605f80cb0e7d))) (q (q (w 0x16ac41880b10565 0x128c3d38cb10e96 0x1edc37286bf0042 0x20cc08d88848567) (w 0x1f861d48a1e8b57 0x2fd408d830b1171 0x32c11987e103d6 0x129428885ab017e)) (q (w 0x268c35f848d0566 0xf241ce855b0aaa 0x16bc00f8d628237 0x226444d85a10b66) (w 0x5a4140833a8467 0x46c45c812f0362 0x8cc374803b079a 0xacc25284f50a22))))))) (q (q (q (q (q (q (w 0x26744f48839091a 0x156c2aa8541134a 0x1da437281890a2e 0x1b8441d839d0fd2) (w 0x3e1c24f86bf00a2 0x16ac4dd8a2e8237 0x1cfc14080ad0676 0x226c1d781b1079a)) (q (w 0xad41ce8899110a 0x307c1788f87093e 0x15044f4811b0956 0x13241ce87e90a2e) (w 0x20ec24688391346 0x46e35f80510dc2 0x46c44382f100a1 0x59c451411b8aba))) (q (q (w 0x29ac45c4167856a 0x22da185cf871306 0x221a2d5c97b14d6 0x25fe178816782ce) (w 0x46e2ae80510236 0x1fa415987690465 0x267441c848d000e 0x6242ad8555134a)) (q (w 0x1afc02886e11076 0x6c43e142338dca 0x3d2c45688c91c7a 0xd9c11985c30196) (w 0x144370883b13d2 0x145c2ae85410d7e 0x8ce08d8f87093e 0x226444d88891eb9)))) (q (q (q (w 0xb540988a048567 0x6c4140833b02d2 0xebc24f88b711a6 0x1fa43b882b31e96) (w 0x12ac60f84f50736 0x27a42468233150e 0x1b8441c8a891076 0x145c2ae85410d7e)) (q (w 0x46c7c3849f0986 0x46e2ae805112fe 0x16944508ca31135 0x7b42fd85bf169e) (w 0xeb420d84251132 0xeac010873f0806 0xcec3cb41698da6 0x6c41408f5705ce))) (q (q (w 0x221415a8a430406 0xbc444b88871ee6 0x15742a58541183e 0x2eb44364233817a) (w 0x9ac0fe81fb044a 0x9c597832b15c2 0x1cfc05680fb03d6 0x1e9c36982b507a2)) (q (w 0x1ec43db876f0806 0x3d0a135c39b0f02 0xebc44c83ad886e 0x3e241e6889a886f) (w 0xf242ad855504d6 0x268c24684a10992 0x157444384371512 0x37941d682b28a2f))))) (q (q (q (q (w 0x228c15a85170986 0x1dbc2ae8a89110e 0xe6c2ad85550f6e 0x8cc208814705e2) (w 0x2a1c211854b1072 0x12ac1cd855b0aaa 0x20ec4f4848d017a 0x14408d86bf0dc2)) (q (w 0x8ce325871c8237 0xb82159c44b0ff1 0x381c08d43ad9eae 0x112c6c8801a8987) (w 0x7947ab4517983e 0x1da65708a43162e 0x1dbe570827b0441 0x1da23cbce7712e1))) (q (q (w 0x39dc41b47698da6 0x290c1b187688f87 0x18921b1c7970f86 0xddc5d48ba30626) (w 0x26414888d50792 0x258446d83491f0e 0x290c101818b0396 0x232c0388d911c06)) (q (w 0x1044312c36311a2 0x108c3db88190a2e 0x3ac54384ab0756 0x130c05e80e701b6) (w 0x27a442287a1091a 0x20ac41c8a891076 0x1afc02886e11082 0x156c2aa855d0a96)))) (q (q (q (w 0x46e08d810f000e 0x1e32261c44b1d05 0x4341a687551696 0x20ec62386e517a6) (w 0x1041ce89b319aa 0x20e44d1848d098a 0x145e5f686bf0dc2 0x3b443aacf3706ed)) (q (w 0x1684390864f172a 0x1c5c0fd8c168ed3 0x36d43b44717869a 0x2cc2d086970e2e) (w 0x108c4ce810d117a 0xf2c3bf410d89ee 0x18941b1881711aa 0x144427f839d1f0e))) (q (q (w 0x2a2442287a10986 0x1b84420882b1072 0x17ec76443638d7e 0x2202312c967106e) (w 0xf2409281cb1286 0xa2c14786251eee 0x36d45ca831306ee 0x63c39f8f17075e)) (q (w 0x1c844f3898b0892 0x2d7c1a7810b0dd6 0x21143d08363188e 0x1041ce89b319aa) (w 0x20e44d1848d098a 0xeac5f686bf0dc2 0x19cc7b1428f8846 0x2b8464e88bf0e26)))))) (q (q (q (q (q (w 0x247c1a482851b6a 0x1b4c5218a4b1172 0x6c0388f89056a 0xa3c6f98f831182) (w 0x2a1c25584f50756 0x2f407380db01d6 0x26cc41d89e91c0e 0x13141e488430fee)) (q (w 0x20e44d1848d0236 0xa1635f80510dc2 0x13f420180cb1ea5 0xe7437281890a2e) (w 0x129441c89a3098a 0x27a424684ab015e 0x2fb435f86e11076 0xa3e7c3889a8197))) (q (q (w 0x26cc4fd84490195 0x20e44d1848d098a 0x25fa065c6bf0dc2 0x27a424684ab017a) (w 0xd8e35f86e11076 0x26744f485a10485 0x226c44c89e70a2f 0xd8c178834f0296)) (q (w 0x21143af849f1f0e 0x1314020839d1366 0x129414288391346 0x123425580af017a) (w 0x1afc370883b13d2 0x14408d80cb17da 0x221453588a28297 0x32c0a58df30222)))) (q (q (q (w 0x20ec4f484ab017a 0x13145f688430fee 0x20e44d1848d0236 0xa1435f80510dc2) (w 0x2bc251878c8197 0x1a5c059860c8223 0x2a1c27e8f170b92 0x6241a684490222)) (q (w 0x20ec3728bd313f6 0x1041ce89b319aa 0x20e44d1848d098a 0x1445f686bf0dc2) (w 0x16845df8c888223 0x127c18585ab0796 0x20ec4f486bf091a 0x341c06488391346))) (q (q (w 0x5a20a5c0bd0082 0x228c14786eb0796 0x20e44d982f116be 0x1afc37088411056) (w 0x128c0a54169873a 0x131402081690042 0x2fb405789a3091a 0x1cf435f86e11072)) (q (w 0x26cc66a80af0042 0x12342628041073a 0x1afc37088391346 0x444142805117da) (w 0x221a0a5c11b0196 0x5a617888a3086e 0x1041ce82f10019 0x20e44d1848d098a))))) (q (q (q (q (w 0xc2c14281688617 0x1b8408d8bed0222 0x5a606580510d7e 0xf2c5ba86eb0821) (w 0x1c8c6c588988617 0x36d439f88a1075e 0x228c14786e31316 0xbc45af834f112e)) (q (w 0x1041ce89b302d2 0x20e44d1848d098a 0xa145f686bf0dc2 0x108c27a811b0222) (w 0x32c028814b150e 0x8f4375826a82d3 0x24bc2d088a10d2e 0x8f615a891f0da6))) (q (q (w 0x226445081ed169d 0x59c1e5823d1342 0x2cc44b88a3051e 0x5a400181050216) (w 0x26cc544883b0942 0x12342628041073a 0x1afc37088391346 0x4441d5828517da)) (q (w 0x52c54384230236 0x247c33840038196 0xf244d98367056a 0x20e44d1848d098a) (w 0xc17886bf0dc2 0x32c1d5814b150e 0xe028811b050a 0x3b4a059c2f11115)))) (q (q (q (w 0x32e36e8e0f1722 0x23142a58e771201 0x14405980030aba 0x76c25541058006) (w 0x1234370883b13d2 0x15ac700411b8d7e 0x46c059414b8aca 0x2c1a0b3c0510006)) (q (w 0xfd44978e7308be 0x23e44a1890b159a 0x5a67c4890500e2 0x42c2fe8f710219) (w 0xebc497873f1216 0x1fdc42287a11076 0x43c0208cd51086 0x329c3ab877100e2))) (q (q (w 0x44421181691202 0x26cc420882b0756 0x3e2448283cb1512 0x2a1c47c8bed0792) (w 0x268c24684c503b6 0x59c35f86e11072 0x4360288003020a 0x24040868dbb1205)) (q (w 0x76c543842302d2 0x1c47c489050796 0x1fdc4d98a89021e 0xf24420882b1086) (w 0x4441d58bed0082 0x20e44d1848d098a 0xc35f80510dc2 0xc059810502ce))))))))) (q (q (q (q (q (q (q (q (w 0x276c61c400380a2 0x14648b897112de 0x41605e80d10565 0x12340828aa70955) (w 0x15742a580030d7e 0x4461768002821b 0xac40b3ca6d0669 0x6c4088888d06ba)) (q (w 0x2f40668f1f1dc6 0x1b8441d89e90956 0xc16086bf091a 0x5a627a810d0aba) (w 0x8f6451819b1119 0x39c2135c2ef112d 0x1234086826b02d2 0x4362a580030d7e))) (q (q (w 0x2ab20b4c729174d 0x223a142c35d0e52 0x290a158c35d066a 0x1c8c49142b38692) (w 0x144426143638e52 0x231a21bc55d0a96 0x10dc46e8e3705da 0x150400184f51cee)) (q (w 0x41454344378aba 0x152c0018437020b 0xbb448b44378aba 0x1fe47958a450947) (w 0x27a4620844b116a 0x1afc24686e11076 0x157421b88d10006 0x741d9444b8a96)))) (q (q (q (w 0x25a441b864310da 0x60c0fc8205016a 0x14448b835d16e6 0x1b8441c8a8905da) (w 0xe6c3bf87a50d7e 0x51c46887f91aa2 0xece00182c10942 0x10441d981b50945)) (q (w 0x15542a080030846 0x1574468839b0ab6 0x10dc22581050a96 0x4342ae854b0006) (w 0x4361778002820b 0x22321d9c2ef1065 0xa0614088850562 0xa02158c64b0cd5))) (q (q (w 0x27a4620854105de 0x1b8441d82ed091a 0xa0600181050d7e 0xa040de81b11155) (w 0xbb424689e91882 0x1afc00186e11076 0xa0417788868503 0x9ac00181050aba)) (q (w 0xa0600181050a96 0x221a21bc23d112d 0x4440868897047a 0xa04082855d0a96) (w 0x34c39c8b4a820b 0x43625584a50186 0x286a11ecdd31d05 0x29b40e383350e52))))) (q (q (q (q (w 0x8f444b88851142 0x41c37d861f029e 0x1de41aa8f590632 0x1e640ea83d105da) (w 0x14143c087b70f5e 0x26941a484fd1696 0xf2462086e50312 0x112408683ab04ee)) (q (w 0x131402089b313f6 0x1afc45389e91346 0x34c766410d891a 0x12a47438b190186) (w 0x10413b810d1786 0x268c4d984c513f6 0x20ec41c89e9134a 0x2f4c37088a717da))) (q (q (w 0xc35f848d0dca 0x1e6c4c1410d820a 0x53e10288b91236 0x24820c4c5f31b7d) (w 0xbb444641d59286 0x3c7c451879b047b 0x20ec4f484ab019a 0xb0435f848d0dc2)) (q (w 0xa0608d810d0006 0x3c7c451879b1119 0x2a3a1e8c2c1019a 0x34c020800d0e7e) (w 0x12ac26280cd0186 0x27a44d189b30fee 0x2fb441d88391086 0x1afc24686e1114e)))) (q (q (q (w 0x9aa225c1050006 0xc08d844b0502 0x246c49789ec8237 0x250c7c483f91242) (w 0xbb474181cd00e2 0x2a244d984c50792 0x123437088391346 0xeac08280030d7e)) (q (w 0x1e6c45f42818236 0x1b3c4fe444b9872 0x128e6c585f90c4e 0x3ba2261ce031241) (w 0x325457b881304fa 0x16642b2856b0c12 0xd8c79f85fd118e 0x223449088ab020e))) (q (q (w 0xd8c5d345999246 0x23044c681071e7e 0x41c44243639146 0xd8c225879b1c26) (w 0x22321b1c5770b32 0x1666001844b85de 0x192c3768247095d 0x1c8438f898b048a)) (q (w 0xb841a4835706b6 0xd8c185814f0b32 0x15dc211839b09ea 0x268c26289b317da) (w 0x123435f86e11072 0x189c1e5860e829f 0x221c6ee889b0216 0x1c9c15381890bfa)))))) (q (q (q (q (q (w 0xe6c45188a1086e 0xbbc02083c90aee 0xc2e24684c50896 0x8141aa81071135) (w 0xd2411b82e10f32 0x1c84138824d0dda 0x11244b6866d0e36 0xc2c46c8f17087e)) (q (w 0x104088814f09fe 0x2a244d9882b098a 0x2fb441c88411346 0xc35f848d0dc2) (w 0x108c1cd810d020a 0x226a088c2810236 0x53e0fc820510da 0x9c677d81f70445))) (q (q (w 0x3bec140ca651f11 0x22e40e08c388617 0x3e2448d89831302 0x3b241b08a5886c7) (w 0x104c4638a431a5e 0x325407280d9032e 0x11bc23c87f910e2 0x16141fb818b090e)) (q (w 0x24844558f650bfa 0x1c41e483ab122e 0x230406c87e486c3 0x62c3fc8c390066) (w 0x3b241fb845f0b0a 0x1c415385fd0456 0x9141238b94886f 0xd5c1ad89870e42)))) (q (q (q (w 0x291452188db0692 0x1fe407280d90fda 0x104421b88bf0382 0x374c61c896e8823) (w 0xd8420884f712e2 0xe6c1d583630796 0x7da1b0c3c90846 0x1cfc5598a25003a)) (q (w 0x7f4201865f182a 0xfdc11483cb08de 0x17f4038822b12d2 0x143c08582a70312) (w 0x25c4028891712de 0x12341b08b0309fe 0xe6c1d584f50582 0x14602083c90846))) (q (q (w 0x36439082b3103d 0x3c5c3fc844901ca 0x25a445c84f70382 0x42e1e48f891236) (w 0x42c5818f8912d1 0x104176805111b2 0x26cc3fb84c50792 0x210c4f489a31512)) (q (w 0x1b845f6883b1072 0x41400186bf091a 0x46c211839b021a 0x1c941c740518222) (w 0x30544b7810b854e 0xd744b48a6d11b2 0x245c08388d11f12 0x1612159c89712e2))))) (q (q (q (q (w 0x189c2bf818b08be 0x228471a85fd1872 0x13d417788a3110a 0xf2415985070896) (w 0x2a244cb848d098a 0x1fdc08689b305da 0x1b8441c89a31086 0x14408884a10d7e)) (q (w 0x1caa1b0c003020a 0x29b41ca838d182a 0x19b40c583490516 0x10fc22485850e42) (w 0x19842cc88d91e2e 0xbb415984f706c2 0x2a24211839b021a 0x20ac42187f71366))) (q (q (w 0x131402083c91082 0x20e44d18997091a 0x14435f80030dc2 0x146082811b0222) (w 0x4460fd876b0f75 0x46e49081891235 0x12a2159c6bf154d 0x123435f82b303b6)) (q (w 0xbb41e841db80a2 0x3a3c46c846a8567 0x15f40cb843f0836 0x1f2415988970b02) (w 0x1040028f5b0f6a 0x26cc3fb84a5098a 0x210c4f489a31512 0x2fb4543883b1072)))) (q (q (q (w 0x43408286bf0dc2 0xc02882ef000e 0x37fa001c1db091a 0xebc39e40058692) (w 0x1efc4ba80ad0b5e 0x22ec18489931e86 0x181c30085110df6 0x241c49c8605046a)) (q (w 0x17347c3897c80a3 0x8c41a3876d03f6 0x2a2448386050c06 0x25d4707897c815b) (w 0x132466183c9079a 0x1d94000810903c6 0x268c1178347015a 0x66c178891c8003))) (q (q (w 0x2fc54380511312 0x39dc44e80010012 0xd244b588d71486 0x1c6c38e854b0aba) (w 0x26744d286971366 0x1234370883b1072 0x181430186070d7e 0x39c78040018006)) (q (w 0x39dc2ae88d680a3 0x2fe177889c815b 0x42a5896b015a 0x26cc301871b0006) (w 0x1afc30386e11072 0xa5419a40018006 0x2b644f8ba50007 0xc6c38041058382))))))) (q (q (q (q (q (q (w 0x175a086cc410a22 0x2e3c2ec41db9722 0x8c63fa866c845f 0x3bf417082871721) (w 0x8d61028f891bca 0xace23b83b907e9 0xad4598895315f5 0xd861298792868f)) (q (w 0x3a6c42d436384ee 0x37cc28389ea87a3 0x3a647a74411891a 0xb443b7443783ca) (w 0x16663218b9c8993 0xb8a2e4cb7b0ba1 0x1e7c53646099b8a 0xf4615a83d08c1b))) (q (q (w 0x3a0a307c7db188d 0x2c7c33f46258316 0x7a459a4671871e 0x1c064e088fa8ce7) (w 0x20a38bc06f1e4d 0x20e1988993146e 0x8a239cc6570bad 0x1a0a0ffc29703fe)) (q (w 0x2b8438482970cb2 0x1cf63918d8a8d07 0x16ea3abc6431755 0x9123b2c6270bf2) (w 0x2cd412247698c6a 0x250c2fe8a408edb 0x73410f476f80e2 0x1e362048574843f)))) (q (q (q (w 0x120c2c983c708ae 0x1e4e3918e031286 0x380c3c98529078d 0x23c45f8876c8f27) (w 0x89c115827915c2 0x7b403885fb04f3 0x1e5e0e2838c8edb 0x1e6e03280590fc9)) (q (w 0x1e96073833b05a9 0x10b42ce8e590b25 0x24cc38584050812 0x9e60f682788f6b) (w 0x912158ccb70561 0xb6416a82b703ca 0x277a3e1c33b056f 0x186430d47c98326))) (q (q (w 0x1f262a687c88c37 0x23da3edc68d1439 0x18ea3f4c8a90672 0x304c5704819880e) (w 0x223e0e380ac9113 0x2a8a341c4730d05 0x380c4a181cd0906 0x19402c83a8914f)) (q (w 0x24f42fc82790eca 0xedc2de48ad83da 0x138c29b48bd8c52 0x146c2948e0091e3) (w 0xff422783e4925f 0xf2c3ee493987f2 0xf545f547dd8ab6 0xefc2de49618452))))) (q (q (q (q (w 0x16fa4b6c5fb03de 0xefc4bfc6990d4a 0x6ac235498b83de 0x26865c783a488d7) (w 0x364a4e0c1ad1445 0x22aa4edc205135a 0xc2452749e781b2 0xb3616685b093d7)) (q (w 0x2c82502c0bd1ecd 0x12343728be90cca 0x26cc3f8857d0a0a 0x123425487cb13d2) (w 0x161a50fc54b0a0a 0x380a51bc1a708ce 0x290624189431546 0x3c8220ac4150af9))) (q (q (w 0x11e43434a4f836a 0x2a1e0ef8a2c94bb 0x3baa547c4730cbd 0xb82551c3cd0796) (w 0x81478d80cb050e 0x2ace233866c955b 0x1c4c67b86ab0ce5 0xe047644ad98d9e)) (q (w 0x26cc46c4b1f9486 0x2341224b219512 0x2d2e1528b38966b 0x1c625afc5f5168d) (w 0x1d9238cc1b51d56 0x2dee367873d0d56 0x5325c6c34f1b69 0x17ec4c5414d82a2)))) (q (q (q (w 0x11cc23e8cc682a3 0x2dec49584a30dde 0x27f4385492b8e7a 0x27f63678633076e) (w 0xa9c317879f071d 0x8c40d58b10971f 0x16125cec4670522 0x3daa3fac6690fea)) (q (w 0x1bdc1c84ba78a66 0x2eae0de8d8c8def 0x2c0a5d6c27b04b5 0x1abc48f4bb394de) (w 0xe5419382a0923f 0x2efe1ae81b9184a 0x1c3a5e6c65514cd 0x21643904bd98dde))) (q (q (w 0x2f8e0da8d8c90b3 0xb7a427c79f109d 0x1f6a16fc1c101ce 0x1c8438f864b0c92) (w 0x39cc78b47db930e 0x15f42328f150cce 0x1044d189b30fe2 0x2d4c4eb87cb13d2)) (q (w 0x1b3424680d11606 0x16fa4ebc5070a96 0x3be25f6c3bf03ea 0x2fc615382051efe) (w 0x1e7c60fc295071d 0xaf46c94c898196 0x285c58e8ef90f3e 0x16943398c89064e)))))) (q (q (q (q (q (w 0x2fc445085e71132 0x2fc6000889b0bbe 0x2ee41db8e61198d 0x32262dd85b90dde) (w 0xdfc651c2bb1b25 0x227c1028229142e 0x2fc4653c0710bbe 0x285c1144cb18002)) (q (w 0x339658e8071198f 0x32c467bc337064e 0x32c65f880010bbe 0x2f8447086ab1911) (w 0x25a2644c6270d9e 0x4140e688b91612 0x1c6446a855d18c2 0x2fc65f8848d1962))) (q (q (w 0x1c845de84490715 0x10405789e91366 0x21346a587f10fde 0x12342a589df0b02) (w 0x2f466840af8d7e 0x2c74111438b9a96 0x3b1c0f68673142e 0x6441c544498b4a)) (q (w 0x123446d88bf0a0e 0x1f4e05e87d28717 0x22dc28381911a96 0x152c1c585e711a6) (w 0xe2e35f86f5091a 0x6441538d1f015d 0x25a446a838b0a0e 0x22e410f87190eda)))) (q (q (q (w 0x226c48282df0666 0x2fc400080071962 0xefc0f78e4c815f 0x2bc392823485bf) (w 0x2ef606c87f88717 0x2ef458f83a51c1d 0x2fc60e086cf05be 0x2c7c5de8a23103d)) (q (w 0x24144eb88b90382 0x25a403889730ee6 0x1c44d8981189e 0x1c94000838b0bbe) (w 0x2272057c0af0e4e 0x2bc000897d194e 0x2c0c5f888ba8717 0x217422489e9120e))) (q (q (w 0x179c2a5840112ea 0x1c94393898512d6 0x25f444e848d0716 0x33dc05780010bbe) (w 0x42ef897d113a 0x26cc68840af815e 0x322444c438b9512 0x322446944499142)) (q (w 0x3bdc215868693af 0x2fc63678627144a 0x2c246a587d31205 0x2fc445b89670a0e) (w 0x62c0e689d70aba 0x12841538ab9072e 0x177c35f86f5091a 0x25ba3e9c7190002))))) (q (q (q (q (w 0x4140e688bf1612 0x1db42ae890b18c2 0x12343e9897911b6 0x42ef84490e32) (w 0x4ec4c581008893 0xaec3c282e5063e 0x3b7c50b829d0de2 0x1c40da821706ba)) (q (w 0x288c3f642178eda 0x2c2445f81c1177a 0x242c58f821711b6 0x25e44b7876d0a96) (w 0x112439287271142 0x42ef85e50bc6 0x85e057848d0942 0x331a18fc1b51859))) (q (q (w 0x2802224c07103fa 0x1a1c0c5889708be 0x285c3138c391bba 0x177c4508899110a) (w 0xa0c33f47198002 0x112460a47d3998e 0x42ef83270893 0x85c19c83270e32)) (q (w 0x2bc00085e30bca 0x55403a8b788e33 0x305450b87d280eb 0x222c48589c500e2) (w 0xccc19386f50e32 0x178c2f285df042e 0x228238cc0af0002 0x179438c87250892)))) (q (q (q (w 0x85c19380010bbe 0x9f45cd40af815e 0x76e0ed85d8842f 0x327c13ec79f1b25) (w 0x3222224c2b5040a 0x327c3cf47198bee 0x262e153838f0fa7 0x8b243fc48310fd)) (q (w 0x44c08b89df171e 0x45e087848d1e32 0x62c5c7822d1a95 0xbbc48582a7072e) (w 0x45e35f848d022e 0x24041538b8f1bb9 0x177c08b82ef1216 0x313c4bc41178002))) (q (q (w 0x44c58f430892 0x8d44824117822e 0x42f2866105de 0x3d0c2248972845b) (w 0x42f385e5045a 0x163c4684117822e 0xe3c388868706ba 0x177c1538b8f1436)) (q (w 0x45c2a5855d0002 0x25bc5d588da845b 0x45c2a5855d045a 0x259c0cd88d2845b) (w 0x23140de89009317 0x152c2ae8c6105de 0x3d0c4c549d7822e 0x411685e713ae)))))))) (q (q (q (q (q (w 0x2bc08b854b0aba 0x8b60fe8270822f 0x3052138c5071a95 0x45c306c3370c1a) (w 0x262e15e82e2822f 0x8141ad83dd074a 0xb7c0658e0f0dba 0x242c2f286cf120a)) (q (w 0x2bc00082ef184e 0x313a057c1170e4a 0x45c39280010892 0x17944b949d7815e) (w 0x3d0c2248a0192f2 0x1c9400080af13ae 0x2be0578333022e 0x379208bc8e11771))) (q (q (w 0x8141148f2d0576 0x42ef85e31236 0x2e9a4ebc92100e2 0x21fc3438bf108de) (w 0x23843138a251e5a 0x128449089d71232 0x2bc000888d0bbe 0x383c4b08f1a91c3)) (q (w 0x179448c891b040a 0x1c447086610bce 0x2bc00085df111a 0x25861ea8bcc91c3) (w 0x2bc47b82ef11c1 0xbfc17e8d9291c3 0x1c410282291e5a 0x248447085df111a)))) (q (q (q (w 0x42f1891b0bce 0x2bc47b82ef015e 0x246c532811a85ff 0xa5c0fe89c88237) (w 0x19f21a0caf70682 0x19840ea8483153e 0x117c15486869393 0x1fc40d0857d10e2)) (q (w 0x2c0c28389e91a96 0x3444e489170a96 0x17141a088ab0ea6 0x1984313896d0236) (w 0x23dc2ef86bf091a 0x1c417f891911c2 0x46e0578001111a 0x24842f282351235))) (q (q (w 0xbbc05780010236 0x2bca08dc0af11ee 0x178c4f942ff876e 0x2bc000811b0ea7) (w 0x33141f8822491c3 0xcac14b867f0d0e 0x16ec3558be115c2 0x246431381ed169e)) (q (w 0x2bc00085df11c2 0x175a112c11b0da6 0x32541228b1d0cb6 0x238635186ef0de2) (w 0x88a4e4c76d1119 0x3d0c5708201042e 0x246448d820183da 0x89449085e70bca))))) (q (q (q (q (w 0x2bc00085df0236 0x179c4eb888c8237 0x2bc47b82ef0002 0x265c0208414842f) (w 0x27a44d187f115a2 0x1afc24684a50f96 0xf9c68242258a96 0xcb432b82970d02)) (q (w 0x141c38988ab15ee 0x1e8c470822509ea 0x16e440a83ab076e 0x17142d285e90ce6) (w 0x143c36780010bbe 0x46c33089190c4e 0x19cc0244225815e 0xafc1cf432d8d56))) (q (q (w 0x290c46382450746 0x1c841a4817314da 0x2b444cb85810b8e 0x27a44d189b30fe2) (w 0x12341d584a50f96 0x5ce2a586bf0002 0xc0c58489e70175 0x3d5c12287e3118e)) (q (w 0xb9c17281fd0406 0x16e435286b30d62 0x42ef848d02e6 0x7a455441738a96) (w 0xcb438984f502e6 0x23dc00085df00e2 0x25b408d850f0d9e 0x89448d89190c4e)))) (q (q (q (w 0x32320b9c0af042e 0x121c05583f704c6 0x62c0d088710552 0x141c5a98d4b0792) (w 0x5cc1a088ab01a2 0x25b4177888d00e2 0x42ef86bf091a 0x85c48c862711ee)) (q (w 0x2bc08d850f0a96 0xa1c4c587e282e7 0x3c6c06586dd07ba 0x246c16f82051c1e) (w 0x5cc00089210bca 0x2bc10b89190d9e 0x85e3a9891882e7 0x89605781730002))) (q (w 0x182c05e8b3704e1 0x272458b849f067e 0x1afc246822503da 0x152c05781730da6) (w 0x112c11b0a1e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,106115557105821),(2,869298092913451057),(3,548888),(5,959366238378950809),(6,19948382936384840604368900),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(18,515044718053547161499015979150),(21,13221699717),(31,108209708009455645025157143),(36,16980598956),(40,123707206115481),(49,936857587298738309),(58,3166850113202627106908418604445470220431294481),(59,62870636594536924620849285),(65,7121258451956042801300),(66,1067465272343003277),(73,891808944158212231),(75,67102983767833649421090950),(76,4564032444321595421014387428753543),(86,140750441676957),(87,139101173637205),(89,98966247579700),(95,10201423925),(99,954848886466486293),(101,131956899356846),(106,163423802254450953630540414980),(126,954862087519273109),(129,127008895303815),(130,140750441652377),(133,1139543209829449916),(134,309521886338974375509729124381),(136,262470492037476332792386478086),(139,77380587593330981445533873),(141,1153060598666928192),(155,986386185466314899),(162,106113140924552),(165,8302039248048468779060),(166,708130115659372115451963482134),(167,13208620941484076343320),(168,16577765509),(179,106115624312989),(180,1085491218207735965),(185,1139509667610402880),(187,4612109403525766094877),(188,123155503644737),(192,7708226811039982178460666096820289),(196,16175128774),(205,139103321989279),(210,9445872508951267090585),(234,8301926651458902425664),(235,1616859344019447902),(236,1157531218247622792),(237,74357793388417197140197542),(241,1315079681447600132),(253,161631296610310),(255,1085495065290276999),(256,1139538264577581237),(267,1026926280304304192),(268,1085491218207907997),(270,132504104272007),(271,1139534413736353945),(274,1139543202715050048),(278,8560316169884131516588),(279,74357498236005666159640711),(280,13023910283276955811888),(281,1720442135448633391),(282,1966311),(283,1769972931565568044),(285,105565935476894),(286,105563317248024),(288,13208337187768711503919),(289,7221379653189394876021174654615629),(290,12483674284),(300,66800826099900788803485832),(301,77380587606836832189685934),(309,123155503644725),(310,13577312602188096593959),(313,117108257128581),(316,1139538264442970248),(318,1040437628741451942),(320,1892484),(322,1085491218207735967),(327,99516003696664),(336,106115355779217),(342,8855301951524280041616),(343,945843343459516563),(344,115465993126336620609208367),(345,1013422629388877957),(347,1098981675319541908),(355,37782695435645196773670965),(358,881448370804924729788666912789),(361,125359158239381),(362,103366241058964),(367,134155922612357),(368,1556646),(372,99517413433477),(383,9335151507164830122189),(389,127558852411558),(399,1153027619224281241),(400,1585320401323090000),(406,139105067139301),(410,106115557081245),(413,103915996954781),(416,76473450272548119460774020),(418,2535576054278599099717986134999084),(419,135256306262164),(431,106115691282591),(432,269902967459890680502558244892),(433,2251617368972795316747496375877660),(437,108505704505395335228334145),(438,4612122915425703477313),(444,1720443783441145927),(451,14094852772111974023247),(453,15237519568823500128294),(460,80273342496835),(463,75564874335441879278280851),(464,815235655193903188),(465,108311694327940),(466,109411205955716),(467,116008275722372),(468,124804368744580),(470,11544084639),(472,1459212464192790532),(473,684627416702812213),(483,1026937276964839556),(487,1468220762757849127),(488,135252883775669),(498,1035945575865442438),(503,1062975419496824969),(511,1513271053555212304),(512,25636462686),(513,15053020595190753755202),(515,112709740839044),(517,117110941655193),(518,113809252466820),(520,35062427829034446907219988),(521,120406322233476),(523,990910129817165977),(526,933444573054567718107344601165),(531,1433759),(532,1153060607123661005),(539,1112488625374019720),(548,139103724642485),(549,105563317338165),(564,2292182188181463838263381710028846),(565,831929559901757939104627564577),(591,15369412756),(593,9445872508951536042180),(595,1531274456545656852),(598,127554490237063),(599,1842030525603495980),(603,120960574849172),(607,77380587588826834210037908),(609,8301917644259647684672),(612,76471605598141298865512584),(616,14899929286),(619,15101255887),(622,8264880003536931782708),(623,12544308439912179998740),(624,126941712488478997090025498),(631,135254830178519),(647,1157564208629153856),(651,1032477055450162667136184107085),(668,1135030266232471708),(670,945894393044345653132953960510),(671,12953313433),(696,114852565098911131977089069),(703,8744801651410431770822),(712,9482639885309171630216),(716,34156139369264188121022502),(721,139100368920724),(723,15436906723),(725,8412530530516292370460),(734,1062977070777794724),(737,12544348967910376710169),(740,14130701413602044723238),(749,15973802199),(767,36876406926329292692013126),(772,115461492373013352810209311),(773,1139514621720789020),(774,16980123837),(775,4612077876679644028959),(781,2535581007852476998544656895000622),(784,2271899778577775274351287710793772),(785,13429788193594314162220),(786,1253409),(797,1080994217999302828),(798,9298240007367881752712),(799,1135037413527748780),(803,18777597050402363529304283675741339692),(809,13503521126143398363182),(814,131957436039342),(815,131407076245678),(823,9482765963555997745204),(824,7748514366741540756574026067214458),(825,1139538264443338925),(833,633901773564549400997741961397),(843,15385134060406556999730),(884,15089819494548301324294),(889,138555311210682),(891,9445602263833345523871),(895,1711436585126035516),(896,13614260143428863828028),(897,114852565071885135562416181),(899,75564874335436931207626906),(904,1153060608667254972),(906,12618009843414641926169),(907,16174596241),(908,9445872508951535820988),(921,815239503753126021),(922,1135013221788254238),(923,1751958533056086060),(924,74357830281905344559308966),(925,11400650838089163833364),(926,9335178533710396661980),(927,1842008532686258180),(928,945855437886095507),(929,1878069771875614780),(930,35062427851553545898213396),(931,1153027620096827559),(932,3547445),(933,1711436585663037532),(934,99516540985491),(935,3252501),(936,1139543210634780829),(938,484615261968264804687519521416206908497952),(939,13208422761659592663110),(940,3547417),(942,3547421),(943,3547423),(945,3252517),(946,9335151512112632447140),(947,14429528199),(948,1139541013222080686),(949,3252519),(950,139103590326425),(951,1085491216261521543),(952,3350823),(953,125907034873992),(954,1769946542883889170),(955,3910970977696532979718),(956,1819512527466643500),(957,135256373649606),(959,14352044320389790793794),(960,14499618272979467206722),(961,14794766178158820032578),(962,75564985015901373330612378),(963,77380144848956866029813934),(964,633901471333153050184327233708),(965,117658348167263),(966,1004420378473898142),(968,3350841),(969,5132046385739881887305067304001668),(970,1153045214430617760),(971,7121298999746992775313),(973,1134991228535906428),(975,12953575596),(976,3547457),(978,815247201072816281),(979,262473514794756239832709087236),(980,15504023767),(981,3318085),(982,3431436709216217350150),(983,3252551),(985,3318097),(986,42540427933790804778689814218214654105),(987,14942340130748496445506),(988,126035018123768025208995866),(989,14610298737421724516418),(990,1612345298226036774),(991,80273342496875),(992,1026900988382969956),(993,1098977826558943380),(995,954843394345042004),(996,29319845718422569682673686),(998,1044934630493560965),(999,1535796200195457084),(1000,9334917295791729270848),(1001,139101174489269),(1002,7121253947805786996788),(1003,114852565098911132782338093),(1005,34897321281830441369981017766758135176786583257119),(1006,33249297426094277419196438),(1007,12950091770787864870978),(1008,891792999561855078),(1009,864771401797632064),(1010,1134987379439861884),(1012,9334903780586948034588),(1013,113260906021007),(1014,1080944183911415920),(1018,279807698323500492044639010848),(1019,3514721),(1020,10738671764),(1021,963850593599782998),(1023,15385052987366054699085),(1024,3449189),(1025,3481957),(1026,37782769240641937435402317),(1028,3121511),(1030,3449191),(1031,3481959),(1033,77380587593332632860598448),(1036,72544293960483971649290372),(1037,2271904730338006202848682145497134),(1038,3006791),(1039,1035908187637710950),(1041,15053047628335000698926),(1044,114852565098911131977130029),(1045,3481969),(1046,10738671749),(1047,1085494518890414276),(1048,15237560107816880586802),(1049,684627416702812184),(1050,7084252354570109820981),(1051,1008886589873487968),(1054,25569427560),(1055,12544348967910376710164),(1059,810728206269186100),(1060,657604719426961424),(1062,3579082729299630407712),(1063,15503728812),(1068,187474115280958),(1069,106115557138606),(1078,1612349146651205670),(1081,1139534415078260870),(1087,9445872508951536083120),(1092,139104731242677),(1095,140752589430941),(1096,1085493419378909320),(1103,140750441906336),(1107,1153054010859069593),(1110,9335151512112632078489),(1111,126034796825896133218549796),(1118,1085495068914720932),(1121,14430134404),(1125,711649014467035166),(1132,14094924823110083207262),(1135,125908847075538),(1137,118211661267097),(1138,1085493419378278533),(1139,14430150854),(1140,9335178524913699397813),(1141,14429864071),(1142,132506654728328),(1143,8117436686676624883865),(1144,8265145769249046364316),(1145,1108018014988058799),(1146,1878069770868924493),(1149,14020088513050473963580),(1156,139105066721452),(1160,1044962122311188646),(1167,25637642334),(1171,127558852821190),(1173,5192923329040936284947637360558236),(1175,9335065932723052249140),(1177,633901773896676373164203933900),(1179,15385147564608570695757),(1180,8560325195776425787526),(1181,8523409194030191599769),(1182,125906229338259),(1183,132505111412872),(1185,132506252263577),(1186,1139516270989008960),(1187,15302557813),(1193,135252883685548),(1200,1085495069048955046),(1206,15839568005),(1211,1711506404651393116),(1215,1112516666678870180),(1219,210013029621791),(1223,12618036870511105556559),(1224,16510337205),(1225,103366241001605),(1226,210015110283326),(1227,1540282755446382614),(1228,14430027942),(1229,210013029818430),(1230,3416421),(1231,13171484234767120597040),(1232,1107994921686679684),(1233,3383639),(1234,3416445),(1235,14056855885013754445856),(1236,309521886338974382107604516896),(1237,37783433323428041827393568),(1238,1071984270166614182),(1239,1720442135448969278),(1240,837758051981418645),(1241,3383679),(1242,3137917),(1243,134152565792805),(1244,1008928925903593630),(1245,135802303979668),(1246,1098995421160833157),(1247,117112082702469),(1248,87421711753349),(1249,2535603292889062664220725840937040),(1250,8744567407048492089396),(1251,9445872512251077689564),(1253,123705729687688),(1254,106113543643272),(1255,13208364209916567396422),(1256,3137913),(1257,990909030104211609),(1258,37783101322570959992520752),(1260,623995531359238162279860240532),(1261,130857454854334),(1262,689125516221349918),(1263,29319919527919614859411478),(1264,3137889),(1265,36876406926330942429200416),(1266,3210116313281259102228),(1268,3416405),(1269,869291495843684413),(1270,128105990357056),(1271,1099008066820260036),(1272,29319919527919614859722784),(1274,1017897085515251736),(1275,14429962418),(1276,15503909074),(1277,210015110414430),(1278,9445872504003733717197),(1279,117108727029907),(1280,1080990369707794532),(1281,1099002018432434381),(1282,10267926549),(1283,14899929223),(1284,139103321989280),(1285,1026943867390058592),(1286,689125514073587740),(1287,869283249036443676),(1288,309521886228302928163606331430),(1289,7010478906672380321934),(1290,689132662241525788),(1291,12953534641),(1292,120960574922900),(1293,1153054008711544992),(1294,32519705027659348935003224510071125509804759826468),(1295,37783212016542352371523604),(1296,1153054010859290784),(1297,87971467567237),(1299,117110136316040),(1300,139104663273524),(1301,8855126288044705611828),(1302,262470492037476332793191841836),(1303,16510238855),(1304,1098995419684708499),(1305,1153054008711561404),(1306,118210855846020),(1307,12987016787981905371153),(1308,16510238783),(1309,123705729687700),(1310,9445872513898734166197),(1311,1139531666433941652),(1312,1153054010858799257),(1313,1556615),(1314,12953313415),(1315,720662262310920328),(1316,16510337171),(1317,108861181722759),(1318,9445872513898734067869),(1319,1153027619291390105),(1320,716158662683558024),(1321,1139527817807241364),(1322,134153036538004),(1323,127557107761288),(1324,105015844151461),(1325,9334921779597931872280),(1326,9445818463007429730480),(1327,14430126215),(1328,1080989265095893016),(1329,9076807008793224528027),(1331,1071984270166769830),(1332,130857454854342),(1333,139100368904340),(1334,1556655),(1335,3514709),(1336,9297843613625530097688),(1337,6641553030194527731764),(1338,7822144650911939199040),(1339,7895931627206777421888),(1340,1085495066498465928),(1341,135254360244403),(1342,725165861937872960),(1343,76473782561664169179316385),(1344,725166961448943632),(1345,1711436584387518493),(1346,3449209),(1347,17614319690372888063741565640496234533),(1348,3383655),(1349,210013029883966),(1350,135254830145702),(1351,8892407130297883828398),(1352,9335052421375286984858),(1353,1157560357117903009),(1354,9445872500154973159629),(1355,1153045213624926301),(1356,4612194981816908103728),(1357,15503589511),(1358,9445872513899069612189),(1359,131407076188334),(1360,77380144857964063808397509),(1361,2150190460839210870385628521054212),(1362,1153060608667254963),(1363,22885073000),(1365,1044941228570157192),(1366,16108019941),(1367,9445872508951737270445),(1368,14429864102),(1369,111225344864159682556985361),(1370,1085495066498482312),(1371,132504104517768),(1372,9445872482559699689625),(1373,563007134200651836),(1374,77380587620358628872519861),(1375,117111746961556),(1376,87971199090833),(1377,633898146381262183640384176321),(1378,68915413338628501955215492),(1379,106389051217826614903808017),(1380,10738671761),(1381,1711436585663037500),(1382,1080990366486618164),(1383,1044961022799683748),(1384,1540284404713799750),(1385,3449175),(1386,3137879),(1387,1643872141999194156),(1388,76473265998789108605354141),(1389,1099004215777730733),(1390,623995533130310267332200071364),(1391,130307698565256),(1392,139100905971886),(1393,4612122919272450531357),(1394,309521886338924840862301519904),(1395,309521886338924839761984585760),(1396,1085491218207908000),(1397,63145550647122476797166260155119534116),(1398,127008492937348),(1399,1044931881580241029),(1400,1139531116677685405),(1402,76473634987712128721838227),(1403,139100905914525),(1404,4501442454832206561312),(1405,1108019661638115476),(1406,139100368904339),(1407,117110136520837),(1408,139100368904325),(1410,309520072655047512638869700640),(1411,500916249433740747871160036878566971506754),(1412,29319919496391666742583325),(1413,102763306875732796166021140),(1414,633901471333153050184327495884),(1415,1153027619291390109),(1416,12987016787982039646225),(1417,810733700538114069),(1418,114852565098911131373248581),(1419,134153036538020),(1420,210013029638203),(1421,1031445275242373253),(1422,127006076666023),(1424,1860048775491149918),(1425,9003096605238333579460),(1426,8302025743298779676831),(1427,73752740007131645353918492),(1428,448179029088841898906497097820),(1429,7084401004151520624668),(1430,75566055071195379098968221),(1431,1098981675319574661),(1432,1098977826827509908),(1433,1044931881580273797),(1434,837764099362398351),(1435,864776896871931929),(1436,869298093987987615),(1437,102762974748764479068282900),(1438,1540284404713824326),(1439,12986944728738130296861),(1440,12987070831177568067609),(1441,16510263359),(1442,7121298999746388861088),(1443,127558852313224),(1444,8560320698775009263749),(1445,869298092914237585),(1446,9224480056518695886995),(1447,1139543212245418148),(1448,117108659953811),(1450,1139527817807241369),(1451,14021056788617746849869),(1452,563003283292282909),(1453,114852565098911132782731356),(1454,75566940623001156840734867),(1455,15503491208),(1456,12581242475301330190396),(1457,113260906135695),(1458,124825649627337670324174870),(1459,1153027619626934417),(1460,139100368871557),(1461,309521886338902317915691253780),(1462,37783211890433314655543316),(1463,4612068869479717904404),(1464,135802303979653),(1465,12953370783),(1466,1720442135448969310),(1467,12544348966810663755796),(1469,9335137994716412084388),(1470,37783433336941040001228877),(1471,13171538285660035973180),(1472,9076811512392852299974),(1473,1108009218089869510),(1474,14430027923),(1475,14430126278),(1476,126035128867289459990429732),(1477,7822131103828367581207),(1478,14093821435703147896863),(1479,9445872508952072691900),(1480,131957435981998),(1481,66497856833789775383339156),(1482,33551491928950896100589612),(1483,16510263462),(1484,7221260810945623479514783197593604),(1486,34156213156237184156049425),(1487,4612194981816907989030),(1488,91819959591047),(1489,1612350795918647366),(1490,1153027619291398301),(1492,13577312604388730921008),(1493,1153045212618522783),(1494,77380587606836832391102641),(1495,1153060607928934560),(1496,9076838540034976899143),(1497,15827743311141397766173),(1498,9445602264932722991264),(1499,12987070831177568526368),(1500,132504104681649),(1501,8781442908838572581009),(1503,1153060605781074065),(1504,959366238379032733),(1505,68726456811580),(1506,4280113051144748154902),(1507,563007133730701341),(1508,13208765030283403370534),(1509,25703645288),(1511,22885146728),(1512,114362497957957),(1513,68726456827966),(1514,107601666485341776270606372),(1515,103366240837765),(1516,9445872510600199495868),(1517,15503704245),(1518,123708011389076),(1519,27918237800),(1520,9445872513900143747260),(1521,1153027620096696473),(1522,1080990368634101844),(1523,1035945576267300947),(1524,1720443784515035223),(1525,131957436039345),(1526,9003056068993060610181),(1527,15503704242),(1529,138553766846531),(1530,124806717800596),(1531,9445818464106740195504),(1532,1067447680156934276),(1533,8892344059559182336159),(1534,135251876716679),(1535,15503605895),(1536,6896643259562672859308497589387284),(1537,954849988797194324),(1538,8191210148874247463057),(1539,7674638256169192398983),(1540,864796144500588702),(1541,37783211921961261162004511),(1542,114852565098911130903347229),(1543,1031423832416747653),(1544,74357793419942944623575218),(1545,16510263471),(1546,139101174472878),(1547,13208364209916567396390),(1548,127006345150639),(1549,27649802344),(1550,563012082607079492),(1551,1153027620231151791),(1552,13208620918393929523270),(1553,1359935),(1554,1153027620096704657),(1555,1080989266974941236),(1556,4612077878328575647773),(1557,37782141889192951520952351),(1558,140750441799840),(1559,8560316187477793742984),(1560,520012606275053889263090421656877483671632),(1561,9445872497403912102053),(1562,1085494518889906311),(1563,4612077878328240087065),(1564,139104395731104),(1565,1139527816666587289),(1566,35062427860559644097486873),(1567,981902929958592644),(1568,12544348966810663952413),(1569,1135011022027219100),(1570,135254360342599),(1571,1720443782971269151),(1572,1720443782971244575),(1573,1135039062794535017),(1574,1080989269122424916),(1575,131956831232101),(1576,810733703222796349),(1577,14161166468),(1578,16913301621),(1579,9445818456959444811983),(1580,15302295669),(1581,42540427933790804778730348264128422098),(1582,7121298999747663880337),(1583,77378373745324965554774164),(1584,140754468479136),(1585,1747442840008957956),(1586,117110941851801),(1587,1080994217999302821),(1588,4612154446121257369632),(1589,210013231210558),(1590,123314603042287727034376258),(1591,64079746868077093224218708),(1592,138005219827910),(1593,1657386792460812336),(1594,968373436022988947),(1595,968373436358566035),(1596,626470506219350395132292153520),(1597,4612122919274463871008),(1598,118210453479583),(1599,12544308441011691626564),(1600,1585320401255530525),(1601,1585320401255964704),(1602,1153060605445120093),(1603,287231409033736142290602426388),(1605,9445872510600199241915),(1606,887303695062114436),(1607,936862535100989575),(1608,9003002017000365400221),(1609,14430027908),(1610,981897982156210240),(1611,1720442134777831503),(1612,13577871053491706593360),(1613,12987016787981436035104),(1614,77380587633871626241040558),(1615,139101174407341),(1616,1031423832416821381),(1617,127006345224358),(1618,107599010140684363347304516),(1620,1711506404651393084),(1621,1711436585461653564),(1622,76171182081789450612244640),(1623,118211393142943),(1625,14020088509750529450013),(1626,1711436585461653596),(1627,210014908588079),(1628,8855162322339282550812),(1629,307042983687519092713074475052),(1630,277330608654923736974124138512),(1631,72539681652918763341316112),(1632,127008492937429),(1633,13134604256868827963428),(1635,1044941228905644168),(1636,107598678076773038438522948),(1637,594282856124500891624589729940),(1638,886471457437845056170932953120),(1639,869298644079050780),(1640,139101174407316),(1641,139101174407332),(1642,210013029670971),(1643,7121258454154327588892),(1644,123709689569415),(1645,134702322122836),(1646,76473561164703735578198173),(1647,1108016365720871127),(1648,7121289985950399848601),(1649,14094897806459651350560),(1650,8560329687830510272665),(1651,108312969494662),(1652,1585320401322639391),(1653,1026940575633997924),(1654,15503909077),(1655,563007134536024095),(1656,14429962421),(1657,76170185763930494244798588),(1658,122603935957054),(1660,14430027871),(1661,135254830145715),(1662,103912238284892),(1663,14429184071),(1664,210014103388219),(1665,1008923427472842905),(1668,75566940623003356736667826),(1669,9076883579334148505775),(1670,981902380337037398),(1671,1153027620096835759),(1672,115465624150917801633890342),(1673,14899929298),(1674,63472786966907651102848931733105393708),(1675,194071185047614),(1676,869294245563105428),(1677,4169428086951623770150),(1678,117110941851805),(1679,1153027620096835647),(1680,1153060606586691772),(1681,1085494518219407496),(1682,9445872508950931742893),(1683,1134993975838253151),(1684,12617996332616565071891),(1685,37783211944483109401493536),(1686,37783211944482007742152735),(1687,127554355929223),(1688,14610298741271156064322),(1689,4280113052794351124512),(1690,9445602263833278390417),(1691,959366236432547868),(1692,1080983771162443888),(1693,118211795656837),(1694,1044949476517675141),(1695,14020088509751603462235),(1696,15503966423),(1697,8560316187477793636484),(1698,127557309087877),(1699,8560316187478465282246),(1700,9002970490152766840979),(1701,287231409033736142291944603668),(1702,227057339318334),(1703,112713230590085),(1704,954862087519248519),(1705,4501501003276764282912),(1706,9003074085041039106244),(1707,14295670917),(1708,12544348966810663755801),(1709,14899929301),(1710,968389931717247108),(1711,13208337187768711651407),(1712,135252682358959),(1715,28253782120),(1716,23690379368),(1717,4280113052794485440544),(1718,114852565098911132446892085),(1719,139100368904345),(1720,125908377288852),(1721,12986944728738130567197),(1722,1556519),(1723,9002857884217955819673),(1724,1153045214564835488),(1725,1153045213557817503),(1726,309520072839546484622080311376),(1727,1035950524204638342),(1728,99516540985477),(1730,8301994206003068993669),(1731,76473782561672966145056988),(1732,1139534415078654100),(1733,9445872513900143747292),(1735,77380144830940816776732848),(1736,10738671751),(1737,127006345150630),(1738,14430150791),(1739,4280113052794485342240),(1740,37782769222625337754779677),(1741,120960574529669),(1742,12752117895),(1743,91820295135380),(1744,8818588628804915822788),(1745,869283245211238424),(1746,12953264273),(1747,1540285504695230486),(1748,287231409033704604446813822996),(1749,636376747059503477259805360316),(1750,950343643813716100),(1751,106113409425556),(1752,86321931649169),(1753,87421443252359),(1754,1720437186975481918),(1755,35062686128492424259174429),(1756,711654512695975969),(1758,959370086871089300),(1760,9003074085041173471396),(1761,135254360367302),(1763,194072191836261),(1764,2687563784453180771310811903937357165066682520),(1765,1720437186371412047),(1766,307042983687519092713074475045),(1767,32519794234724528482963367466893020315057903927362),(1768,125908847091925),(1769,869283249036984348),(1770,135254830145726),(1771,563006585048891452),(1772,7383678546518012172228435154403396),(1773,9445872506202488479932),(1774,9445818463007429894320),(1775,107598678099293235598630948),(1776,4612122917624860639254),(1778,1892530),(1780,75566940623003906559590578),(1781,1098999269653364869),(1782,127555161342105),(1783,12544222866020157857817),(1784,125908376821907),(1785,12986944724889839869981),(1786,12987016787982039638033),(1787,1153054010859307228),(1788,4612172460519766794272),(1789,9076870068535266394319),(1791,869299194304921649),(1792,981897982156111924),(1793,132506252247193),(1794,127008023134406),(1795,1253524),(1796,108209708009455645025157126),(1797,24093032552),(1798,77380587633871626241056925),(1799,15504023750),(1800,9335178530960543547549),(1801,869283245211238428),(1802,1139534415078768788),(1803,135254360342735),(1804,87421443276945),(1805,1098995421161300116),(1806,106390084249006641368277023),(1807,9003074085041039229141),(1808,4612181467719021535264),(1809,1044931881714524295),(1810,711647912471830561),(1811,139102516822221),(1812,139102651064525),(1813,12987016787982039588881),(1814,1139528917520195737),(1815,106115557138599),(1816,1085495067438252168),(1817,12986944728738600050713),(1820,123709487833223),(1821,1013431976714674336),(1823,1139536614907371733),(1824,9445818463007429755073),(1825,125908847075476),(1826,206715971493989),(1827,1098999269652856979),(1828,563007134200504349),(1829,981897982155882520),(1830,1099005318040944804),(1831,1139534415481462938),(1832,1099010815599329453),(1833,16510140563),(1834,127557309087897),(1835,9445872510601273245907),(1837,117110136324243),(1838,99516541018265),(1839,4058720597062372016160),(1841,1085493418707820751),(1842,1004416529646256264),(1843,7933032305682778628231),(1844,1085495068646211720),(1845,1085493416090189988),(1846,12986944727638752878617),(1847,127008694296791),(1849,210014103625815),(1850,14094852763865636397081),(1851,15100797081),(1852,1008928926910234782),(1853,132506520682669),(1854,4280113056093489905702),(1855,127557309071513),(1857,1310873),(1858,15101075609),(1860,9445872506202622533789),(1861,1139534415078768836),(1862,124809670992077),(1863,1468229559052197894),(1864,12617982821817683009561),(1865,309521886338924840860489351197),(1866,1031423832416788613),(1867,117108257218696),(1869,135252883685551),(1870,262472003526792244406432153644),(1871,14295670937),(1872,633901773896676373163666931885),(1873,118208238657671),(1874,1044961018772521093),(1875,1585320401457225760),(1876,12986944724889503997969),(1879,1044940128655818916),(1880,1581231),(1881,125908511531156),(1882,9335178535359059173437),(1883,152464114477142015958780054190553332850734),(1884,12987016787982039621649),(1885,127555161096327),(1886,1044934631164846246),(1887,846776246755074181),(1888,1720497661390233703),(1889,14093875484396838723671),(1890,896324638145159302),(1891,125907034923189),(1892,127555161235591),(1893,2251602512182125906907287949582373),(1894,262463237744553761983627837444),(1895,1031445275242807444),(1898,1108013067185963143),(1899,1044931882184147077),(1900,83572077821968),(1901,596758434119235748101247860910),(1902,1044961019443912840),(1904,73753035317191154398240964),(1906,8892402627796626940069),(1907,1008926177124515936),(1908,9445872508952140120269),(1910,9335047910074916995096),(1911,604171565363247490315808981016),(1912,23690281043),(1913,14899929235),(1914,8892123365033083240584),(1916,8523188486857896902680),(1917,127555161342085),(1919,8744747577974843482260),(1920,123705595469972),(1921,1728702),(1922,13909394532861196697679),(1923,1044962122311327879),(1924,120960574496901),(1925,990909029970133125),(1926,1540278906819698713),(1927,35062686128487476121280529),(1928,108208159050442192588677190),(1929,107598678058758090038738980),(1931,262474119257666047147430658054),(1932,8855247886883912065045),(1933,15973802213),(1934,1819512527936544812),(1935,810733705034899477),(1936,1153027619291398303),(1937,344407298648360227072717044857660658319505),(1938,1153054011597529264),(1941,8264848494286016135264),(1942,16174760113),(1943,35063018201412598159900689),(1944,1720443784716410942),(1945,5940558740992907526172),(1946,1612398075589746789),(1947,107598678058756990325727277),(1948,1139534415213011140),(1949,1139534415213011077),(1952,1013398437112578076),(1953,15369470133),(1955,1044934630493593733),(1956,1044949476048052369),(1958,14020088509751603454037),(1959,135802303979684),(1960,8276094665860639745236720700375072),(1962,14020088509751603191861),(1963,12819202207),(1964,1720443784716410974),(1971,10268868641),(1974,13208945174268498190406),(1975,77380587633869977779019957),(1977,6678405983748827086872),(1978,126035128804232467466305562),(1980,128105185050676),(1981,1153054011731746992),(1982,594281344819589379152170582152),(1983,1892499),(1987,1892533),(1988,1892550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691014 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16942dd87051e85 0x179448c891b03da 0x1b4c11289210bce 0x42ef811b02e6) (w 0x15fc34340af815e 0x5ce31782448237 0x1aac3788d0b0e22 0x19546fd42258e1e)) (q (w 0x28846bd892e84e3 0x14843894415836e 0x342c122457f8dde 0x37022f4c6ab0de2) (w 0x15ac2c945eb8bd6 0x1bc43b4456b88da 0x18cc299870a8ea7 0x352c3448d528ed3))) (q (q (w 0x165c5d7814a8f47 0x24ca0a5cd7b125e 0x1d4c3884815885a 0xd0a3a9caf70e1e) (w 0x205438548e185fa 0x14ae2958752902b 0x10ea323c6450c8d 0xedc299847b00f6)) (q (w 0xc4646498b8c66 0x21621c80848063 0x3a5221cc6db19bd 0x51c79949c9856a) (w 0x22f62fb88bc93af 0x1eb24b0c5f112c1 0x1c8c40947ad8846 0x1d2e35d874a9027)))) (q (q (q (w 0x1d920d2c7230349 0x1b5c5f647658d9e 0x21fe391887e93cf 0x1da2138c5f104e1) (w 0x124474847698d9e 0x28962f28ba893e7 0x2a321b5c5e106d5 0x1c0064a658dbe)) (q (w 0x35600380d4801b 0x5a23ebc6c70fad 0x1b1c6b64169838e 0x1c0e3638702951b) (w 0x3392554c6c316b5 0x154c6fa4af38bea 0x1d4e36787529607 0x1e9a295c6cf0a55))) (q (q (w 0x15a449d439b8736 0x24ee1ce8f168f4f 0x186a086c6c70219 0x1804234461b8c02) (w 0xe761ce8aa288d3 0x191a551c725171d 0x21fc63c46478c06 0x90e3648242963f)) (q (w 0x1a0a5a9c6c10dc1 0x1af459446838e46 0x28766618a1c9653 0x14c416c86b50971) (w 0xcfe19f80f50da6 0x2fea456c6cf1159 0x6bc0414b5b837a 0x1f2608387c88107))))) (q (q (q (q (w 0x2ca220ac7230829 0x1b242084b298bce 0x2de64b489731172 0x2e3e2b2851b0b25) (w 0x1c3c38886f102e5 0x11bc32c868482e7 0x12a41b888588cb3 0x15745c643718f46)) (q (w 0x1bbc28d87b48f47 0x299c22a865c90b3 0x81c026809307f6 0x16c1fd409387ba) (w 0x380c01587929737 0x265c1e6800c974f 0x362a5848d15a2 0x21344d985c70e41))) (q (q (w 0x32445c4ba98fde 0x7f41144bbd9136 0xcac5708f2d179b 0x4a5f6c6d314aa) (w 0x2b8415b46398c72 0x146c2b2859697e3 0x1a9435982e48acb 0x31e61ee83a497f7)) (q (w 0x322648185e31209 0x1c82505ca0b12d1 0x1acc32082eb0692 0x2b441e485d914ce) (w 0x152c36e89a31366 0x222c4e08280991b 0x1fbc6f988a905e2 0x177c2468901191a)))) (q (q (q (w 0x270617682050002 0x5ac15d83031b25 0xcc0178af71e5a 0x23b4114825503ee) (w 0x1c445484f5168e 0x1fbc4458b3f0b02 0x152c64682f10332 0x177c2468901118a)) (q (w 0x2bc4e082050002 0x2ba0b5c0af05da 0x105405949c185da 0x10560b580af1382) (w 0x2ca57bc2ed1205 0x128426089c1174e 0x5ae20a816b015e 0x5ac20ac2ed1911))) (q (q (w 0xa020b5c0af0002 0x1b3c31385eb03de 0x171c26245eb82d6 0xdc42e38744968f) (w 0x22a41a08ad909ea 0x177c35f848d0822 0x222c03889010a96 0x5ac313896d05e2)) (q (w 0x42f58905015e 0x268c00643719382 0x37cc06780c10fde 0x222c0b781ad1152) (w 0x152c5d48580801b 0x1c4c1a088a88183 0xd3c06084f50a0e 0x1fe40c5800d118a)))))) (q (q (q (q (q (w 0x1c41968371017a 0x177c24682f11116 0x25b448080af0d9e 0x270400085eb120a) (w 0x2ca006c16b0c4e 0x24ac49784591286 0x21fc33e82970a56 0x3439189c10906)) (q (w 0x42ef816b0c4e 0x2fc2006c0af06ce 0x178c44d40c18da6 0x3e1c00640cf9132) (w 0x1c447680c082d7 0x2de42f188b6865b 0x104417880cf1ade 0x450580af0d7e))) (q (q (w 0x3242f185aa8683 0x1c405e80cf177a 0xd0405e8a6b17da 0x5ac00685df0dea) (w 0x22247a1416b8002 0x5ac0f687650d4a 0x146c2ce416b801a 0x2a747b781cf1c96)) (q (w 0x1c5c55785e91eae 0x1c8c2ef848312c2 0x81415a8d930dba 0x5ac1b3800105e2) (w 0x9121a0c0af001a 0xdc63698ae11916 0xd04208c2f1019d 0x1e4a1a0c0af0002)))) (q (q (q (w 0x13041a08b691cee 0xd060b5800d0942 0x5c00c80130751 0x1aac5f086830a57) (w 0x2dec3b2851b0a52 0x5ac391834103da 0x313c500400d801a 0x1aac34e870e82d7)) (q (w 0x16ae1788a608683 0x2bc2f4c2ed184d 0x5ac7c38001001a 0x32a2f5c001001a) (w 0xbb40594683850e 0x37b23b2c0af0e8b 0x3c6c102845917d6 0x3400085df1c1e))) (q (q (w 0x179448247938bd6 0x1e4c17688899216 0x2bc00687650002 0x42ef82008ecb) (w 0xb8a100c5eb0eca 0x1c241b881fd1d5e 0x7b42de897f0e0a 0x1c167a1833d056a)) (q (w 0x226a384c0711141 0xbc438485e500e2 0x17ac2ef80af04f2 0x80400680010eca) (w 0x2be377870a801b 0x294a100c2310b09 0x2212118c0e10932 0xe4443383390342))))) (q (q (q (q (w 0x17ae0c5835d177e 0x221443383391849 0x17ac4438191032e 0x195c34245eb8316) (w 0x1e4e01984b68ecb 0x1d92476c3c51692 0x17c41128c15070a 0x149436e84831442)) (q (w 0x152c48f42258e4e 0x338c3478ad08be3 0x17b4567492b887e 0x3e425c49c18b4a) (w 0x1bbc24b8b4d1bd6 0x2eb41cb4a018da2 0x9840fb4a538722 0x912535c2231df6))) (q (q (w 0x37ac63c427b84f6 0x1acc35a82bd124e 0x2b465518686953b 0x1bc6634ad9854e) (w 0x1abc60885d696f3 0x81436e870f0682 0x30541bd8a6c8683 0x1494112834116f7)) (q (w 0xd061768912844b 0x2e9e3a282ef11ed 0x2d262d281ef1691 0x19045d4c9ad05d5) (w 0x1a3c4cd871b0692 0x26cc36e854b191a 0xea41d28926975b 0x1a0e3418f1a977b)))) (q (q (q (w 0x1abc35a8c5b1549 0x124437584e0977f 0x28a411244e18aaa 0x1c9c63082ef11fa) (w 0x1e7c1704225801a 0x8142d2867317c3 0x309c153830a97e3 0x3164370430b840a)) (q (w 0x2eb441c8bf10616 0x17d411282ef1202 0x361a112c205174e 0xc2e3168e270d5a) (w 0x24e2fa805d0125 0x2e9e11287451119 0xd5c15e8a171df1 0x1b745d382e105ce))) (q (q (w 0x3e2112c225040a 0x12dc35684991c1a 0xeec393852511be 0x2fc60708846974f) (w 0x35ec2b28baf1c95 0x1c9c2bb88871b46 0x1e36202878c8acb 0xf0400b80190745)) (q (w 0x8145d643c1878a 0x294e0e38a52975f 0x294a608c74511ed 0x3802529c3390e4e) (w 0x1c2a612c51d0a5a 0x17d45d74c5b9932 0x1c845d884c49917 0x3b441b4bb19336))))))) (q (q (q (q (q (q (w 0x8ec1564c8d81ba 0x28e04580a2994f 0x32c639185251441 0x23f2411c4af1045) (w 0xbb453a4cc585da 0x30541bd8d9c99bf 0x17dc6aa8d7099cb 0x33de36886270776)) (q (w 0x1b4428e84970969 0x18441d58cc89a0b 0x342e0388ab69a0f 0x8a26aac1b51871) (w 0x358e0fe81d100de 0x12f26b2c1e505ad 0x4c00b83a701f2 0x1b4431983c10032))) (q (q (w 0x128c37783c09adb 0x1bbc6c544a39b16 0x360e0e68cb09af7 0x5ca6c3c6ad0969) (w 0x11bc5684173982a 0xfea568c2a70bfa 0x14b47734d8b88de 0x17f41164d8d8a3a)) (q (w 0x36760b98239054e 0x368e17782f111ed 0x12e406e876f0749 0x3c242ba81f7092e) (w 0x22326ddc1b71286 0xe8c25a4dbf9b46 0x3b406e8429002e 0x12fc2ce88590d5a)))) (q (q (q (w 0x149436881cd0f6a 0x1e560e687948853 0x196c10683e10bb9 0x7b435782d6841b) (w 0x164a1f0c333147a 0x1e5421445dd88da 0x18ec6ed44298a4a 0x24cc35783331aca)) (q (w 0x305231dc6d10a4a 0x360c48d465b83fa 0x395c74547959136 0x149436883c11ada) (w 0x1da400b83a68f6b 0x3a2c1188b1b0d5a 0x1da629283c10f6a 0x24ea3dacd2506e1))) (q (q (w 0x98c01248599d4e 0x3bc44f840a7814e 0x24401242638b02 0xcdc1938c150542) (w 0x22140d088668123 0xcde30587e88543 0x2c423f4c06d07f9 0x83c6c949f18fee)) (q (w 0x1b446c3870e9a4b 0x83610680169adb 0x332c70886ad16a9 0xce429880e90382) (w 0x19141e589ce96ab 0x268c49585848797 0x210c3fb88391366 0x1c6c13b86528c8b))))) (q (q (q (q (w 0x24ae07484b68ca7 0x360e2a184fb0b01 0x2bea6c3c20f14cd 0x2c843f74dc18d4e) (w 0x160427d8c6c9b8b 0xd4c3904ddb8b0a 0x322c590887c9bc7 0x210c3fb88391622)) (q (w 0x16cc2488eca90fb 0xeac2d084c5139e 0xfec1fe891b0792 0x246403885fd1916) (w 0x20ec4ce810f000e 0x3a9c41c8a891346 0x210c3fb858508be 0x2fb60778bec9917))) (q (q (w 0x379e47b80710bfa 0x3c241408b211235 0x48a6fdc8391242 0x37f608787091456) (w 0x38364348e191149 0xff2708c7251c81 0x38d61dd80710bf6 0x340c48c4e3788be)) (q (w 0x22a271ecc590d7a 0x22aa5aacd0316aa 0x2d565aa88f7067e 0x14b469986c11c01) (w 0x114c25184f50a3a 0xa9c708867f08be 0x114e31385f90e4a 0x1b443928eb102e5)))) (q (q (q (w 0xd6c2f88c9c8947 0x1fb45218d910706 0x1c24784812301ba 0x21f22f8c10f0da2) (w 0x128c2f88071028a 0x160427a88391366 0x1b0437088430fee 0x37f46ed8b54828b)) (q (w 0x3468184a3120e 0x13d408780070aee 0x379c6fd44a38b02 0x1fdc2c084f50946) (w 0x15dc71e86e11086 0x128e08782f30f22 0x13d47138f0918a5 0xf2422782631c02))) (q (q (w 0x17ec68283f904f2 0x98e71a83bb1be2 0x514251c0710946 0xe947968ec8828b) (w 0x322c1fd80dd05ea 0x1c478485fd0246 0x161422f81451bf6 0x210c3fb858109ea)) (q (w 0x38dc25186c10dc2 0x1b8442187f70b0a 0x31620a2c4a30d82 0x27c43744a39d3e) (w 0x88465d8a4b08ce 0x38240ee82510792 0xeac3b885b30b5e 0x12d401d82030806)))))) (q (q (q (q (q (w 0x211c6c185a1199a 0x37450a890518a6 0x240c0918281024a 0xbb40878007120e) (w 0x210c3fb883b133a 0x289c78480710dc2 0x1fdc2c28ea700e2 0x2a2425186e11086)) (q (w 0x514368800d0dea 0x128e25186e0813f 0x128a04fc09f1072 0x13d42c087f3150a) (w 0x1c4131409f813e 0x18940a282ed013e 0x5162968c94813f 0x27a131c6b105fd))) (q (q (w 0x2abc116409f8a96 0x1c9415385fd02e6 0x22820b9c6d108a6 0x13d40b9822d9642) (w 0x1fdc2c2858108be 0x89441c88431136 0x22342a582c116a6 0x290c41944a3813e)) (q (w 0x296c3e98d5701c6 0x17c604f888d1116 0x62c44d8c390459 0x2d4c25182251072) (w 0x22342a585f10582 0xeec1fb422d813e 0xbb411644a38bf6 0x9e62fd82788be3)))) (q (q (q (w 0x80c06080e31065 0x18966ab82e114da 0x3adc5ca831306ed 0x1e843fb85851d4e) (w 0x193c37088451086 0x266c3908689131e 0x18941a4871f18d6 0x1c4d189b319aa)) (q (w 0xcfc442822d113a 0xc4e04f85f11116 0x22640f683bb169d 0xc4c41c86e10d7a) (w 0x27c45085f11116 0x27c2f8888b051e 0x1c265908c1a8627 0x1bc13c88990d7a))) (q (q (w 0x1e463218b9d10ce 0xa3a43ec6bd0dc1 0x17c444583130f22 0xa3e2a5822d013e) (w 0xcfc04f87450459 0x8b414781a3110a 0xa3e177822d813e 0x160422f84f502e5)) (q (w 0x1b8442187f70b0a 0x128a0b9c45318b2 0x316403785ff0792 0x117c43786890d16) (w 0x20e42c28b110dc2 0x5cc4858b210fde 0x24120b9c28f11ee 0x5cc04f8225051e))))) (q (q (q (q (w 0x17403487ec813f 0x8b4178809e82e7 0xf242e8409f8a96 0xccc3e9810a851f) (w 0x41c4a288c68627 0x13c062811888a7 0x17f42658229073a 0x20e424987591346)) (q (w 0x3163708bc5108a 0x1af448c81ed1cd5 0x2b8479681fd018a 0x17c618984530656) (w 0x96c37886750e25 0x80c06282971e5a 0x38c48c87e30d7a 0x114c2f88a551e86))) (q (q (w 0x1b4418988ab1902 0x27c19f8d57045a 0x3162c084f51d4e 0x1c4c41d8611115d) (w 0x1af42d089090dc2 0x334c7a181dd12f2 0x3144908333193e 0x27c368858109ea)) (q (w 0xc4c7a18978818b 0x1af426384530666 0x268c54286e10d16 0x8b406287ef0fe6) (w 0x80c40c40c5813e 0x38c48482e10e26 0x334464f87d31e86 0x355c33086d10666)))) (q (q (q (w 0x96e2c084f5013e 0x9e437086bd1231 0x21c4590806f1072 0x3142c2846704b6) (w 0x3160628dc5013e 0x218c4c287f704b5 0x31448e84010626 0x31611682f1013e)) (q (w 0x31212dc5fb159d 0x7b466940c58a96 0x132c4f9885884f3 0x191408389a30fee) (w 0x1b8446a88391086 0x207c35e803b148a 0x33447a180e312e6 0x8b44be891b0666))) (q (q (w 0x3e1c04f80c51aae 0x152c11682f1013e 0x3161778336813f 0xbbc4628b4b10dd) (w 0x6a40c58da3018a 0x27c0d38193033a 0x291469b40c5845a 0xcfc52a8b37114a)) (q (w 0x6740c980c50c16 0x1b44116809f0352 0xeec63c83f8813f 0x3165a480711be2) (w 0x8b62ef85e71232 0x2482196c0ef0659 0x1794450422d845a 0x178c48c44539136)))))))) (q (q (q (q (q (q (q (w 0x98c71344c79236 0xfe422783e5002e 0x1b440388e351a0a 0x5ac22982638776) (w 0x197c33f45f18bbe 0x7f460a8aa315a2 0x1c455b82a70e4a 0x98c04f85df098e)) (q (w 0x17fe04f85df0982 0x33c18982ef1911 0x182e2ff809f098e 0x1e7c171865b0e31) (w 0x2d1c73946458e4a 0x19146df465b8922 0x1c142dc86a50d66 0x182c31383bb1cf6))) (q (q (w 0x27c2ef86d10bfe 0x3c2468281448bff 0x2d7c08187e319ce 0x1c419689611a16) (w 0x1d920a2c2051efe 0x12e2196c7b5052e 0x892305c49901c6 0x5162ff81451f0e)) (q (w 0x514322cb490501 0x51604f85df0bfe 0x1c45f6809f082a 0xe9a20ac09f0bbe) (w 0x105420845ff8026 0x1d12208c145013e 0x27c2ef84c104c6 0x88a20ac411028a)))) (q (q (q (w 0x2b84796867583fa 0x10540f68f430656 0x104604f85df0822 0x14c41d6c3ad03a5) (w 0x3b478481e70ff2 0x1c438b8bbd16be 0x15dc1128f7f0206 0x5141b3809f0bbe)) (q (w 0x10447c38411040a 0x27c2ef84110c8a 0x24842f2891a828b 0x1c1417788888823) (w 0x13040b585f10776 0x10560a2809f0bbe 0x14c666383571945 0x177c530822d00e2))) (q (q (w 0x179c48c422d840a 0x89422485f19242 0x27c20a822d021e 0x3a7c2f4422d828a) (w 0x16ac1168145013e 0x5160a2809f045a 0x270406281ed0449 0x177c20a8145045b)) (q (w 0xf5c2ba409f813e 0x6dc43984971736 0x288424180ef13a6 0x51639185251bee) (w 0xc2e29286d10615 0x10a220acb8f1c95 0x6f40a544298e4e 0x23dc5668e75118a))))) (q (q (q (q (w 0xff402383f28297 0xe0c6198220808f 0x36443cf837f06f6 0x48c64682031486) (w 0x15d6038809f122e 0x1a9c60a837b1ac1 0x11541fa45ab8d6a 0x323410183d7009a)) (q (w 0x36340388e070962 0x27c44b8575013e 0x2abc22b8dba809b 0x37dc4a1814508ab) (w 0x130465885fd0906 0x27c28785250da2 0x14943688d9c8963 0x27c28785758626))) (q (q (w 0x12c602684b1111a 0x8ec156c2ad1589 0x3743f182031486 0x3a0c0db81cb0246) (w 0x149478480710582 0x23da2f4c4c10852 0x1c421485e9144e 0x17a6258804d0982)) (q (w 0xd46f585ab1ad9 0x53a322cc610da2 0x247c173885f101a 0x126471389330d46) (w 0xb04529864501f2 0x2efc45086431132 0x157425f85250da2 0x35b225fc7270aca)))) (q (q (q (w 0x159631d8333076a 0x223439384bf1116 0x13429284b10bd2 0xc4c1778900809b) (w 0x12c604f804d122e 0x12fe04f850f0aea 0x3dec3438d071b41 0xbbc47b87b5052e)) (q (w 0x20ec4ce85fd0906 0x246426386bd0dc2 0x143c2588525097e 0x12c6026809f0982) (w 0x39d40fc8b7311a1 0x2a244d98643182e 0x1af437088391346 0x13404f896712de))) (q (q (w 0x159225fc4b102d6 0x52a2b2c7270a4a 0x20e44d189b305de 0x1c9c2b28c590dc2) (w 0x12c40b5804d097e 0x9b430a81108297 0x13243e841118cd2 0x38c3f1805d1486)) (q (w 0x3c2c17788f70b46 0x7e4463811108be 0x39d473983c9079a 0xf2c3218ba3182e) (w 0x268c54489b31056 0x1af437088391082 0x247449089190a4a 0x5ac0a58917121e)))))) (q (q (q (q (q (w 0x13604f804d0962 0x1c451382ed1201 0x52e026809f112e 0xc2c241856b0829) (w 0xc2e07b883284db 0x10566fb8d7f1285 0x2abc1eb81451b75 0x120c6fb8943082a)) (q (w 0x1c8c29286d10bfa 0x105626081459962 0x9b6391852504d9 0x1ed40e781fd0e2d) (w 0x28841368745067e 0x1341b38723082a 0x2312136c14b0a4a 0x39dc09180ef05da))) (q (q (w 0x374439433f80e2 0x290c7848e771196 0x10562928349069e 0x3a0c11d81cb0559) (w 0x3c24513807105c2 0x37f468d81f900e2 0x340b7855d05da 0x105419f852506ce)) (q (w 0x48c0778af68477 0x222a11dc23b00e2 0x18943bb8a1d03be 0x1c1a4834b069a) (w 0x3ad451242ad913a 0x6ec433829106ee 0x1b8c2a085950316 0x117c15689af1b6a)))) (q (q (q (w 0x39cc1e688870222 0x2e8c1e58c170f46 0x267454489b31056 0x20ec41c88410f42) (w 0x1c36886e1108a 0x168435e889d0a4a 0x8ec44c88a10c86 0x4460a5804d04da)) (q (w 0x4440b58145019d 0x4a088c4c10296 0x132a0a2c46f08f2 0x34a20a5c109079a) (w 0xf345b241bb8926 0xbc408841098212 0x17ec131404d809a 0x27c26088970223))) (q (q (w 0x1304088423b809a 0x1914721426d809a 0x2234156c727174e 0x149416086d104da) (w 0xcfe176804d0476 0x96a1e6c72707c1 0x7b41f0c8df0d62 0x1494136888b082b)) (q (w 0x8ee026833f0476 0xbbc48081ed09b9 0x9b6178809f0dea 0xab219fc41511ed) (w 0x1b44177833f079a 0x8ec1368525021e 0x13611d82f1009a 0x246c3ca81110851))))) (q (q (q (q (w 0x226c04f89690982 0x2412088c2ed009a 0x226c0388111144e 0x343c1224111809a) (w 0x1abc3788d65142e 0xbbc482833311d2 0x25a429286d10e4e 0x8ee088804d013e)) (q (w 0x13411d82f11235 0x3234703404d8222 0x13444b8d030206 0x892088c09f122e) (w 0x245c088810f0892 0x2402088c09f009a 0x27c08882ed1f0e 0x11544a1409f809a))) (q (q (w 0x1c8c6588df70906 0x3b52088c5250da2 0x8ee35886a70bea 0x8942fa81110469) (w 0x44604f804d0982 0x9b63898c6705b9 0x9b4439820d15c1 0x1ad43588497076a)) (q (w 0x38546c486a70d5a 0x1ed2106c5250da2 0x120c196426d847e 0x2a6a156c5f50e46) (w 0x299c1fd846d17d6 0xb761ee820700ba 0x83407180f70fc6 0x1342fa82ad0aca)))) (q (q (q (w 0x836088809f0a4a 0xcb670a823b10e5 0x3dc41982ad05b9 0x149419680ef01c6) (w 0x44410682f10bea 0x8b204fc09f009a 0x136026809f0bda 0x21a204fc7370ef9)) (q (w 0x1f6a088c1a30356 0x2854093420d9516 0xf642fa85d8845b 0x9ce0338272855b) (w 0xb7603485fd1dad 0x1efa196c0f7181d 0xcfe00b80130032 0x25da1e6c495099d))) (q (q (w 0x7e428285d31012 0x134453289510792 0x262430286031ab6 0x212c4d984010a82) (w 0x247220ac9890d76 0x105c20589070622 0x141428589511176 0x10544bb8ca909ea)) (q (w 0xb8220ac9890d76 0x11261a48429840a 0x181c42589b30e3a 0x2a3448e44558c06) (w 0x22ec20b840b120e 0x13d4282850b12a2 0x10544be845512ee 0x262435d86070c02))))))) (q (q (q (q (q (q (w 0x3643b387be882b 0x3d04090882d024a 0x1804546831b1176 0x3e1c48344178c0e) (w 0x1aec22a8ca9082e 0x115620a896b1312 0x20347a1886d12e9 0xd240fc871d10be)) (q (w 0x241c15a899105ce 0x181c6548309082e 0x262435d86df0c06 0x11544be841512d6) (w 0x15041a48dd4882b 0x212c4d984010e3a 0x1b7c3018607082a 0x105e2a084d2882b))) (q (q (w 0x115636f82e50d6a 0x21b4258c67312e9 0x814536897d048a 0x2a1440686e10bbe) (w 0x1b0422a840110be 0x2fec48382bb03f2 0x180c4c882e505c2 0xfe225fc4150dbe)) (q (w 0x381c0388c93006a 0x174c2e683c90bbe 0x1e7a264c6050c06 0x24742ef85e30962) (w 0x241c36082ed0dc2 0x7e417386b3056a 0x2ef2258c6df0992 0x177c7838a171df6)))) (q (q (q (w 0x1b0417686e1123a 0xad415e82bb120e 0x81436f82e70d66 0x2a1440684b112fa) (w 0x12fc1a4871d10be 0x105620a86030c0e 0x29941a485410e41 0xbbc48344b185c2)) (q (w 0x132634f84ce897f 0xf6437085e312f9 0x133c3a58851150a 0x22ec4a8869f0a22) (w 0x1efc4c98d57165e 0xf447a188eb12ea 0xbc4483891d056a 0x1b7c3008ef305de))) (q (q (w 0x105444e89890d76 0x8441c744dd92be 0x334c199872705c6 0x241c48e82b50fa6) (w 0x84636f82ef05e2 0x257c20a889d09ba 0x2e146a283a289bb 0x25f41ec847907e6)) (q (w 0x177c2f385e3130a 0x3d0c47589750dc2 0x1bec18484bf056a 0x217442f89a5150a) (w 0x8444c486bb13f6 0x227430186070c02 0x15042b38563067e 0x8464af841509ba))))) (q (q (q (q (w 0x1b842f18de512f9 0x100435e885f150a 0x235c7a1855312ea 0xbc448e8c7d07a2) (w 0x22744af82b50dbe 0x2fc483433f92d6 0x257c20a8211067e 0x84618d8ae4817f)) (q (w 0x131219fc3d91209 0x10566af84410d26 0x205225fc27f1769 0x146c377848311be) (w 0xbc448944dd892e 0x3402688930acb 0x137636884dc8ad7 0x104a2bac2f11129))) (q (q (w 0xfac277897f03ea 0x7d671c84d107ce 0x7d41f3c5751229 0x6dc2b58483102a) (w 0x4fc1a1813d0b26 0x9942cb81bd0362 0x1bbc28d870f0e16 0x4f472783e6827b)) (q (w 0x165c0de81b70ad6 0x134c1f3413d8a36 0x15ac09e86990d3e 0x146c2cb81bd036e) (w 0x1bbc5268744827b 0xd9c2c98485039e 0x6c609e851b0b2e 0x1c3c18089b10245)))) (q (q (q (w 0x134c268869907da 0x4f4377849b1c9e 0x7d628d85970b26 0xc040a0893d0685) (w 0x1a6438788151d42 0x16dc5fa43e786ce 0x205475086b70686 0x1bbc204870f0e16)) (q (w 0x15ae17688fe87d7 0xfaa2bac00d0da6 0xd0c4d881410572 0x10243878ea10602) (w 0xf9c2ba84f10dde 0xd9c28d86ef0812 0x15aa1f3c4830386 0xd0a195c00d0656))) (q (q (w 0x2054750832b0eda 0xf9c279869f0e1e 0xd9c0d881c303ea 0x4f42cb86ef0812) (w 0x6c628d85930906 0x165c2bb81f514ed 0xbbc47f41f58a36 0x245444a8a3d0657)) (q (w 0xd0e006851b0dde 0xd0c1f3c49b1a25 0x6c600681b103ea 0x7d6489804d1229) (w 0x23f21a1c2ef1125 0x73c51e83eb85de 0x29346d144f19126 0x13c644984f1038e)))))) (q (q (q (q (q (w 0x13c453a876d1989 0x165c2bb86ef102a 0x120c24284dd027a 0x15ae0d8851b0b26) (w 0x165c2bb8cdf09e1 0x15ac3778a29027a 0x146c2c9848509ba 0xbbc44a413d8362)) (q (w 0x4f62b1813c8363 0x16ac38744dd8e4e 0x3447f44f18d3e 0x341a1456b91fa) (w 0x15d6368856b0362 0x28f42ba8b7b0e1d 0x137439386ef0a36 0xd0c2b544dd839a))) (q (q (w 0x1f1a1a1c00d009a 0x28222bac04d001a 0x13447e44dd89ba 0x327c55e89528b47) (w 0x16ae15a83330626 0xbbc2d145b78e4e 0x13444985b70b47 0x224c13c85a28b6f)) (q (w 0x38522d1c5b7009a 0x16de24a8f3b01f2 0x1da22e9c5670bb9 0x177624a8d130ace) (w 0xcaa2f4c56709a5 0x9e42ee889504f2 0xcae2d184dd0e4e 0x168c47f85a30361)))) (q (q (q (w 0x1f4c60f83708bbb 0x1c9c2ee8333193e 0x348431d43718a4a 0x177639383330626) (w 0x159c1bd8d210031 0x16dc15e8ef305ca 0x3ce42ee888f18c2 0x1c9c19583710dbe)) (q (w 0x327c4a9432b89ba 0x1b7c1f58371856a 0x168c19589491126 0xdc636f83708657) (w 0xb9405d83570285 0x50e36f82bd093a 0x16241d286390e21 0x137426b84d309aa))) (q (q (w 0xfae3938c610dbe 0x13c429484d70025 0xdec1f586ad18a6 0x1b7c47582e512a6) (w 0x223c0cd814318c2 0x134a0a1c4dd0e4e 0x1a8435a8b7b14fe 0x318436f81430d5e)) (q (w 0x223c1b880fd0e4e 0x50e19584a10e4e 0x16aa0cdcb7b18c1 0x6c447f427984f2) (w 0xcac006872704f2 0xce404841438286 0x3bcc6a283a68123 0x11b41e985e9140e))))) (q (q (q (q (w 0x8ca13cc5670dbe 0x159c6bc423386a6 0x50e74281428657 0x13221b8c699138d) (w 0x1b0447e43eb8d32 0x1a8c63844c98d7e 0xdc43bd870a89bb 0x13ac2b9437189ba)) (q (w 0x1c82275c4d109aa 0x16f2278c54f0c92 0xb922c4c3bb0bf6 0x21ba2d1c6df1eae) (w 0xd744fb45ab80da 0x1bc4193839e8b6f 0xf0429184b4873f 0x18160d08d988bbb))) (q (q (w 0x181e35486b5099d 0x18561d283a7099d 0xb62312c0011229 0xb041848317142a) (w 0x18ee0f382208c73 0x2ef2142c1bd0509 0x8141138d2f00ca 0x1344a546459efe)) (q (w 0x3a41d6468b801a 0x48c0f4837f0142 0x290c6978ec91b22 0x38d41fc89390096) (w 0x1c42fd83bb018a 0x19ec01a83fc875b 0x1e7a33dc0690456 0x33c415a83d11aca)))) (q (q (q (w 0xade42d82b68e0b 0x1c3e47f804d0ad5 0x2cea2b0c7df0ac1 0x111c51647658d7e) (w 0x1da655d84a88ecf 0xa4a3b6cbcb13f5 0x1a246b3409f813e 0xa4e2c08d530fe6)) (q (w 0x172a344c6df099d 0x34fa1e7c5cd079e 0x15047ac477b89f2 0x1b94380866a8efb) (w 0x1c0630985e10c86 0x165a3b4c6bf0ed1 0x269465545978e5a 0x1b6c15647919076))) (q (q (w 0xe9c1d284d48f2b 0xa0c32e47bf8dbe 0xf3a2eac5d90baa 0x19763dd85d98f5e) (w 0x12d23e8c08d0669 0x2b7467547db8db2 0x1f7e33085df0bce 0x179c3ef86d719d5)) (q (w 0x20561e88f428fbf 0x12d240cc2ef108e 0x144c323482d8daa 0x1bfc33481df0dce) (w 0x20ac6ef8f5511f6 0x20ec420899d134a 0x1b8418d86130d96 0x6c22f85f5103e))))))))) (q (q (q (q (q (q (q (q (w 0x1c449583f507f2 0x1f942f382ef1c96 0x1f0436584b50da2 0xe941d18399105a) (w 0x101c2068413074e 0x32545ee8e4a8733 0x392a323c2ed05de 0x1c0c1778c951b5e)) (q (w 0x14ec370883b134a 0x1f942f386130c8e 0x1b5436884b30f82 0x101c20684130d72) (w 0xeca259c39909ea 0x34342ba853b01d2 0x101c20684130f7e 0x35f43e046478732))) (q (q (w 0xfe422f85df0bf6 0x3e4363807107ea 0x191c74585270fca 0xe9c1d283a30976) (w 0x12cc1cc84f50582 0x12ce2fd8adc8733 0xe661d283990fc1 0xe9400085e50fc1)) (q (w 0x103420987bf1a1a 0xe661cc87c7080e 0x184c5c489b70dfd 0x12cc6754647934a) (w 0x13d4370883b0c8e 0x1aec3e386d9096a 0x15d43ef87e50002 0xe9c1d183a90cc2)))) (q (q (q (w 0x103420987bf1a1a 0xe661cc8847080e 0x3bfc2e0825d1725 0xc741588a2c84bb) (w 0xea62898501061e 0x12ce3508699145d 0x2b722bac2030441 0x1bea2e0c3f31dc2)) (q (w 0x191e257861b063a 0x23ea365c0ed0975 0x1b943a58f050752 0x26cc41d89a50c26) (w 0xea6420882b1072 0x35dc05e8da91165 0x17f476446e785b2 0x66437382fd1e5a))) (q (q (w 0x10dc7ab878b119e 0x16452182e70692 0x256415a84b30406 0x2cfc45946e79292) (w 0x1d0442181590fee 0x2bec2f186a70dc2 0x1fec7bf895d0ff2 0xad452a82db03d6)) (q (w 0x256c4a486bf12b2 0x278470e4159893e 0x5643698965132a 0x1e2c467834f0332) (w 0x225417688ff06ce 0x5664a4895905e2 0x178c45985051c91 0x3044ae81ad12ca))))) (q (q (q (q (w 0x5642138f870ff2 0xbc444a849f12b6 0x25244ac82ed11fe 0x36c07587fa8183) (w 0xbc444a80c102b3 0x36d2060c2ed11fe 0x1b843c588391366 0x257421b85e51eae)) (q (w 0x3e1c173834912c6 0x80c02c8a430dce 0xbb447f82b50182 0x1afc4ac82f1112a) (w 0xbb447f8e9f1292 0x36f2060c2f1112a 0x12cc0ac443781de 0x1b9e15a82d705aa))) (q (q (w 0x290c3b78ca70ae9 0x381c0e580db0ff6 0x15d60388e771d06 0x22cc4ae85111bad) (w 0x2c4a4805116be 0x1943738309056a 0x2da44b289c912b6 0x3cd44b140518aea)) (q (w 0x80c5218e030132 0x49406d81cb0ff6 0xeac03881231396 0x20e44ce8a890b66) (w 0x178c2d086e11076 0x256c35e8f8712ba 0x1440ee81ed03d6 0x225417688ff06ce)))) (q (q (q (w 0x1fea028c0c105e2 0x1fea04cc05f00aa 0x28a060c05900ca 0x1a545b5405780ae) (w 0x1b1439d82cf0d22 0x1a5628485868aeb 0x8e412a82610f0d 0xde01b87928dcf)) (q (w 0x23ea381c56d09dd 0xaec12246918d22 0x3994268473b92a6 0x138c22b83c08edf) (w 0x1b6c24a8aed09aa 0x14bc28f801288af 0x1b6c1ef8b808f27 0x1c1636f87048f8f))) (q (q (w 0x1f7e11c8a9f1dc9 0x31a23f0c6d91a91 0x1ca4519481f8f16 0x21662d28910905b) (w 0x81466382bb17dd 0x1f8624c87e090e7 0x13ba018c25f0061 0x1a44167425f8ac6)) (q (w 0x201c401874910a6 0xb3e30986c71bbe 0x1b2a348c2a70445 0x147c25c46cb877a) (w 0xff423b863c8e93 0x182a31ec3bf12da 0x2dc1d2460b8db2 0x18c452e48038066)))))) (q (q (q (q (q (w 0x280c34c84d4900f 0x16c4234853892a 0x1014207853a915f 0x247e2a58d2a91d3) (w 0x24ce61f83d30025 0xab44238af51639 0xb7c78386db0ce6 0x309c44486cf0b4a)) (q (w 0x19842b582ad8bbe 0x11442158e0085bf 0x26d4798456b89c6 0x11fc23a8e00928b) (w 0xa1e143824488eb 0x1e0469886eb16e9 0xbaa23fc7b10f5e 0x172c0fc83c914f6))) (q (q (w 0xd2468d49778b9a 0x150435a81f905ca 0x25f626884d51332 0x197664d8ccd0cb9) (w 0x3e24c7c93309a9 0x7e425849af801e 0x7e453244b19a22 0x150426883c90ba2)) (q (w 0x11f470049b18962 0x994143447388e6 0xa1e17e86870d0a 0xa9c1ca83970906) (w 0x24145e58f308d0b 0x1304387890d0d76 0x15740c188c4936f 0x285c18089d50a82)))) (q (q (q (w 0x117c1ca83910516 0x269454b86fc938f 0x166c2a089fb10ba 0xd241c889c70612) (w 0x242c5668889136e 0x243435d86e50d0a 0x1c221c8c4c10e1e 0x1aec482890b1112)) (q (w 0x1574260870f121a 0xc2468f814c8d0b 0x1d7c4d286fb0df2 0x19044fd886510ba) (w 0xa9c7928f7b0c22 0x23142ae81070d0a 0x71c0de888b1152 0x1aec3728391039a))) (q (q (w 0x536260870f121a 0xe460388a730249 0x184c342ce351205 0xa2c336866b08be) (w 0x1b545fd8e1e936f 0x23ec37d89030c22 0x1b944db838d0612 0x6f41a4890b0d76)) (q (w 0x167c1dd85c0936f 0x7ec2e885cd0792 0x165422f866d196e 0x3d642a08acd0dca) (w 0x1b54485890d120a 0x23ec5e1890309ea 0x20ec4d2800111fa 0x1dac420882b1512))))) (q (q (q (q (w 0x241c7ac855b0f76 0x23e441c89b31ce6 0x242c48286e1083a 0x1b9435d8889159a) (w 0x1706260870f121a 0xeec36a859f0b71 0x184c30d89030482 0xe34145866b0c22)) (q (w 0x4242e0830905ee 0x23140de89b71116 0x3d641a4855d0ab6 0x26cc4158e730e3a) (w 0x20e442089a51512 0x241447c86e11076 0x1c3c48686bb0dca 0x23f4566890b0982))) (q (q (w 0x53439488890002 0x5362e98e008213 0x185c51282491bbd 0xa9457742498d7a) (w 0xcd41058bba8b83 0x26de1f188e68ba7 0x1414362848d1a95 0xf645d18904938f)) (q (w 0x1a3c6a549d58792 0x22a42858f1f1352 0xd746ea49e18d8a 0x27de2a08553118a) (w 0x1e2223fc47f079d 0x11e46c74a098cae 0xa6c60a8116943b 0x2ee15f80ba822f)))) (q (q (q (w 0xa6e36a85dd1c01 0x2dc26984ed0d6d 0x12e422b84ba89db 0x1b6c36a849509da) (w 0x18a459144578b4a 0xf642b583f28bbb 0x15ac2684a219982 0x19dc1154a2787e6)) (q (w 0x3bcc20981ef12da 0x398c23c83ed1c02 0xeec6e88a2707b6 0x1a477988468cef) (w 0x289c1ed867707fa 0xb9a33bc3bb1ba2 0xff445e82131006 0x138c2b584cd1c02))) (q (q (w 0x398c51383db0cee 0x3acc6e88a211112 0x322233bc5df0776 0x19de24a867713f2) (w 0x393222bc01108ad 0x211c1e284bb0066 0x1b5424a8457136e 0x10d42f785b8878b)) (q (w 0xf1470083c1096a 0x385c2d286d5092a 0x22221e2c6db092a 0x134438744578906) (w 0x2886227856b136f 0x1c3c513c56b07cd 0x2886510842b1c02 0x34ca517c1ef1911))))))) (q (q (q (q (q (q (w 0xf9c47f4a4b833a 0x1aec2b584a9091a 0x1fc44f4842b0a6a 0x23f422f84f50b0e) (w 0xf9e510890d1202 0x28842158a270a69 0x23fc2a58996944f 0x268c1f38113144e)) (q (w 0x13d422f85870fde 0x44e44588fd1202 0xd741c687d10309 0x23dc0c988c5054a) (w 0x222c0d3886f0352 0x14d427481130316 0x28842b585390856 0x10406a41139202))) (q (q (w 0x129426289970042 0x1fbc4f489a30952 0x12342a5857d0fe2 0x35468988fe81ab) (w 0x1aec2b584f508be 0x51c4808a21121a 0x14d42728113021e 0x23f451085390856)) (q (w 0x163c74180b281ab 0x2fac1ca40b381aa 0x120c61386831e36 0x163405988f708da) (w 0x2ce06a84570b1e 0x3562368e6f1c01 0x10ac28c846d1c01 0x2ebc3f741138166)))) (q (q (q (w 0x1b542d28adc830b 0xe562ef8c270776 0x21bc0d081850b0d 0x240427a851f1152) (w 0x23fc0898395090e 0x28842ef80b30cee 0x16e20c2c45f0856 0x1e7c3a5861117f6)) (q (w 0x1fc44d28e7b0bbe 0x240436a83bb0b0e 0x23dc1d6874487cf 0x121c43781a107ce) (w 0x22a40c28c891112 0x243427a845f0a3e 0x19dc08989011442 0xe5444441138166))) (q (q (w 0x2cc0898e0108de 0xc82059ca210856 0x240437088430fee 0x117c700846d0227) (w 0x243435d842b09ea 0x330447f80b31442 0x146408941858ad6 0x117c66088ff030a)) (q (w 0x2cc35d856b09ea 0x133a089ca21121a 0x3541ec853509ca 0x23f400088ff0db6) (w 0x2884215856b0226 0x139468940d58166 0x13442b5842b1266 0x146423941138ad6))))) (q (q (q (q (w 0x19b41468e9c830b 0x32cc4378b750c32 0x22a423a890b159a 0x24042938519030a) (w 0x20ac3a582530642 0x21044d289b30fee 0x1b8441d88391086 0x447e86e51786)) (q (w 0x354482811311fe 0x288448686bb0166 0x13d422f890711f2 0x3324148899e8167) (w 0x240c43786c30c26 0x2cc22f88df090a 0x3c2406e839881ab 0x12dc25a87450966))) (q (q (w 0x179405980d50756 0x2a244d9853c81ab 0x2f3c3b441138c86 0xe562338ac6830b) (w 0x16bc2d986651b99 0x110c27a84b50756 0x6442c285811d4e 0x38b424a86771152)) (q (w 0x316448188f90da2 0x2b5a1f3c90d0e1e 0x115e65d86230ca2 0x115c278864b08d1) (w 0x9462d785b304a2 0x22a222bc5fd1cfd 0x141c27988c50266 0x16142c385410aa6)))) (q (q (q (w 0x13442b688c48267 0xf647c44469832e 0x1c62259c70f08eb 0x27e2272c725182a) (w 0x3222274c70f0936 0x35ec70044b38966 0x287434386590166 0x177c392811709ca)) (q (w 0x1c3c15684b30c4e 0x381c0af81d289e3 0x1d14689856d1d06 0x380424d86ef0e26) (w 0x2cc23c846f090e 0x13c447b86270d9e 0x1c3c25982ad10fe 0x14d66f6874482bf))) (q (q (w 0x14e62a9834f0e41 0x14f632f82830a69 0x13c447b840f09d2 0x12cc313815f0d02) (w 0x13a62ef870f055a 0x189c4b688c30d11 0x116c259870f055a 0x1a0427489331c02)) (q (w 0xab4259862702be 0x14f2274c5df0e1e 0x13a420282ff0b4a 0x1b3c2ef815f0d02) (w 0x1c3c15684b30c4e 0x38020afc4f111ee 0x25b2274c56d0ade 0x1c3c15684b30c4e)))))) (q (q (q (q (q (w 0x2404337813c8a7b 0x135c700456b8e1e 0x24042b5873d0a52 0x3cb4378867705be) (w 0x57c38782ad0966 0xedc10d83fc85bf 0x380210dc479117a 0x74a259c9331b16)) (q (w 0x3a0c703884701b2 0xaec2d1874511d6 0xaa479682df0aee 0x23dc0af853d053e) (w 0x57e38782ad09e2 0x211c06c825f03a5 0x23ac7418e070966 0x1b7c15d85a30436))) (q (q (w 0x3cb4154829f0bee 0x337210dc071054e 0x25b410d416182c2 0x45a10dc6270e1e) (w 0x398c61241178e4a 0x1d12156c70f1ba2 0x45e08b88f70436 0x3d244c58af11265)) (q (w 0x231444588a9090e 0x6640d481a310de 0x24042fb870f0356 0x36a210dc11710fe) (w 0xb9445485410692 0x2f440181611de6 0x3a0c703884703d2 0x25b411581fd1926)))) (q (q (q (w 0x14d403886df1d92 0x189c367870f0e8a 0xab447e84c90bee 0x86c08b887f1202) (w 0x86e010839a82c3 0x196470080b3015d 0x1c942728a1d0d0e 0x17dc08b816111ee)) (q (w 0x3012057c6cf0c4e 0x34cc0c888c509d2 0x1c9c48084890a0e 0xe2460a837d066e) (w 0x102437787130e16 0x117c47b870f081e 0x114426841178166 0x5863878e011266))) (q (q (w 0x21bc3898f0f066d 0x11dc23d86ab1202 0x57c08b816105fe 0x23f422f80af0d9e) (w 0x1c3c0598dd10992 0x190421c8acc822f 0x26cc4158c31055b 0x154c37088391082)) (q (w 0x22a419b8af1118a 0x374426486cf02be 0xb7e057890b0e1e 0x20ac33489f91599) (w 0x57c38786e11082 0x374426480af1216 0x5841bec70f0936 0x2cc08b8611085a))))) (q (q (q (q (w 0x27f40a6411788be 0x5363878727027a 0x23140b0c4e909a1 0x1c3c057890b1606) (w 0x1a8c35684d88713 0x37fa1cdc6cf0e26 0x184431a866b06be 0x13a40dc80910736)) (q (w 0x1b84420882b0e1e 0x13663d489048873 0x154c38d868d0cba 0x23e46418439118a) (w 0x26cc54484c1120e 0xe2443782ad1072 0x242c37088430fee 0x2404264815f015e))) (q (q (w 0x374447e88f7029a 0x61a21cc1170e1e 0x23c1cd863506be 0x64c04888c509d2) (w 0x3d2444584390316 0x3804499838910de 0x1b8442187f7022e 0x13240af814d1202)) (q (w 0x23e47b870f1ba2 0x173404081f916f1 0x7a419c83270c86 0x16f40178713120a) (w 0x10ec355859f0b4a 0x2a2431982ff076e 0x2bc48586e11072 0x1c3c6e884c902be)))) (q (q (q (w 0x644149402f8d9e 0x23405340818aa6 0x2cfa046c2990372 0x23446281910aa6) (w 0x1fdc19c8c15066e 0x57c47e86e11086 0x23dc3878dd10992 0x1a341e784d8811b)) (q (w 0x1ec426085530e36 0x24647c89070f02 0x2a44012813f1669 0x23142748af10372) (w 0x1194230828b0122 0x18d4156837d0cd6 0x2a2404687130c22 0x210441588391366))) (q (q (w 0x57c057890b0dc2 0x1b3c47b8dd10992 0x1bbc387849b09b6 0x119c78782de804b) (w 0xbc047802510de 0x23f4264814d1202 0x242c0af870f1ba2 0x9608b88f7015e)) (q (w 0x21bc462806d1399 0x292c0d081911116 0x13d447b815f1a66 0x147426485211152) (w 0x86c252402f804a 0x16942ea408d8eca 0xf3c48286db07b2 0x57c38784c1055a)))))))) (q (q (q (q (q (q (w 0x1e043d8840f015e 0x1a4c47c890709b6 0x11844f48a89011a 0xbc41d883908ca) (w 0x22a447e84c90dc2 0x241c26d85210a3a 0x9427a85a902be 0x2412017c0af1216)) (q (w 0x169454489b308fe 0x1b8417f88390b3e 0x23e425086bf0a6e 0x1b3c0af84c1120e) (w 0x119438782ad0aee 0x236057890b08c2 0x38a41dd893307e5 0x222c3f4886e811f))) (q (q (w 0xedc6998a4b0342 0x57c0a38537011a 0x23f4264857709ea 0xfea046c70f011e) (w 0x24cc1c4886f00de 0x1fdc04688a90a66 0x13240af86e11086 0x12a2046c70f011e)) (q (w 0x232047c4a50436 0x960128117005e 0x94017c1431201 0x12c2012c5fb11ee) (w 0x1b8441c8a891366 0x2360af870f0992 0x2463878c251ba1 0x2c1c3498579011d)))) (q (q (q (w 0x338c38d8c9b0cba 0x23e641865d0d1a 0x29e05782ad0e1d 0x1a4c26783c90b95) (w 0x159c26841178916 0xeec0468904827f 0x16ac7a483f50bda 0x1c3c67c8b9d10de)) (q (w 0x94057890b02be 0x15ec5ba408d814e 0x23c1b9866d0d1a 0x44c3fb882b0b96) (w 0x21044f48a891366 0x1b8441d88391086 0x24448288fd0992 0x23e41e483d307b2))) (q (q (w 0x57c38784c1120e 0x2bc48580250b52 0x316a047c6f5014e 0x380442086ef1056) (w 0x1324238847b0dc2 0x117c05988e710de 0x1c3c67c808d173a 0x29c48586cf02be)) (q (w 0x941b380af0e62 0x943a28901011e 0x25dc19f84d0811b 0x1a3446285690dbe) (w 0x1c8438d8349069e 0x1b7c67d82ea811f 0x44c2e8834903f2 0x2a241e483d9120a))))) (q (q (q (q (w 0x26cc047854109a2 0x132437088391512 0x94053808d1c7e 0x57c38780af1216) (w 0x2362a089b6804b 0x1c3c0468e0b13a9 0x9462c890302be 0x6dc6368900811f)) (q (w 0x231474184af0cda 0x1d141a6836f0dd6 0x1c8438d8cd5171a 0x267441288610492) (w 0x24144058a89101e 0x241c47c83d913aa 0x94481815f0e1e 0x25f44824091811e))) (q (q (w 0x19840128903046a 0x244053c70f0dbe 0x2b341ec80a68123 0x246330870f0122) (w 0x29e4548f1f0ec9 0x1c3a057c0671b59 0x61e0c5814d91c6 0x11ec6a78057074d)) (q (w 0x275426884e900f6 0x21bc43e88391512 0x64c0d388a9118a 0x57c0c3888b033a) (w 0x1c3c24e80251206 0x2bc08f40578316 0x1dba0c3c70f093a 0x24cc0c380e5078e)))) (q (q (q (w 0x125424d80251c02 0x704387849d015e 0xfd20c3c09111ee 0x10c421680e51aba) (w 0x61c29987131996 0x198401283390382 0x1a7c356809111ee 0x61e387849d015e)) (q (w 0x5340e48f2f10dd 0x57c0c388a90a0e 0x24447b802518b2 0x15c387849511fa) (w 0x57c55380a6829b 0x23f4245802518b2 0x232053c70f092a 0x2f479185331266))) (q (q (w 0x21bc2548581038a 0x198462c8d3308ce 0xce424d848b0d5a 0x1fdc41d89e911ee) (w 0x534053887d1086 0x57c048869f00ae 0x125447e80251206 0xd4031408d8e1e)) (q (w 0x117c0e28f2301fe 0x23c588858510de 0x1fdc04684f513aa 0x21f441c88431512) (w 0x15c0a680a70672 0x1984012890302be 0x1a7c356809111ee 0xbc3878495093a)))))) (q (q (q (w 0x1972017c09111ee 0x27545c340579906 0x1c3c43e88391512 0xbc012890302be) (w 0x18e20289b8805f 0x1fe1dc807f0875 0x3adc79b8c2306ed 0x161427b8cd51a2a)) (q (w 0x9d404b85410b02 0x273c66685cf03f2 0x267454489b30fee 0x20ec41c88430f42) (w 0x24040d586e1108a 0x57c48388f9164a 0x16841e983c918b2 0x9448183d9120a))) (q (q (w 0x38a447e841910de 0x211c097875111ee 0x11e4316853300fe 0x2bc4499802f1216) (w 0x1d1203fc70f07b6 0x1d4447b807f035a 0xbc4858af11266 0x19ec774407f8e1e)) (q (w 0x314c27784b30066 0x17f40388e071de6 0x1c3c3a286df1a26 0x164a046c02f1216) (w 0x24043378483125e 0x47c02f1216 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,106115557105821),(2,869298092913451057),(3,548888),(5,959366238378950809),(6,16979255381),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(18,139103590318132),(21,13221699717),(23,139100301434932),(24,108312969576589),(27,120960574595205),(31,108209708009455645025157143),(35,127557309071495),(36,16980598956),(38,16980287575),(40,14362001473),(43,32705024220259803067879527145844846429849164202016),(49,123160269267102),(58,3166850113202627106908418604445470220431294481),(59,62870636594536924620849285),(63,76471900705501986340077620),(64,4058752123909836103709),(65,869294244556415124),(66,130302598054029),(70,9335124480066218106932),(71,9335052413676087410740),(73,131956898783367),(76,7895895594564756512854),(79,32038895664264827462058000),(81,62870046294216368882516103),(86,140750441676957),(87,116008745582729),(89,121510062096436),(93,945858736420978835),(95,876630),(96,963854442695827542),(98,1044962122512638105),(99,954848886466486293),(101,131956899356846),(103,1035953268822188056),(106,37388858054694326246545332785098793012),(126,954862087519273109),(129,127008895303815),(130,140750441652377),(132,70126184053338429637451828),(133,1139543209829449916),(134,37783433354946641343717405),(136,702640713217089569),(137,15237519568823499931710),(139,886439425257561279649062641747),(141,633898146455062669634592882864),(153,479159115462222029193280975593830080741408),(155,986386185466314899),(158,1153060607929049303),(159,123709488226502),(161,16980385985),(162,132505782591621),(165,12618036868861837647879),(167,13208620941484076343320),(168,16577765509),(172,7896021699202881994838),(175,139100301369396),(176,7933018794882822823988),(179,106115624312989),(180,132506252222621),(181,131956832239721),(185,131951194349680),(187,4612109403525766094877),(188,123155503644737),(192,7708226811039982178460666096820289),(194,4612154443371874058260),(196,16175128774),(205,140754468479165),(210,1139543211976663193),(216,117657945423925),(221,1540282755445891091),(234,8301926651458902425664),(235,1616859344019447902),(236,1157531218247622792),(237,74357793388417197140197542),(241,1315079681447600132),(250,1139528366354497600),(253,161631296610310),(255,1085495065290276999),(256,279807698175895012607363776544),(262,4259926914285942550046510957856204478539399199),(264,2535603292888472296343973581291549),(267,1026926280304304192),(268,1085491218207907997),(270,132504104272007),(271,1139534413736353945),(274,1139537711398584407),(278,5903647229102472462364),(279,74357498236005666159640711),(280,139102516387987),(281,1720442135448510495),(282,1966311),(283,1769972931565568044),(285,15503876231),(286,105563317248024),(288,13208337187768711503919),(289,881516070503235683983752314957),(290,12483674284),(292,13578406981846893895725),(296,19185005269790302515587143804598583485598313970878883987701818),(300,66800826099900788803485832),(301,125909249728676),(302,4949474988141426546028659145416852),(303,135255031505111),(305,76473118415829319271751833),(309,123155503644725),(310,9445872508950931792053),(312,1108018014988288207),(313,14295441541),(316,127558450077903),(317,105015844151468),(318,1040437628741451942),(320,1892484),(322,132506252222623),(323,77380144830929270763659440),(327,13208765033582005379110),(329,4058752123909970821152),(333,567044548113797287115417354292),(336,5756068777312087449624),(343,945843343459516563),(344,115465993126336620609208367),(345,1013422629388877957),(347,1098984424098611348),(355,37782695435645196773670965),(358,881448370804924729788666912789),(359,309519165776233357734404456468),(361,125359158239381),(362,103366241058964),(366,132502963724421),(368,1556646),(372,99517413433477),(389,64381978300462753186365464),(393,139104395731125),(399,1153027619224281241),(400,1585320401323090000),(405,1153045214095073440),(406,1031441424804364421),(410,106115557081245),(411,1139514613868953628),(413,103915996954781),(416,116561118134325),(417,1139528365549748311),(418,2535576054278599099717986134999084),(419,135256306262164),(432,269902967459890680502558244892),(433,2251617368972795316747496375877660),(437,13245325257006199382081),(438,4612122915425703477313),(440,9445872506202152952006),(444,1720443783441145927),(451,14094852772111974023247),(453,15237519568823500128294),(456,810732052009189428),(458,106389641527148872808505361),(460,80273342496881),(462,262474421489161483201370275844),(463,76471679389624492671361171),(464,815235655193903188),(465,108311694327940),(466,109411205955716),(467,116008275722372),(468,933444572722481283835892351005),(470,1031447474333196441),(472,1459212464192790532),(473,684627416702812213),(480,1031444175731146949),(482,8523427204580276338740),(483,1026937276964839556),(485,108203030288100962368938063),(486,1108007568553976006),(487,886463599641382996314285588558),(488,135252883775669),(496,125908847075492),(498,1035945575865442438),(499,266422982018174519690863621473771671210479859536396319),(501,134705074331846),(503,1062975419496824969),(511,1513271053555212304),(512,25636462686),(513,15053020595190753755202),(515,112709740839044),(517,117110941655193),(518,113809252466820),(520,1080990367291875392),(521,120406322233476),(522,886468435123296013549608493126),(523,135254360342623),(526,933444573054567718107344601165),(531,1433759),(532,1892542),(539,959370086871089305),(548,1892415),(549,105563317338165),(553,1080990364607520792),(554,14429962335),(555,132505111396505),(564,542282724275522201175669874705),(565,831929559901757939104627564577),(569,8892344073304956895284),(570,1892567),(591,15369412756),(593,1031441426616467592),(595,1531274456545656852),(598,127554490237063),(599,1842030525603495980),(603,120960574849172),(607,1153027619224346784),(609,8301917644259647684672),(611,1035953271506542656),(612,14228553845),(616,14899929286),(619,15101255887),(622,16846086342),(623,12544308439912179998740),(624,1891562427138105370),(628,8228216242956611608628),(629,9076807008792956420254),(630,609140252142318315476731732115),(631,135254830178519),(647,1157564208629153856),(651,1032477055450162667136184107085),(661,124809201172684),(664,1044962120096333960),(668,1720435537305149471),(671,12953313433),(688,2150173131189928875084353894891550),(690,116561118134297),(693,9335038888578990735412),(696,114852565098911131977089069),(698,37782326446705681499455508),(703,9335151509363181977757),(708,129757741752484),(712,9482639885309171630216),(715,76171182086308995305832608),(716,34156139369264188121022502),(723,15436906723),(725,810732054760554512),(731,118210453455007),(734,1062977070777794724),(736,1044941227429077125),(737,12544348967910376710169),(740,14130701413602044723238),(745,589329281287218245235977199761),(748,983032594112199574789814927438),(749,15973802199),(750,9003096602489420095684),(756,1108009217821393103),(757,77380587377115861690359832),(760,1080989267780247616),(767,8043730788922128744582),(770,37782769222625337754755089),(771,122060220711091),(772,115461492373013352810209311),(773,120960574726291),(774,16980123837),(775,4612077876679644028959),(778,9076798001589674623108),(781,309519165997544756919495245870),(784,2271899778577775274351287710793772),(785,13429788193594314162220),(786,963875880353570880),(796,604169449632333145829630550077),(797,792728653314195589),(798,76171182117838041323208837),(799,1135037413527748780),(802,127558852313241),(803,37363872916020383205422857533858124810202204454941),(809,945896811228035281817214500927),(813,115465033819078095549456471),(815,131407076245678),(823,9482765963555997745204),(824,7748514366741540756574026067214458),(825,1139538264443338925),(826,127555161415844),(827,968391029953470516),(833,131956899356863),(834,7859249823089077026868),(837,139103254085719),(840,1085495066498482340),(842,12987070831176628936736),(843,15385134060406556999730),(869,1098995421160874117),(883,9445818460808271995045),(884,15089819494548301324294),(889,138555311210682),(891,9445602263833345523871),(895,1711436585126035516),(896,4612194981816908087344),(897,135254628819103),(898,134154848575669),(899,75564874335436931207626906),(900,522479686162112606),(903,139102583685172),(904,1153060608667254972),(906,12618009843414641926169),(907,16174596241),(921,815239503753126021),(922,1135013221788254238),(923,1751958533056086060),(924,74357830281905344559308966),(925,135252883652780),(927,1842008532686258180),(928,945855437886095507),(929,1878069771875614780),(930,12080840769),(931,1153027620096827559),(932,9002997513400737833108),(933,208915598770268),(934,99516540985491),(935,3252501),(936,1139543210634780829),(937,9445872502353861918877),(938,484615261968264804687519521416206908497952),(939,13208422761659592663110),(940,3547417),(942,3547421),(943,3547423),(945,3252517),(946,12544222866021097381908),(947,2150170653798176453410861072367660),(949,3252519),(950,563013732478550110),(952,3350823),(953,125907034873992),(954,1769946542883889170),(955,3910970977696532979718),(956,1819512527466643500),(957,14020088509751603503195),(958,1720497661591560295),(959,14352044320389790793794),(961,14794766178158820032578),(962,75564985015901373330612378),(963,77380144848956866029813934),(964,633901471333153050184327233708),(965,117658348167263),(966,122609909473438),(968,1697925786579542076),(969,995412629462950021),(970,127008761372838),(971,7121298999746992775313),(973,1134991228535906428),(975,12953575596),(976,3547457),(977,14093821435702678134815),(978,815247201072816281),(979,1040455223410417817),(980,15504023767),(981,3318085),(982,418872699906048006),(983,3252551),(985,3318097),(986,9445872508950931742894),(987,14942340130748496445506),(988,126035018123768025208995866),(989,14610298737421724516418),(990,1612345298226036774),(991,118207298977924),(992,1026900988382969956),(993,1098977826558943380),(995,1040455223410835663),(996,3579082729299630088217),(998,1044934630493560965),(999,1535796200195457084),(1001,139101174489269),(1002,7121253947805786996788),(1003,14020088513050473570349),(1005,990909030104334517),(1006,33249297426094277419196438),(1007,72846340956973885868581029),(1008,117111143178387),(1009,864771401797632064),(1010,1134987379439861884),(1013,113260906021007),(1014,1080944183911415920),(1018,279807698323500492044639010848),(1019,3514721),(1020,10738671764),(1021,963850593599782998),(1023,15385052987366054699085),(1024,3449189),(1025,896314743211597958),(1026,37782769240641937435402317),(1027,9445818460806594298029),(1028,3121511),(1030,3449191),(1031,3481959),(1033,9335137996365679403184),(1034,135255299727541),(1036,74357387384360454644072473),(1037,2271904730338006202848682145497134),(1038,3006791),(1039,64683361083517087601360928),(1041,277332120402588641210264829996),(1044,114852565098911131977130029),(1045,3481969),(1046,1085491218207981756),(1047,1085494518890414276),(1048,15237560107816880586802),(1049,684627416702812184),(1050,7084252354570109820981),(1051,1008886589873487968),(1054,25569427560),(1055,12544348967910376710164),(1059,810728206269186100),(1060,657604719426961424),(1062,3579082729299630407712),(1063,15503728812),(1065,1013428127954215110),(1068,1044962122512515238),(1069,106115557138606),(1078,1612349146651205670),(1081,1044962120096530568),(1086,25233784933),(1092,1080990366486569012),(1095,140752589430941),(1096,1085493419378909320),(1103,140750441906336),(1107,1153054010859069593),(1110,1139543212245295257),(1111,6641516997551970091060),(1118,132506520756388),(1125,711649014467035166),(1132,14094924823110083207262),(1135,125908847075538),(1136,7084410015749225414812),(1138,1085493419378278533),(1140,1135030266232430748),(1141,14429864071),(1142,8560320698775479427205),(1143,8117436686676624883865),(1144,8265145769249046364316),(1145,1108018014988058799),(1146,1878069770868924493),(1149,14020088513050473963580),(1156,139105066721452),(1160,1044962122311188646),(1167,37783211944482009554321440),(1171,127558852821190),(1173,990909029164490905),(1175,9335065932723052249140),(1177,119861197504711),(1179,15385147564608570695757),(1180,8560325195776425787526),(1181,32040297760945562395926534),(1182,125906229338259),(1183,132505111412872),(1185,132506252263577),(1186,1715940185089040446),(1187,15302557813),(1193,135252883685548),(1200,132506654990502),(1215,1112516666678870180),(1219,210013029621791),(1223,1108005369530695884),(1224,16510337205),(1225,103366241001605),(1226,210015110283326),(1227,1540282755446382614),(1228,14430027942),(1229,210013029818430),(1230,3416421),(1232,1107994921686679684),(1233,3383639),(1234,3416445),(1235,14056855885013754445856),(1236,309521886338974382107604516896),(1237,37783433323428041827393568),(1238,1071984270166614182),(1239,6641530511650192507015),(1240,115465624610289911897849959),(1241,3383679),(1242,3137917),(1245,135802303979668),(1246,1098995421160833157),(1247,117112082702469),(1248,127008962683044),(1249,2535603292889062664220725840937040),(1250,8744567407048492089396),(1251,37782510954693660795731988),(1252,125906229338245),(1253,123705729687688),(1254,106113543643272),(1255,13208364209916567396422),(1256,3137913),(1257,990909030104211609),(1259,725165861937610782),(1260,623995531359238162279860240532),(1261,130857454854334),(1262,689125516221349918),(1263,29319919527919614859411478),(1264,29910794337430331660473976126420975648),(1265,36876406926330942429200416),(1266,3210116313281259102228),(1267,1044961022799421573),(1268,3416405),(1269,869291495843684413),(1270,128105990357056),(1271,1099008066820260036),(1272,15827815375333310595089),(1273,1540281106178498585),(1274,1017897085515251736),(1275,74356870875545079990968372),(1276,15503909074),(1277,210015110414430),(1279,117108727029907),(1280,5132058764535627386378313981460632),(1281,1099002018432434381),(1282,10267926549),(1283,14899929223),(1284,5192920853160968421677524556570796),(1285,1035953273654026336),(1286,689125514073587740),(1287,869283249036443676),(1288,309521886228302928163606331430),(1289,7010478906672380321934),(1290,689132662241525788),(1291,12953534641),(1292,120960574922900),(1293,1153054008711544992),(1295,37783212016542352371523604),(1297,87971467567237),(1298,1657386792527913008),(1300,139104663273524),(1301,8855126288044705611828),(1302,262470492037476332793191841836),(1303,8486313012557956063284),(1304,1098995419684708499),(1305,1153054008711561404),(1306,118210855846020),(1307,12987016787981905371153),(1308,16510238783),(1309,123705729687700),(1310,9445872513898734166197),(1311,1139531666433941652),(1312,1153054010858799257),(1313,1556615),(1314,12953313415),(1315,720662262310920328),(1316,16510337171),(1319,1153027619291390105),(1320,716158662683558024),(1322,134153036538004),(1323,127557107761288),(1324,105015844151461),(1326,9445818463007429730480),(1327,14430126215),(1328,1080989265095893016),(1329,9076807008793224528027),(1330,14899929254),(1332,130857454854342),(1333,8744801651408284024998),(1334,1556655),(1335,3514709),(1336,9297843613625530097688),(1337,6641553030194527731764),(1339,7895931627206777421888),(1340,1085495066498465928),(1342,725165861937872960),(1344,725166961448943632),(1345,1711436584387518493),(1346,3449209),(1347,17614319690372888063741565640496234533),(1348,3383655),(1350,14020088513050138124341),(1351,8892407130297883828398),(1352,9335052421375286984858),(1353,1157560357117903009),(1354,9445872500154973159629),(1356,4612194981816908103728),(1358,9003056070092169846963),(1359,131407076188334),(1360,77380144857964063808397509),(1361,1139543212782264508),(1362,1153060608667254963),(1364,14020088513050473963612),(1365,1044941228570157192),(1366,16108019941),(1367,9445872508951737270445),(1368,14429864102),(1369,111225344864159682556985361),(1370,1085495066498482312),(1371,132504104517768),(1372,9445872482559699689625),(1375,117111746961556),(1376,87971199090833),(1377,633898146381262183640384176321),(1380,10738671761),(1381,1711436585663037500),(1382,1080990366486618164),(1383,1044961022799683748),(1385,3449175),(1386,3137879),(1388,77380587593332631719649468),(1389,1099004215777730733),(1390,623995533130310267332200071364),(1391,130307698565256),(1392,139100905971886),(1393,4612122919272450531357),(1394,309521886338924840862301519904),(1395,309521886338924839761984585760),(1396,1085491218207908000),(1397,63145550647122476797166260155119534116),(1401,1040437629278322841),(1404,4501442454832206561312),(1405,1108019661638115476),(1406,139100368904339),(1407,117110136520837),(1408,139100368904325),(1409,1585329197751197713),(1410,309520072655047512638869700640),(1412,29319919496391666742583325),(1413,102763306875732796166021140),(1414,633901471333153050184327495884),(1415,1153027619291390109),(1417,810733700538114069),(1418,114852565098911131373248581),(1419,134153036538020),(1420,210013029638203),(1421,1031445275242373253),(1422,127006076666023),(1423,76473450466227646140825776),(1424,1860048775491149918),(1427,73752740007131645353918492),(1428,6678387956154769383516),(1429,7084401004151520624668),(1430,75566055071195379098968221),(1431,1098981675319574661),(1432,1098977826827509908),(1433,1044931881580273797),(1435,864776896871931929),(1436,869298093987987615),(1438,1540284404713824326),(1439,12986944728738130296861),(1440,12987070831177568067609),(1441,16510263359),(1442,7121298999746388861088),(1443,103367253227169749989515346),(1444,1044962122512638085),(1446,9224480056518695886995),(1448,117108659953811),(1451,14021056788617746849869),(1452,563003283292282909),(1453,1085491218207907999),(1454,75566940623001156840734867),(1456,12581242475301330190396),(1457,113260906135695),(1459,1153027619626934417),(1462,37783211890433314655543316),(1463,4612068869479717904404),(1464,135802303979653),(1465,12953370783),(1466,1720442135448969310),(1467,12544348966810663755796),(1469,139101174472865),(1470,37783433336941040001228877),(1471,13171538285660035973180),(1473,1108009218089869510),(1474,14430027923),(1477,7822131103828367581207),(1480,131957435981998),(1482,33551491928950896100589612),(1483,16510263462),(1484,7221260810945623479514783197593604),(1487,4612194981816907989030),(1488,91819959591047),(1489,1612350795918647366),(1490,1153027619291398301),(1492,9076870068535266099366),(1493,1153045212618522783),(1494,15238055567002373464151),(1495,1860114204955779159),(1496,7748727293939270622022410609287230),(1497,15827743311141397766173),(1499,12987070831177568526368),(1500,132504104681649),(1502,1044962116941955204),(1504,959366238379032733),(1505,68726456811580),(1506,4280113051144748154902),(1507,563007133730701341),(1508,13208765030283403370534),(1510,127555161415816),(1512,114362497957957),(1513,68726456827966),(1514,107601666485341776270606372),(1515,103366240837765),(1516,9445872510600199495868),(1517,15503704245),(1518,123708011389076),(1519,27918237800),(1520,12953419942),(1521,1153027620096696473),(1522,1080990368634101844),(1523,1035945576267300947),(1524,1720443784515035223),(1525,131957436039345),(1527,15503704242),(1528,64381941429492603098791988),(1529,138553766846531),(1531,9445818464106740195504),(1532,1067447680156934276),(1533,1859774),(1534,135251876716679),(1535,15503605895),(1536,6896643259562672859308497589387284),(1537,954849988797194324),(1539,7674638256169192398983),(1540,864796144500588702),(1541,37783211921961261162004511),(1542,114852565098911130903347229),(1544,105565197107252),(1545,16510263471),(1546,139101174472878),(1547,13208364209916567396390),(1548,127006345150639),(1549,27649802344),(1550,563012082607079492),(1552,13208620918393929523270),(1553,1359935),(1554,9335047913926496256052),(1555,1080989266974941236),(1556,4612077878328575647773),(1557,37782141889192951520952351),(1558,140750441799840),(1559,8560316187477793742984),(1562,1085494518889906311),(1563,4612077878328240087065),(1565,1139527816666587289),(1566,35062427860559644097486873),(1568,12544348966810663952413),(1569,1135011022027219100),(1570,135254360342599),(1571,1720443782971269151),(1572,1720443782971244575),(1573,1135039062794535017),(1574,1080989269122424916),(1575,131956831232101),(1576,810733703222796349),(1577,14161166468),(1578,16913301621),(1579,9445818456959444811983),(1580,15302295669),(1582,7121298999747663880337),(1583,77378373745324965554774164),(1584,140754468479136),(1585,1747442840008957956),(1586,117110941851801),(1588,4612154446121257369632),(1589,210013231210558),(1590,123314603042287727034376258),(1591,64079746868077093224218708),(1593,1657386792460812336),(1594,968373436022988947),(1595,968373436358566035),(1597,4612122919274463871008),(1598,118210453479583),(1599,12544308441011691626564),(1601,1585320401255964704),(1602,1153060605445120093),(1603,287231409033736142290602426388),(1604,1035953270701236276),(1606,8265100695865148883040),(1607,936862535100989575),(1608,9003002017000365400221),(1609,14430027908),(1610,981897982156210240),(1611,1720442134777831503),(1612,13577871053491706593360),(1615,139101174407341),(1616,1031423832416821381),(1618,107599010140684363347304516),(1619,8855301951524279926928),(1621,1711436585461653564),(1622,76171182081789450612244640),(1623,118211393142943),(1625,14020088509750529450013),(1626,1711436585461653596),(1628,8855162322339282550812),(1630,277330608654923736974124138512),(1631,72539681652918763341316112),(1633,13134604256868827963428),(1635,1044941228905644168),(1636,107598678076773038438522948),(1638,886471457437845056170932953120),(1639,869298644079050780),(1640,139101174407316),(1641,139101174407332),(1642,210013029670971),(1643,7121258454154327588892),(1644,123709689569415),(1645,134702322122836),(1648,7121289985950399848601),(1649,14094897806459651350560),(1650,1139516821281710215),(1651,108312969494662),(1652,1585320401322639391),(1654,15503909077),(1655,563007134536024095),(1656,14429962421),(1657,76170185763930494244798588),(1658,122603935957054),(1659,1139543212245557396),(1660,14430027871),(1662,103912238284892),(1663,14429184071),(1664,210014103388219),(1665,1008923427472842905),(1666,139102919499972),(1668,75566940623003356736667826),(1669,132504104517785),(1673,14899929298),(1675,194071185047614),(1676,869294245563105428),(1677,4169428086951623770150),(1678,117110941851805),(1681,1085494518219407496),(1682,127006345150599),(1683,1134993975838253151),(1686,37783211944482007742152735),(1687,127554355929223),(1688,14610298741271156064322),(1689,4280113052794351124512),(1690,9445602263833278390417),(1691,959366236432547868),(1692,1080983771162443888),(1693,118211795656837),(1694,1044949476517675141),(1696,15503966423),(1697,8560316187477793636484),(1699,8560316187478465282246),(1701,287231409033736142291944603668),(1702,227057339318334),(1704,954862087519248519),(1705,4501501003276764282912),(1706,1139543209829195929),(1707,14295670917),(1708,12544348966810663755801),(1709,14899929301),(1713,574471884568356999188819706008),(1714,1098981675319574701),(1716,23690379368),(1717,4280113052794485440544),(1719,139100368904345),(1720,125908377288852),(1721,12986944728738130567197),(1722,1556519),(1728,99516540985477),(1729,12986944727088997072925),(1730,8301994206003068993669),(1731,1071984270166769799),(1733,1085495067438268552),(1736,10738671751),(1737,127006345150630),(1738,14430150791),(1739,4280113052794485342240),(1740,37782769222625337754779677),(1741,120960574529669),(1743,91820295135380),(1744,8818588628804915822788),(1745,12886376473),(1746,12953264273),(1747,1540285504695230486),(1748,287231409033704604446813822996),(1749,636376747059503477259805360316),(1751,106113409425556),(1752,86321931649169),(1753,87421443252359),(1754,1720437186975481918),(1755,35062686128492424259174429),(1756,711654512695975969),(1759,105565197107264),(1760,1098994320441516180),(1761,135254360367302),(1763,194072191836261),(1764,2687563784453180771310811903937357165066682520),(1765,1720437186371412047),(1767,32519794234724528482963367466893020315057903927362),(1768,125908847091925),(1769,869283249036984348),(1772,7383678546518012172228435154403396),(1774,9445818463007429894320),(1775,107598678099293235598630948),(1776,4612122917624860639254),(1777,1720435537103675423),(1778,1892530),(1780,75566940623003906559590578),(1781,1098999269653364869),(1782,127555161342105),(1783,12544222866020157857817),(1784,125908376821907),(1785,12986944724889839869981),(1786,12987016787982039638033),(1787,1153054010859307228),(1788,4612172460519766794272),(1792,981897982156111924),(1793,132506252247193),(1794,127008023134406),(1795,1253524),(1797,24093032552),(1798,5756073283106241740816),(1799,15504023750),(1801,869283245211238428),(1803,135254360342735),(1804,87421443276945),(1805,1098995421161300116),(1808,4612181467719021535264),(1809,1044931881714524295),(1810,711647912471830561),(1812,139102651064525),(1813,12987016787982039588881),(1815,106115557138599),(1816,1085495067438252168),(1817,12986944728738600050713),(1818,125908377272473),(1821,1013431976714674336),(1825,125908847075476),(1826,206715971493989),(1827,1098999269652856979),(1829,981897982155882520),(1832,1099010815599329453),(1833,16510140563),(1834,127557309087897),(1837,117110136324243),(1838,99516541018265),(1839,4058720597062372016160),(1842,1004416529646256264),(1843,7933032305682778628231),(1844,1085495068646211720),(1846,12986944727638752878617),(1849,210014103625815),(1850,14094852763865636397081),(1851,15100797081),(1852,1008928926910234782),(1853,132506520682669),(1854,4280113056093489905702),(1857,1310873),(1858,15101075609),(1860,9445872506202622533789),(1862,124809670992077),(1863,1468229559052197894),(1865,309521886338924840860489351197),(1867,117108257218696),(1869,135252883685551),(1871,14295670937),(1873,118208238657671),(1874,1044961018772521093),(1875,1585320401457225760),(1876,12986944724889503997969),(1880,1581231),(1881,125908511531156),(1883,152464114477142015958780054190553332850734),(1884,12987016787982039621649),(1885,127555161096327),(1886,1044934631164846246),(1887,846776246755074181),(1888,1720497661390233703),(1889,14093875484396838723671),(1890,896324638145159302),(1891,125907034923189),(1894,262463237744553761983627837444),(1895,1031445275242807444),(1898,1108013067185963143),(1899,1044931882184147077),(1900,83572077821968),(1901,596758434119235748101247860910),(1902,1044961019443912840),(1910,9335047910074916995096),(1911,604171565363247490315808981016),(1913,14899929235),(1914,8892123365033083240584),(1916,8523188486857896902680),(1917,127555161342085),(1920,123705595469972),(1921,1728702),(1922,13909394532861196697679),(1923,1044962122311327879),(1924,120960574496901),(1925,990909029970133125),(1926,1540278906819698713),(1928,108208159050442192588677190),(1929,107598678058758090038738980),(1932,8855247886883912065045),(1933,15973802213),(1934,1819512527936544812),(1935,810733705034899477),(1936,1153027619291398303),(1938,1153054011597529264),(1941,8264848494286016135264),(1942,16174760113),(1943,35063018201412598159900689),(1944,1720443784716410942),(1947,107598678058756990325727277),(1949,1139534415213011077),(1953,15369470133),(1955,1044934630493593733),(1958,14020088509751603454037),(1959,135802303979684),(1960,8276094665860639745236720700375072),(1962,14020088509751603191861),(1963,12819202207),(1964,1720443784716410974),(1971,10268868641),(1974,13208945174268498190406),(1977,6678405983748827086872),(1978,126035128804232467466305562),(1980,128105185050676),(1981,1153054011731746992),(1982,594281344819589379152170582152),(1983,1892499),(1987,1892533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691014 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23632085410119 0x12d44998ec51521 0x23f451484951c52 0x2a8a048c70f07b6) (w 0xa9c33f8f2116f6 0xbc48587250bfa 0x236320808d11ee 0x57c0468e0b139d)) (q (w 0xf240128c591206 0x23638783d9120a 0x23f427a8091147d 0x1fdc048cb3f0b02) (w 0x23c0d086e11086 0xf4c0128c5902be 0x6846db40978e1e 0x15a4714890111fa))) (q (q (w 0x22a4046809709d2 0x9462c815f00fe 0x280203fc86f0e1e 0x22a459f88fd07ce) (w 0x24142d085a70dea 0x5d2046c4db1206 0xfc0048089025a 0x2340a385cf03f6)) (q (w 0x1e0c3dd875b0ed6 0x33344c38ea70c9e 0x2a244d987f7139e 0x20e4421875f133a) (w 0x136c27188451076 0x15dc0cb85730dc2 0x31640af890711f2 0x24142d083d30792)))) (q (q (q (w 0x21bc012890307b2 0x13342a0807f118a 0x69447040098e1e 0x1d1417285fd155e) (w 0x50c3888aa511ee 0x120c49789330c5a 0x24480866f0ad6 0x13341e9802f1216)) (q (w 0x3adc3aa40098e1e 0x3a9c2c28c6b172a 0x9d42a9834f130e 0x1fdc4e78ccd0b9e) (w 0x1e844ce8a891366 0x211441d88391086 0x57c48388f90dc2 0x16841e4802f18b2))) (q (q (w 0x9448183d9120a 0xf4c004808f032e 0x21bc03f88c50e1e 0x7e43cf82888113) (w 0x2a244e785cf0c82 0x2ee412286e11072 0x2a4438881390c5e 0x1d44499849b0a42)) (q (w 0x31640af8147066e 0xf6448285a10792 0x1fc04a80251206 0x1c3c1e9800907b6) (w 0x242c04488f70e4a 0x154c0484089805e 0x57c37088430fee 0x23c0cb802518b2))))) (q (q (q (q (w 0x231438783d30012 0x224454886f00fe 0x1c5c0fc8e7c8013 0x9462c890302be) (w 0x241ec89050792 0x26387802f1216 0x50c47b89430e89 0x2404017890b0012)) (q (w 0x22667c8d7280ff 0xfdc1d58dd90955 0xee01d805d0dd2 0x11e42fe8e550e89) (w 0x236004802f1216 0x324a047c56d09a1 0x15f2048c70f0012 0x1c3c28187ff19f2))) (q (q (w 0x1fdc41d80091206 0x57c03f86e11086 0x94204ac02518b2 0x14e448283ab0b42) (w 0x335469183f5069e 0x58467c8067118a 0x241c47c80950e8a 0xbc48589030e1e)) (q (w 0x20ec4ce84db0012 0x1fc37088391366 0x1bd40128c5902be 0x23f45148dea812b) (w 0x1c3c24d8091012a 0x28a46f58090812b 0x246387849b11fa 0x11a40488d690265)))) (q (q (q (w 0x25422f848710de 0x242c0128c5902be 0x126c03f8009005e 0x222048c6ef0e1e) (w 0x22a437088430fee 0x1c3c612852111fa 0x240128c5902be 0x2440468e0100fe)) (q (w 0x13aa044c08d1c02 0x24387816f0dbe 0x13a2046c07f0aee 0x1c3c26883710c5a) (w 0xb4c004802f1216 0x222c2d5811f07ea 0x2cfc0c5819d0342 0x38a43a888fd1152))) (q (q (w 0x23140478e0108f2 0x1c94004870f011a 0xbc485808911ee 0x1fc37088430fee) (w 0x33e40128c5902be 0x385a044c0090e1e 0x224387808d8dbe 0x2466e78cc8811f)) (q (w 0x211c03483f70756 0x1dfc20188170076 0xee2d0890711f2 0x2c43ba87c507fd) (w 0x15f425481a705f6 0x15146358c830d2e 0xec4f486eb09ee 0x267428b89b30fee)))))) (q (q (q (q (q (w 0x20ec41c884313d2 0x2462c815f0dc2 0x1274245846f087a 0x1fc387849511fa) (w 0x9c448285a10dea 0x224017890b0d62 0x94481808f0d4e 0xbc48585fd1116)) (q (w 0xeac63f80908077 0x145c01d80af07ea 0x1b8441d89e9133a 0x9c447e89050b42) (w 0x122c358849d092a 0x10f4237808f0d4e 0x242c004807f0112 0x944818c59005e))) (q (q (w 0x1bd438788f902be 0x96329871e8013 0x27ea017c0550145 0x26944d986f906c6) (w 0x2f0c41d883905ee 0xee37286e117a6 0x2654320834913b5 0x1fe3f789b313f6)) (q (w 0x3642030c06100ed 0x242a03bc8a90382 0x142c55b8d3308ce 0x1304387890d0d76) (w 0x354c331890a8113 0x142c37282a71352 0x177c48682290d76 0x22626080890e1e)))) (q (q (q (w 0x3c0a38d950201 0x22447f8123002a 0x21bc0da88c50aa6 0x62c1b38a730392) (w 0x16410180771b22 0xb841a48bd280ef 0x23e1f18e048113 0x240a048c6df1ca5)) (q (w 0x7c04acecf0b66 0x211c08c80e10f5a 0x52c1ce801d00a6 0x23f41018205120a) (w 0x13d426589070002 0x35c0108094803f 0x774423811901c2 0x88c77d804f00ba))) (q (q (w 0x17f43a7801f156e 0x3a9c21f84f50f76 0x1fdc26585850b02 0x124c3ac899d1346) (w 0x210c47e848b0d26 0x2f14422883b1072 0x241c47c86e10002 0x5a44808147054e)) (q (w 0xe0c343401f820e 0x3b3c6448a6b17de 0x211c15e849901c2 0x160422f84f500ba) (w 0x5a4480818b0b0a 0x177c1538efb0452 0x3b3c5d78c888043 0x23fc2ef849901c2))))) (q (q (q (q (w 0x2ebc51740538cee 0x14c4238069044e 0x14e33b88ff0bbe 0xeec55b892b1821) (w 0x177c5d7888900ba 0x322204ac67711fe 0x14e02980950206 0x25602e83d70945)) (q (w 0x216448285c71ce9 0x6bc46287150792 0x222a04bc5df1b46 0x19dc47f80971c6a) (w 0x32244b08c26812f 0x14bc28f8e01012e 0x268c4d980530166 0x1a475240538fde))) (q (q (w 0x123402988fc812f 0x12f2029c7c91cda 0x1b541dd849901c2 0x13d428288fd0147) (w 0x211c04888ff00a6 0x2448685df012e 0x2edc01088fc80a7 0x3224613855300fe)) (q (w 0x24040d788c50316 0x2222010c5df038e 0x8a455b837f10e6 0x2404010805300ba) (w 0x177c0d788c5038e 0x1f22010c009121a 0x254a029c505091a 0xaf409a83070d46)))) (q (q (q (w 0x7a4423879f048a 0x7f419a820303de 0x1aac3cf8706812f 0x3b3c12d8e7b02b6) (w 0xcd41dd849901c2 0xfc434340a7857a 0xb9473d862b0706 0x14c47f86df12a6)) (q (w 0x211c15e80a711fa 0xa9c04b822b00d2 0x7f41028c891112 0x2448680210406) (w 0x71c48081af118a 0x222c6d180218bbe 0x29e004890c812f 0x7c42189f11215))) (q (q (w 0x243435d8de10dc2 0x23fc387854d020e 0x72415580aa8163 0x3fe35d80a681af) (w 0x48c0768d950749 0x40626a80711d2e 0x2942081c4950dbe 0x2fc208fc8a9142a)) (q (w 0x64c6b5412d81e6 0x380446287c71202 0x150433b849509d2 0xf1462c84e309ea) (w 0x35aa097c1031116 0x2404099c8a9033a 0x316409785230a5e 0x19dc081888b078a))))))) (q (q (q (q (q (q (w 0x4ca097c4f50a82 0x13d470d852f0d72 0x27142fc86808267 0x1aec35e8c59054e) (w 0x1fcc54286e11b46 0xa4c2c08acd0c86 0x3804462845b0326 0x222c24a813309d2)) (q (w 0x13d42a086770206 0x4bc48284e30166 0x4be2918e008167 0x138c05989010ace) (w 0x159c1da8e008167 0x4ce05984b70ac6 0x187c37d824f0b69 0x26ac67184f9145a))) (q (q (w 0x23140c983510b02 0x27ec13b8a1909d2 0x26744d289b30fee 0x2f4c41d88391086) (w 0x1b9409989010dc2 0x1b541d5890d1206 0x12e425b86b90da2 0x241c47c85410166)) (q (w 0x19dc081888b092a 0x4ce0ce803a8167 0x356a09cc5531c65 0x1b7c2f440b38166) (w 0x16040d48132829b 0x1aec37088430fee 0x28b418a83548267 0x1c7c4fd82771632)))) (q (q (q (w 0x56e3db879d0dca 0x142c4548d950259 0x1b7c26985410266 0x222c0598495120e) (w 0x29c33b89010206 0x20340fc87bc82bf 0x28e44ca885f05ce 0x24141e484d30a82)) (q (w 0x214c48686990d42 0x240c0048a0313f2 0x1254202815f0536 0x2e544e7415f8812) (w 0x5d6285813282c3 0x27dc33b8907014e 0x40c44586df1b46 0x80c04480a6830f))) (q (q (w 0x27dc0c388a9025a 0x2cc33b8da30dbe 0x2cb2044c1031116 0x544d740b38a3e) (w 0x158c2b38e00830f 0x6e624a814c834b 0x22448081a51a25 0xe32044c49502be)) (q (w 0x1aec565415f866a 0x4be28c812e8437 0x1b9428586c70421 0x2a40df80868423) (w 0x6d43fc41bf814a 0xf642fa8d42849f 0x10fc20a425180e2 0x25344a38e4484b7))))) (q (q (q (q (w 0xbf412b827a84e3 0x9d60d18e9284af 0xbaa13dc6c30ef5 0x134435a83c91842) (w 0x1a4c01f428989a6 0x2a244d184cb098a 0xa4e36e8ed4807f 0x7cc2dd826505ad)) (q (w 0x2f6c17e8a5483e7 0x2f6a14cc6d70172 0x1b7414c86b7060a 0xa6636b82b50b4a) (w 0x169410581f30489 0x2e5c14c86d7056a 0x83c11741f38dba 0x2ef415a85a50dba))) (q (q (w 0x7ce2d289e703e6 0x7ca107c3990fd9 0x216c56d41f38bda 0x83a117c6d70f3e) (w 0x225214cc0df01e2 0x234214dc893001a 0x16e20cac879032a 0x447f42ad8782)) (q (w 0x1b5415642df91fa 0x222c2e188a8855b 0x61a175c90d11fa 0x125c25d84b50a3e) (w 0x2e4411f86f285f7 0x123c27e8f7485ff 0x8a415d8a58862b 0x1c46f282e1064f)))) (q (q (q (w 0xc2a19bc5f50c8a 0x11e41fe430b81c6 0xcda1a6c3b5067f 0xbdc1b04337840a) (w 0x242c60e890c86bf 0x1b546f443619206 0x265413b89fa86c7 0xdce2f78b4886e3)) (q (w 0x356a1bbc6d91461 0x3d4096437d8ad2 0xc2e077830a825b 0x229a1c4c32f1ac9) (w 0x17ec062439b8e52 0xee63638f54818b 0x2ca1acc359073d 0xd6c11740b3892e))) (q (q (w 0xe7e3628f4c845f 0xa1a1e0c5e710f9 0x18041af428784ae 0xf16301882286bf) (w 0x98a1f3c64d0fb9 0x13041a140c5818a 0xd0e3928ad884c7 0xea21f8c0690c79)) (q (w 0x63403a43a98bce 0x56e200815a80eb 0x28620c6ccc30419 0x70c741420d81c2) (w 0x243461488a90387 0x7fa1ffc8c5001a 0x7fe7b9833b00ba 0x100646a85e311a5)))))) (q (q (q (q (q (w 0x10264c185e312f5 0x250c1e484010c1e 0x39dc246833702d6 0xe9220ac001001a) (w 0x272449e81ed1a5e 0x34bc4a1820e8873 0x272449e81ed0872 0x177c73b841507fe)) (q (w 0x22121ffc00105da 0x114c1848b6d03fe 0x127c0f98f43017a 0x7fe3a282f10bbe) (w 0x228c0ff8f87019d 0x3417883ff0e8a 0x7fe000848d0d7e 0x19043a589b513f5))) (q (q (w 0x15747928f7b0c22 0x2d6c44288870a22 0x298410c8729054e 0x86600688a30002) (w 0xa0c229872917ed 0x285c197885b163a 0x11477742839d8e 0x285c111822b0506)) (q (w 0x86476386d703da 0x7fc00085df111a 0x2f5c05b88188433 0x1b5c16a82d71e9e) (w 0x88c11580451c5e 0x7b42ef8ec7142e 0x14445b085c28507 0xa5c33a43ff8d7e)))) (q (q (q (w 0x104418483ff1656 0x248c37281f31e86 0x7b400085df001a 0xa0e0ff80010506) (w 0xf442f186dd1171 0xf421ffc331116e 0xffc61b84090dba 0xffe00680010612)) (q (w 0x8143cf81e50d21 0x177c6258409105a 0x1e7c50b8ebc882b 0x10e61028bdb06ae) (w 0x41c6248ad5132d 0x20b420083490aba 0x105421c816b16b6 0x42ef800d07fe))) (q (q (w 0xa0c10b82190506 0x85e0ff80010432 0x221479286110219 0x1b9439482a702d2) (w 0x42417788a308a6 0x177c10b848d001a 0xc6c5b0410d8002 0x22143728c410a22)) (q (w 0x231210cc2ef1146 0x26cc5d582839cea 0x30dc3e583091346 0x222c48688a905d6) (w 0x34250888f0432 0xbae10b848d0d7e 0x2ab21ffc2bd17dd 0x3c6c32082eb0e52))))) (q (q (q (q (w 0x29ac34342eb821a 0x309c2418729054e 0x5a453044158bbe 0x81420a82ef0432) (w 0x1afc006810d05d6 0x36fc10b8001091a 0x2792086c1ff042e 0xf244ee8123017a)) (q (w 0x130c0ea83ab07d2 0x15dc19b84110cc2 0x3a140ff810d0002 0x17944c1410d821a) (w 0x23542f288da83ab 0x228c066890c83ff 0x7560ea898c819b 0x177210bc79f17dd))) (q (q (w 0xaf409b4219876e 0xbae5a389fa826f 0x3321f4c5550cb5 0x377221fc0bd093e) (w 0xbaa22dc62b053e 0x2a845864469891a 0x23cc34e87c288e3 0x83a23fc6dd124e)) (q (w 0x14543a544938026 0x1b9435d861b0c8e 0x126e3bf87e70806 0xb8a252c00d1299) (w 0x43448a44a98f3e 0x110c1e244b19226 0x15f45ca82770cca 0x391a1e2cbd313f6)))) (q (q (q (w 0x1344a744b381c2 0x111c1bc44bb801a 0x110c22089fa86f3 0x110e72882448883) (w 0x110a223cbfb14da 0x111a221c6b30576 0x49a25ec2e50576 0x365a036c06d01de)) (q (w 0x130e23381970a9a 0x351a266c9b31eb1 0x366a217c3f3085e 0x146446f44d98a4e) (w 0x285c11144db892e 0x1022272c1ed1d8e 0xe32278c5df0872 0x13de0c581930e6a))) (q (q (w 0x13c2281c0691dad 0x3341788923087e 0x13c2066c10f0002 0x230448683311e86) (w 0x352c491850705de 0x12342a580cd05e2 0x435f810d12e2 0x10fe35084bc819b)) (q (w 0x13dc28aceb10669 0x248c0d388830556 0x3340ce88c10352 0x2b227bc10d12e2) (w 0x248c46084f70e56 0x3340c581a9033a 0x752056c10d12e2 0x3360008c4b155a)))))))) (q (q (q (q (q (q (q (w 0x39c15a89a108fd 0xbb4460890d1e8e 0x8147bf87ef1be6 0x228c00085df175e) (w 0x1b740868971015a 0x7b469787e48353 0xbb448689c9127a 0x42ef81a90812)) (q (w 0x127a0d4c0ad1146 0x24346a584f1017a 0x7562838b090322 0x23040ea8a4f11b9) (w 0x6a449182a7020a 0x435f848d019a 0x25c42a580ad1146 0x75446e40cd821a))) (q (q (w 0x152c00086bf091a 0x434066872f12e2 0x8ac01883f6820b 0xc84035845f01ae) (w 0x27a40d087f11106 0x93c05e87651a96 0x123459e83c9020a 0x152c00085df0d7e)) (q (w 0x334397872b054e 0x230428380ad1146 0x2cfa018c10d12e2 0x27a43f78765140a) (w 0x230401887d91346 0x4344b8854b091a 0x36bc018c0ad1146 0x2b445180cd0e5e)))) (q (q (q (w 0x3aec3f240d7821a 0x35c07280d90f36 0x1cac15380010bbe 0x228c08680cd0e5e) (w 0x8aa018c031015a 0x310c3a340ad83de 0x125c28c89d2819b 0x3ac06d89a081af)) (q (w 0xf6c6494105856a 0xc44b280db0fca 0x381c0758e9f12ae 0x7560c88b3e8353) (w 0x2ac2109c21305cd 0x814298424f856a 0x1e7c50b863a8813 0x31b434a447f86ae))) (q (q (w 0x3d442a485430806 0x145e04488fc89ef 0x86a093c0e9024d 0x26944ce861f1e6e) (w 0x2f0c0a4803a8a43 0x2a1427c84e10b02 0x13862a588430fee 0x492298c54b06e1)) (q (w 0x14ce0c9888b0b56 0x222437045358316 0x21bc2338ea88a6f 0x210c3fb82a511fe) (w 0xf746c345399116 0x318a1eec641159a 0xe7c1d8453d8efe 0x106c3bc8a2d0f56))))) (q (q (q (q (w 0xf0e1e184b68763 0x34f220dc4591619 0x154c57c445980d2 0x34f22a1c34f0332) (w 0xf6c499884708f2 0x1344277849d015e 0x171c71044ef89a6 0x86a1b6c54b06da)) (q (w 0x2fa40ad80250cca 0x142427c854b0dca 0x102403488468ad7 0x1aec37085df1486) (w 0x15aa2b6c225121a 0x338c3db882110a2 0x2a144d987f70b0a 0x2d442b688391086))) (q (q (w 0x171447c8907118a 0x142427c854b0dca 0x141447e850b1152 0x24ea2b5c225121a) (w 0x5ec38a8445007a 0xd742b5403d820e 0x1fdc2c2803d118a 0x217c431875f15a6)) (q (w 0x1424224871f10ca 0x152c37285c509f2 0x89448682f111ee 0x1fa01ec907021e) (w 0xf409985810bbe 0x43c112890d120e 0xffc2b6403d8a96 0xd7c37e407f86ba)))) (q (q (q (w 0x5ee37286bb0e96 0x14e439585d30725 0xd742bb84c10cc2 0x20e44d98be90c82) (w 0x132a1c9c225121a 0xe4c40d8379022a 0x26540bd84f90a12 0x268c4d98be90a62)) (q (w 0x1fc41d8839134a 0x64c43788a9118a 0xf40c581a7033a 0x241c2a582f111ee) (w 0x89448685c511f2 0x8145d4403d821e 0x27ec1a486410be6 0x1b7441c89b3132a))) (q (q (w 0x156c0878225121a 0x1b5454e821680ff 0x814348841503d2 0x1fc37085df1b46) (w 0x243435d843d025e 0x43447e810f044a 0x85c39c844280ff 0x10540f486d50b4a)) (q (w 0x1b743708da30d22 0x45610285f30d76 0x380410d80b318a1 0x3c743db84190c3a) (w 0x1504462828511ee 0x39d438e82471206 0x91422189fb1ce6 0x26b439c86410caa)))))) (q (q (q (q (q (w 0x1abc35086b30576 0x1b9436e88f9120e 0x269410285f300fe 0x20e44d989a31076) (w 0x243408688fd022a 0x231203fc10f044a 0x1fc6d182850c12 0x81408a88391366)) (q (w 0x43c112890d0dba 0x2404485810d11fa 0xbfc5a6884680ff 0xdcc70784db0526) (w 0x1b7436a85a51e36 0xf7414140b38bea 0x26cc4d185f50126 0x2cc61386e11072))) (q (q (w 0x1984480810d11fa 0x243435d803d00fe 0x369a049c10f044a 0xd8408ac1070aba) (w 0x12dc5a883ab118a 0x366c049812d108e 0xea44d188a90a4e 0x240c61386e11072)) (q (w 0x23f403f86610166 0x1aec01e8901021a 0x23e44838225121a 0xd441d8403d821e) (w 0x19a4282856106a6 0x32d41cf89fb0e3a 0x269429089b31056 0x20ec41c8841075e)))) (q (q (q (w 0x1b841b0841d1e0a 0x167c37286410c26 0x24345348903184e 0xf643d485f50f2a) (w 0x23f447c89070012 0x81447f80890992 0x62203fc03d1216 0x24477d884707c6)) (q (w 0x24e2f98205054e 0x368a059c6a10885 0xf447f807f0126 0x26541a788c4807b) (w 0x16ea03fc5410ad2 0xcdc445409384ca 0xac701403d807a 0x1b7c2698ef318a6))) (q (q (w 0x1fc053412d8e8a 0x5ee1db8e0280ff 0x162c1e48f6d08e1 0x3a0c4a185fd08ae) (w 0x240bd89031912 0x1d1403f885f101a 0x4b42b181a508e6 0x150a03fc03d120a)) (q (w 0x381c05e8d4b0d1e 0x243428281990d7e 0x1fe03f89010012 0x1fc2a085fd09dd) (w 0xdb203fc7450dbe 0x43401889010332 0x1fc47f870f05be 0x1fe250803d120a))))) (q (q (q (q (w 0x26cc0898cff1b69 0x4b61a7803d120a 0xb7c09688390a6d 0xf403f890b1112) (w 0x14da03fc6bf0942 0x1742096c6610d7e 0x2b3448285e51aea 0x23620c4c03d0cc2)) (q (w 0x20e44d98a890a82 0xf448285e5025a 0x179426882de834b 0x69401e89050942) (w 0x44c1a48188834b 0x20e454481a50792 0xf448285e5025a 0x1ef472889028227))) (q (q (w 0x299417281f91eae 0x1a7c35a86b10792 0x1fc4628d1309a2 0xb7c36f81131216) (w 0x1b8441c8a890942 0x4b635f803d120a 0x6ac2c08505014d 0xaa403580aa8313)) (q (w 0x624437848100f6 0x1fdc6b988a9035a 0x13a448086e11086 0xb7c09685410ad2) (w 0x1fc46286bf0942 0x3a0a03dc1131216 0x5f427740ab8366 0x23fc36f8e8305ca)))) (q (q (q (w 0x21bc0d580b306da 0x39dc21389010156 0x177c6448009121a 0x2414089890b00f6) (w 0x1ee03f88c5007a 0x1d1203fc6a10e25 0x39dc3a2407b80f6 0x2fa44e885368157)) (q (w 0x1a12089cacd0d76 0x2694415818101aa 0x1e8c445885d10c2 0x240405588c505e2) (w 0x242c4448acd0226 0x243437288ff120a 0x2ae47e80890e1e 0x211c69787df03ed))) (q (q (w 0x17f44a18e3501ba 0x23f401e8e0704e6 0x2ac3a2848300f6 0x22ba055c07b007a) (w 0x22a40d6811f1446 0x285470340d596a2 0x152c44582750227 0x1b9435d88ff05e2)) (q (w 0x23f4044870f121a 0x2ac480411f80f6 0x35445440ab823e 0x9cc62940d591fa) (w 0x1ec47e80ab0932 0x107c37c407b8e8a 0x8b2055c5090afa 0x62c0cb81910b56))))))) (q (q (q (q (q (q (w 0x153473685811116 0x1ec20588f6823f 0x141428588fd1152 0x4b6260870f121a) (w 0x1dc0308a47108d 0x16ac0008889054e 0x64443788a9023e 0x160422f818b032e)) (q (w 0x23dc01e812d0afa 0x26a030c54d00f6 0x2a410181fd087a 0x2740378717197a) (w 0x111a03bc66108be 0x39ec3cf838d064a 0x7c64486d50776 0x241c153807710de))) (q (q (w 0x5bc03d88f711f2 0x243435d803d1116 0x240a00fc4c10e1e 0x32b4251830911f6) (w 0xfc152806f0792 0x1dc4437868f134a 0x130c5e2883b1072 0x242c444853709ee)) (q (w 0x23dc47c8907003e 0x3784753857700f6 0x161422f805311fa 0xf448281070326) (w 0x142c45486bb0a9a 0x2434030888b1cda 0x2c200fc4c10e1e 0x7c0e2886f0042)))) (q (q (q (w 0x64c736850b1152 0x1ec47b80611116 0x7e260870f121a 0x23f2010c09703a1) (w 0x24342bb83ad08d2 0x241464484c10e1e 0x171c5f44061807a 0x1b84030888b0e2a)) (q (w 0x1fcc4d189b3150a 0x243435d801f0fde 0x2414260854d0e1e 0x27ac57c401f807a) (w 0x141437285531a5a 0x2224004890d054e 0x22426488fd007a 0x1ec47b801f11fe))) (q (q (w 0x29c2828ce880ef 0x1b8404bc8430fee 0x132447e819700ee 0x2a600f88ff0112) (w 0x141405485330b01 0x7c47f808911fa 0x14d403b40b18aa6 0x23fc04484c90dc2)) (q (w 0x29a03bc0a9003e 0x1dc42187f70162 0x10f40fe8eda80ef 0x177c31084870e2e) (w 0x16b421286610556 0x37bc29b86e104a6 0x27a44d28a850dfa 0x1fcc347848f0c22))))) (q (q (q (q (w 0x16046a589e10fe2 0x132401e88f9120e 0x7244458b130316 0x7144548507014e) (w 0x23fc04488fd00ee 0x154c03d88f7003e 0x7a44a940a790de 0xa9c758822b0166)) (q (w 0x177c644802100e2 0x15dc01e85370dc2 0x22426486df02de 0x1ec47b801f11fe) (w 0x25c053809d00ee 0x22447e80770316 0x301a00fc01f11fe 0x1f52010c2ab090e))) (q (q (w 0x2d4403d88f7003a 0x142c28288fd1152 0x325a00ec009121a 0xe7420184c50d1e) (w 0x52c0dd801d0e7e 0xf448288f9120e 0x142441c89b31346 0x141406a888b09f2)) (q (w 0x2434285801f118a 0x138200ec54b0012 0x2ac37e815b07d2 0x23e448384410dca) (w 0x7c03d803d120a 0x26cc4d1883b134a 0x2448686bb1072 0x152c42187f70afa)))) (q (q (q (w 0x123c7ba401d803a 0x193c0ad835f0292 0x27ec4ca874b0dfa 0x15f45ab84410dca) (w 0xf448288f90b02 0x20ec4d289e9003e 0x210c3fb88391366 0x22447e85050d76)) (q (w 0x243403d801d11fe 0x7447f84550012 0x23dc00f88c506ba 0x3fc29b401d80f6) (w 0x10fc2db40778cc2 0xb9204bc35d0dbe 0x2b2053ceb10166 0x18444540a980d2))) (q (q (w 0x212c0ce89a31366 0x22a428586fd15ca 0x4ec3c28309066a 0x1a6435184471ca2) (w 0xaf45fd8eb105ca 0x23fc2a580a9108e 0x242c37282a7012e 0x32242ef835d00ee)) (q (w 0x243435d86e1148a 0x231401e801d0012 0x2603d88f7003e 0x116c00ec79f014d) (w 0x1ec47b87290bbe 0x23fa00fc03d1912 0x177c00f86df0212 0x7e03d88f7007a)))))) (q (q (q (q (q (w 0x23dc01e85fd0211 0x186004890100f6 0x1be418486110ce1 0x223c45485110dfa) (w 0x1b9439486bb054e 0x244808143121a 0x22447e807b11ee 0x20ec4d2806111fe)) (q (w 0x17f437088391366 0x23dc0a1890d0d76 0x24480801f00f6 0x38040978e3a803f) (w 0x3cc41a4828880c3 0x50c4868905159a 0x2224485807b11ee 0x240436f803d003e))) (q (q (w 0x20e44d98a890012 0x1ec1c840778a82 0x1dc26640898012 0x128416f86e11072) (w 0x50c48686bb120a 0x1ec47b80091202 0xf400f88891216 0x14f204bc51700ef)) (q (w 0x1b945668e73083a 0x26cc6ef83cb0046 0x20ec41c899d1512 0x23e448386e1183a) (w 0x25c47f88890d76 0x184c01e89050b42 0x1ec47b8143121a 0x1dc47e88df1206)))) (q (q (q (w 0x7c48580091202 0x15747098060814f 0x1b8438483a90a82 0x241c08485fb1206) (w 0x243435d890511f2 0x242c03d88f70286 0x23fc01e801f1112 0x4bc0538497012e)) (q (w 0x1dc47e80091202 0x24143be859480c3 0x23dc0a1890d007a 0x11b400f890b00f6) (w 0x186004890100c2 0x1840de8f0d1189 0x26cc4d180a70916 0x25c47f86e11072))) (q (q (w 0x1aec01e801f1112 0x244808143121a 0x3de2030c07b11ee 0x149c45481090752) (w 0x22444586e100c2 0x243435d88f9120e 0x23dc00489010286 0x7c444890b00f6)) (q (w 0x23fc03b88fd007a 0x99c5fc4009812e 0x19b4126809e803f 0x324450403d8cd2) (w 0x1e2c0ea4061917e 0x36c3fd4077919e 0x846d5407b9582 0x22c42d801f04b2))))) (q (q (q (q (w 0x2643fd8209005e 0x36c07586990d46 0xd7456082e11322 0x36cc03d401f96ce) (w 0x7c46740218e66 0x64422f889510ee 0x24540c5819d0342 0x1fdc6b985810afa)) (q (w 0x7e4ac88b30a0e 0xada010c1b50041 0x2f40388ab704fe 0x256c28386c9190e) (w 0x1e2c68188ad1292 0x22cc1a4818b036a 0x256455c838f072e 0xccc392821f054e))) (q (q (w 0x1e2c63d402f8da6 0x29dc285818b0692 0x22cc01781a906ce 0x28cc50d8be30382) (w 0x233c2858d2c80f7 0xd9c0c581b514ee 0x1aec19888b30612 0x22601781a900f6)) (q (w 0x216c04484bf1a15 0x178c4ae407b80f6 0xc241918bc315e6 0x8dc3c782f28113) (w 0x94c18782770117 0x37e47108ae515f2 0x1b9435d895f0322 0x25e3c588cf0a0a)))) (q (q (q (w 0x25c45980e71b5d 0x17f4555808919c2 0x43c1b382c100e2 0x340c4a48505054e) (w 0x1ca44ac802f0352 0x304115407b80f6 0x256c49e81ed0bf2 0x2203dc2a700f6)) (q (w 0x3b1c004408990b6 0x2662418ac2812f 0x2c5204fc3330011 0xddc67940a78846) (w 0x2c636c885b056e 0x1b6415a838917c1 0x7f410180b08167 0x255a059c04d0166))) (q (q (w 0x1c8c54a40d58a0e 0x42634f8dc081ff 0x364a08fc04d0949 0x83a096c2050d06) (w 0x1d5c5ba408f811e 0x4ee29183c2825f 0x5264b2803112ad 0x19fa079c0f31379)) (q (w 0x321a0a5c687151e 0x271a0bec3490aa6 0x10476641818a96 0x2be418c830d04ee) (w 0x38844ef80c301a6 0x60442686e5123e 0x141424686cd0a96 0x13400689548187))))))))) (q (q (q (q (q (q (q (q (w 0x6262918a1881a7 0x3a8c10741a581de 0x26320d3cd810e9a 0x36c70341b382ea) (w 0x28ac35f8da88377 0xd242a98e07017a 0x240c586df1322 0x313a0e2c1c1117e)) (q (w 0x2a1437085df0872 0x263428585810fe6 0x7144b180d30a9a 0x240c589790d7a) (w 0x1dca0e2c1c1117e 0x240e281d580e2 0x82671784e4838b 0x358a10bcf430bf6))) (q (q (w 0x87e198885b070a 0xddc4b1800112a9 0x55c18342258122 0x12a40e886a31376) (w 0x331c555837f054a 0xad411281730452 0x17040e84157843e 0x2632116c1eb1326)) (q (w 0x26441a487d319de 0x255400089630dbe 0x80c116820f06ee 0x10e40b5821f02ae) (w 0x36da0abc96f02de 0xb5414c88bf0aa6 0xddc1128955042a 0x32fa10ac5df002a)))) (q (q (q (w 0x34cc2a88547100a 0x26342858db7013a 0x255466988bf03a2 0x5bc6ab81eb1326) (w 0x26042d085df0d7a 0x85c4bc81570bea 0x25bc0c58009038a 0x5d468e88be813b)) (q (w 0x34c000898d12aa 0x261447589630f16 0x88210fc009056a 0x27442d838503fa) (w 0x87c0b9820f03d6 0x2410b81570bbe 0x25bc0b781c51142 0x1b7c285881e813b))) (q (q (w 0xcc41e8898d117e 0x177c04e82150666 0x25e435e816f02ae 0x62c00481c5042e) (w 0xaf4107409d92de 0xeac0318f7c82af 0x1fc42ef89e9094e 0x385c2a08b3f1b6e)) (q (w 0x724360818b1a26 0x25bc28380d100e2 0x71636f81c1117e 0x5bc0e2817d1e05) (w 0x141c06886c10316 0x5f60e088bf12de 0x34c2a689c70061 0x25bc068817d12c6))))) (q (q (q (q (w 0x5f60e088bf0316 0x18142ef840902d5 0xeb4069854d131a 0x716038896f12c6) (w 0x3a5c1398a5f041d 0x5f44aa81c5092a 0x7040388881117e 0xbbc450417d8392)) (q (w 0x228204ec09d02fa 0x5f604e82ef1d06 0x1cac616885b113d 0x285c65641c581a6) (w 0x33c41e883570fa6 0x7160e289630dbe 0x8562ef843902d5 0x2740be81c50011))) (q (q (w 0x152c10a81b2813b 0x216c4b18f4301a6 0xbbc4c2800918fa 0x5f646d83671972) (w 0x5f20d9c0d31319 0x2d147a7417d9d62 0xbbc004899110b6 0x25bc1708eb102fa)) (q (w 0x236c29f88a106ba 0x255410a800082fb 0xad40b98aff0ee6 0x60c22e817e82e7) (w 0x27604e817c82ff 0x5f6025804507e9 0x255415b8f190955 0x122c1d580351d36)))) (q (q (q (w 0xfd430383cd07d6 0x34e423685670bd2 0x263435d8b830566 0x1b7c034810f0286) (w 0x7162fd83f08307 0x83a10bc5f50811 0xb8415b820301c6 0x1b641c4879f1d62)) (q (w 0x87e15a810d12aa 0x5ac1a48cf51de5 0x20541408991041e 0x87c4b186df11d6) (w 0x87e15a8143131a 0x32cc24783c902c1 0x2a242888c010306 0x27a44d2852111ea))) (q (q (w 0x20ec41c88bf00c2 0x16841e886e11326 0x26044bc816b0dbe 0x85c3b9896312aa) (w 0x4403481731aae 0x22841778009043e 0x50c4c686bb1d0a 0x18fa008c941013a)) (q (w 0x377405484590a06 0x120c39482a70bfa 0xb84066873a80c3 0x3363cf86df19e2) (w 0x1820b0c9a50435 0x10d431f40618286 0x60e18d888482e7 0x201a10dc10d1715)))))) (q (q (q (q (q (w 0x43444a421f8546 0xf5441742259126 0x166c271859c845b 0x1860308010849b) (w 0x966459810d1161 0x1a42133c04505c1 0x8e4130865f040a 0x17f47bd8f250c7e)) (q (w 0x8e63948143054e 0x10e431f83bb0131 0x50c15a86d90712 0x1ca41538f250bfa) (w 0x36841ea8e4a84ff 0xa0e1dd84db07e6 0x22640a781611015 0x221418d828314d6))) (q (q (w 0x9fc00482ef1146 0x223c1cd84830286 0x18447bd86410bfa 0x58639482a71e4a) (w 0x1d2c10d85111291 0x21743ac89a50232 0xd24372871d10ca 0xb54519804f017a)) (q (w 0xa1413082651556 0x9640a181490c22 0x2ba40c58729111e 0x3b1c36b8446809f) (w 0x24027879f0c7e 0x19040b0822505de 0x17f41cd8f7b1e4a 0x443948143054e)))) (q (q (q (w 0xe3c621865e809f 0x20543d4845b0f3e 0x3dec44786df0286 0x17f413c8729054e) (w 0x4662fe82790472 0x5c00c83a307e5 0x1b7c13c825f1266 0x2e1412f893282c3)) (q (w 0x464027421b8dbe 0x4344a7404f8022 0x197c7bd411992ba 0x1ca415382811d62) (w 0x44030804f080a 0x18618d8184809f 0x2ac1e281710629 0x154c5e98b190b02))) (q (q (w 0x1fdc41c89b30dca 0x26943a582531086 0x141435f86e11076 0x8e61dc8a2c82e3) (w 0x22130cd1d0011 0xa9c6e442658626 0x177c3cc835502de 0xd2413b8133046e)) (q (w 0xc2418e830f0c22 0x26a457c86410c06 0x43c1b38d5315ca 0x6740a386e50d76) (w 0x8261048f4284ff 0x34c4141ca890bb1 0xc741878839172a 0x34cc5e186e116fa))))) (q (q (q (q (w 0x25744ad85a10bc6 0x152c37286bb1252 0x3532144c54f0a8a 0xc3c41c8349172a) (w 0x16846788b7d063a 0x234c6998bc30dc2 0x31f420088c911aa 0x17f421c82090512)) (q (w 0x154c0ce86e50d76 0x9fc2a580bf0a8a 0x9fe004804f0022 0x31f459c83311165) (w 0x264c77988ca8513 0x1e2c45288eb0662 0x22ca151c541056a 0xa8c63e8289035e))) (q (q (w 0x442a9854b054e 0xcc40d78b388513 0x22dc2f181328547 0xd7a099c8b91176) (w 0x354c4d48af904ee 0xb7e37281931a5a 0xa8c20088d70075 0x17f421c82090266)) (q (w 0x1aec16f8009054e 0x4413f828906ce 0x3ac415b41338012 0xa8c45886d91a6e) (w 0x141428582a7148a 0x9fe00880090266 0xa261a883531459 0xf9c41d8bd30a42)))) (q (q (q (w 0x253c2d082710bc6 0x3d0c4a685fd0872 0x24944a886bb020e 0x2d0c5e941078aa6) (w 0x17f421c894f0bc6 0x34744a486df129a 0x23342a981071e86 0x12e2083cd1d0662)) (q (w 0x1b6424a8a5f1a6e 0x182c01b83a68547 0x34dc16d86d90972 0x13d428586d9056a) (w 0x87602e821c806f 0x9fc08388b1006e 0x1424282850b09f2 0xde00480110266))) (q (q (w 0x2ce4b280b30291 0x41e2ef820909e1 0x31540588db712ad 0x17f410488eb1d36) (w 0x41c05986df056a 0x41e35f8db68163 0x335a058c19d0161 0x1f9406f873b03ca)) (q (w 0x333c4758e9b1326 0x31f469380b11182 0x4401b80b30dbe 0x228a01bc009056a) (w 0x10e406740b18352 0x31f444341338bbe 0x42a9827f912a 0x227435d83670076))))))) (q (q (q (q (q (q (w 0x221468e88930a0a 0x3d0c099403b8012 0x2444283310076 0x154c2a5827e8077) (w 0x1d2c05583c484ff 0x13844d289b30fee 0xc3c41d88391086 0x1aec5e186e1063a)) (q (w 0x82215bc50b0dca 0xd1a16fc0090bee 0x1b6424a8a5f0616 0x221c0c88db71126) (w 0xadc44a86df18fa 0xec13f82df0266 0x1c0048367113a 0xe84703403b8d76))) (q (q (w 0x5f403183c68267 0x1b7c1738133140e 0x7c475f427f856a 0xf6c23784ea83e3) (w 0x4ce36f813304fe 0x9fe0c58e5d1b71 0x15047798a070c29 0x4cc282827f15f2)) (q (w 0xd24117843703e2 0x304c4c8873b10b6 0xad436f8c7d1b4a 0x94c04541338dca) (w 0x2b9417b860304ee 0xd9c57c8d531352 0x44a045c6e50d76 0x9fc04585050a16)))) (q (q (q (w 0xec099878b1b4a 0x3ac442d408b8012 0xe32099c0090227 0x441ae8133054e) (w 0x4401d808b036a 0x142c458403b809e 0xec058408b8a0a 0x282a01bc009006e)) (q (w 0x252c00085df0872 0x20da01dc6d70db2 0x282a099c377043a 0x252c00085df0412) (w 0x1b7c36e89590266 0x256420b8bd28267 0xe24505869f0076 0xad44a985fd0872))) (q (q (w 0xee4c8822f0692 0xea099c1130266 0x25c4089813316e2 0x240278011006e) (w 0xde00880090626 0xfb44888e8903a1 0x121c204820500e2 0x17f463083430f0e)) (q (w 0x13c3cf8bb90c5e 0xd741ab80110e4a 0xee1ad8c1506b6 0x2562089c4bb12b9) (w 0x42c00841338d16 0x47c4ad403b8076 0x1c940cd803a83a3 0x14241a2419b8022))))) (q (q (q (q (w 0x8dc3cc835483e3 0x94e0068958846f 0x22ca13fcd170b01 0x306216fc8b1001a) (w 0x8ec1cc42f386b6 0x3a46d8408f811e 0x221c0d788848477 0x16142c3854d0a16)) (q (w 0x68410842ff8316 0xc4e3628a1e860f 0x1b0c4ce89a515d5 0x3c463743158c26) (w 0x1b1458543239162 0x8e2192c00d0062 0x94c4a542398fae 0xcce24b874884a7))) (q (q (w 0xd0e23b846d1929 0x11dc2368cd90bfd 0x6400b8492868b 0x244c0068914869f) (w 0xd8600b85fe86ab 0xde628e852d069d 0x34d21bfc477069d 0x26d46554385854a)) (q (w 0x22641c9cf590723 0xe7629384b2872f 0x237c1fe84990689 0x23ea1d7c3bb09b6) (w 0x26cc17543b18592 0x2f409142eb9346 0xf0e1de89388773 0x221e2c3c917a1)))) (q (q (q (w 0xc3c5ca43318662 0xf2e2f08ca4861f 0x22106c52f0419 0x5c45e143cd965e) (w 0xf4c65741718a0a 0xf561e98e6687a3 0x3fa07ac0f50011 0x39c00440ff88fa)) (q (w 0xae615c800881cf 0xf767ac89b51505 0x254209dc0ed0275 0x2c821f3c989009a) (w 0x1bc10b894f0bca 0x50c1298e2b10ea 0x85e260804d001a 0x220f2c1e50011))) (q (q (w 0xb6c004425385ae 0xb6e174800885af 0x22174c9910011 0xcbc00442d985b2) (w 0x3be0778008865f 0x3e216ac2d50011 0x3c400440f98582 0x37e06f800881e3)) (q (w 0x2206dc0db0011 0x3ac00440e381c6 0x3de07b800881d7 0x221f4c6d30011) (w 0x1b5c00443eb8db2 0x7ae0f5800887db 0x2215ac2b50011 0x7b400443298652)))))) (q (q (q (q (q (w 0x7de16081f683db 0x22168c2d10011 0x274c004433d867a 0xffe555800887e3) (w 0x22205cb170011 0xcec00444159602 0x105e59880088677 0x2220fc9d90011)) (q (w 0x2bec004442395c2 0x10f66098008884b 0x2221fcc770011 0x33c4004444199b6) (w 0x111666880088887 0x22223ccd30011 0x31f4004444994aa 0x115e4df800888ab))) (q (q (w 0x2222dcbc10011 0x317c004445d9a6e 0x11c651e800888d3 0x22239cc750011) (w 0x30ec00444779942 0xe861d0800888fb 0x22240c7cd0011 0x23bc004400b8016)) (q (w 0x128e3a080088927 0x22252ce5b0011 0x127c00444a79a76 0x12ae4dd8008893f) (w 0x2225ccc9f0011 0x1d3400444bb9a06 0x13161608d50897f 0x2207ec2c101f9)))) (q (q (q (w 0x355c00444c998ca 0x13364e480088997 0x22269c9090011 0x2ca400444e19ade) (w 0xd1e1a3800889d3 0x3c7a277c7730011 0x3dcc00444f18582 0x14267c3800889ef)) (q (w 0x2228bcd190011 0x2ba400445279e86 0x14ce59380088a63 0x22041c0830011) (w 0x2bf400445358f4a 0x14e64f380088a6f 0x2229ec7d30011 0xe240044437886e))) (q (q (w 0x14fe1608a6a8713 0x22136c26d0011 0xb0413145438f6a 0x151e31c800884c7) (w 0x222a7c7050011 0x1f6c00445518c16 0x15ae3f080088ad3 0x221bbc3770011)) (q (w 0x10e4004422f845e 0xbee16082fa8873 0x22185c30b0011 0xb040c342998532) (w 0xb061968008830f 0x220f9c1f30011 0x1b400440d781ae 0x93e127800880db))))) (q (q (q (q (w 0x22196c4e50011 0x41400441a98352 0x69e0d38008820b 0x2200fc01f0011) (w 0x2c400442098412 0xbe01780088163 0x220acc1590011 0x84004407b80f6)) (q (w 0x2ce05980088043 0x22151c2a30011 0x4240044215842a 0xc8e19180088213) (w 0x220ddc1bb0011 0x69400441d583aa 0x266488008834b 0x2a1a272c661009d))) (q (q (w 0x1afc2f3818d0486 0x266c41d899d13d2 0x192c324871f0d1a 0x90e41c89b30e42) (w 0x13c2b6c3a90dc1 0x33f22b7c6bf0bc6 0x15e610485270bbe 0x10e64ae85f50871)) (q (w 0x6c42bc895b0ade 0x7340e382590a22 0x5244a4892912be 0x20f465a456f8286) (w 0x258c2bc895b042a 0x168432183ce8af3 0x2a243dd87af0872 0x184c37088391e0a)))) (q (q (q (w 0xcc4293895b042a 0x144427e850d04b2 0x14c44b186e50af2 0x252435f892912be) (w 0xf3e2b781430292 0x3c141cf82b10471 0x20ec4d286e50c26 0x210441588391366)) (q (w 0x18628880608473 0xa262af85590511 0xf3c0d8856f1d05 0x10e626f8560879f) (w 0x17320c2c5110309 0x37406044df8d26 0x25641e78121024a 0x2332060c36714ee))) (q (q (w 0xdfa27ec04d001a 0x269c541437f88da 0x9c1d2446d8a16 0x12641a283f3030e) (w 0x237c1dd83af1c86 0x4ec225434589b6 0x4ee24a83b50ad2 0x4ec20380dd0895)) (q (w 0xed42b4818914be 0xe5c4fa413b892a 0xc6c260804f05de 0xed42b48e8d1ba2) (w 0x3bcc2a080dd092a 0xbbc45143978312 0x15a47148397075f 0x62406e8495076a)))))))) (q (q (q (q (q (q (w 0x112e1778884872f 0x62410680dd072e 0x62624a83b50ad2 0xe6426c8f090895) (w 0x125452f82a3009e 0x3c2c5c1837e8547 0x3c241d784a6872f 0x50c24a8a5f0fca)) (q (w 0x2e8c4048caa8a63 0xc6c17789f51132 0x37ac25383c90d3a 0x19841cc83971e12) (w 0x297c36f8dd1009e 0x14c415184c1092a 0xa8c0c4821a8547 0x86c176813a8313))) (q (q (w 0x15a2151c1890aa2 0x4ec24a83b505da 0x19e4396413b8312 0x16541fe81cf014a) (w 0x73c2cb43978b26 0x26c1cb8483090a 0x9c0168141047e 0x1a6c25b856309e6)) (q (w 0x37ac1de8f3b0026 0x297c1be84d91e12 0x62424a86df0bd2 0x297c3df813b0546) (w 0x86a04dc2a3092a 0x248209dc09b0a46 0x5341a741418022 0x26c2918519092a)))) (q (q (q (w 0xe8c2fe83f2829b 0x6e400b8013074a 0x148c09d814d0906 0x24ca04dc09b0a32) (w 0xf1209dc51b0a52 0x20044e783cb00e2 0x212c428845f1512 0x17145f28cb51386)) (q (w 0x255430986e50bc2 0x255462684c2829b 0x14f41c64189928e 0x6e6152809f0392) (w 0x1fdc0dc82171125 0xf0443a88391086 0x15344aa894d0312 0x6264a4809f0a4e))) (q (q (w 0x1e120dcc1431295 0xf3410780b50092 0xad422484b9148a 0x624466809f07d2) (w 0xc205ac2650372 0xaec1724031801a 0x1745de4189848a 0xd0c52b8459170a)) (q (w 0x158c64a83d90bea 0xb5a0dccd410ace 0x30320e7c6990d52 0x325210bc6c50636) (w 0x258a11fc9331b16 0x17dc2dc407b80f6 0x2562132c3b70c52 0xa8e2508505079e))))) (q (q (q (q (w 0xff21a1c0c11229 0x2a321bec5f7028a 0xb8415a8349128a 0xdac60b81f905ce) (w 0xe5e30986430dca 0x24521c8c3911e61 0xe221dac05103aa 0x3a46b8438987d6)) (q (w 0xf5c13983a4878b 0xeec6f880af07ea 0x129e077812288b3 0x11641f2817d05cd) (w 0xeec1fe83f50bda 0x2bc24a86b50d4e 0x10ac29d417d9be2 0x10b4227836088b3))) (q (q (w 0x1b542fd89ef07f2 0x2bc24b86b10776 0xd3a057c17d1be2 0x136c2918cd9191e) (w 0x83c02d88df0776 0x1b5405786cb1be2 0xde4271845882fb 0xf6c1ea84d107ea)) (q (w 0x284114434f80b6 0x10ac0258489024a 0x31471a83f911d2 0x5f41a7805b0bf6) (w 0x1b543658df1041e 0xeec05783c511be 0xfcc02d83a48143 0xbb44ee40c587fa)))) (q (q (q (w 0x31424183ac82fb 0x2bc6f886d50d96 0x2842fb83f907b6 0xfe2062c3bb00b6) (w 0x3141d2834f80e2 0x2bc36580a10bee 0x2861dd86d51be2 0x14ec29586270559)) (q (w 0xc6c1508b04815f 0x112c1d786c105de 0x27bc308826b018b 0x120c22f80a10daa) (w 0x1622150c3bb090e 0x28406286110426 0x2dc15086a504d6 0x14746b8802701f2))) (q (q (w 0x121c23780af092e 0xfcc22f842b0906 0x17dc05083bb07f2 0x1b741b140b789ea) (w 0x125c2738d711006 0xf944e082190a76 0x1b54260804d11d2 0x3e2062c577016e)) (q (w 0xcc0d884e31de6 0x9946b886270a76 0x1a94353897f0b72 0x17dc05083bb0daa) (w 0x39ec00e40338aee 0x2841dd82ed111a 0x76062803305de 0xce00e80a104d5)))))) (q (q (q (w 0x8f41dd87290131 0xe941778019045a 0x224426d852300d2 0x2dc05083bb0066) (w 0xcc04d826a8067 0x14ea00ec0a1003a 0x1ac402e82651122 0x61c17d8d7119ee)) (q (w 0x2841dd86d5003a 0x126447680f8803b 0x7425a84b70d62 0x17dc05083bb0daa) (w 0x1747188016803b 0x125c1d382650067 0x12d458d84b30d62 0x742fb83bb0daa))) (q (w 0xe9c23780948133 0xeca04ac49906c2 0x28404a8d7101c2 0x264297851f0066) (w 0x2561dd85f7003a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,106115557105821),(2,869298092913451057),(3,548888),(4,9003002017000365203508),(5,959364588171894836),(6,16979255381),(8,16107708528),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(14,1085493418573135925),(15,1062220261448663771869608583220),(16,64684652508751575856627764),(18,115465919339359775612452942),(21,13221699717),(23,76473450385145256701771828),(24,8322211925),(25,8892375598502013075591),(27,12952928308),(29,139101174464624),(30,61146779990770191806619569453269368848),(31,124832438029156795909070918),(35,127557309071495),(36,16980598956),(38,16980287575),(39,15101075568),(40,14362001473),(41,4612122915425703157785),(43,32705024220259803067879527145844846429849164202016),(48,4612154439521435623444),(49,123160269267102),(54,959354691828981812),(58,386578382959305066761281567924922548912145),(59,106393368044172988272779293),(61,7896075742395927019572),(63,9335178530961013309619),(64,4058752123909836103709),(65,869282149794218036),(66,130302598054029),(68,106115557081140),(69,954848891298914397),(70,14430126287),(71,8855477605101806321777),(72,14429765779),(73,73753035317191153055801508),(74,1085493418572939317),(75,125907034923060),(76,1085493419043364917),(77,15101255893),(78,131956429299824),(79,139101174472756),(80,15369674905),(81,1031445275242373267),(83,14020088513050675093573),(84,127558718193797),(85,940940819941250617650820399181),(86,1044961019443609733),(87,40047699459092883851810911001029214364),(88,138546787024920),(89,1135024766794563636),(90,9335016388178475647028),(93,945858736420978835),(95,876630),(96,963876433397809238),(97,309517049934625066598818816032),(99,954848886466486293),(101,131956899356846),(102,9445867991055841198236),(103,1035953268822188056),(105,139104327958615),(106,9298113844446847803421),(107,1013430326977044532),(109,84122639949876),(111,86321663205428),(113,117107988783156),(115,86321931657268),(117,84122639835188),(119,117108257234996),(120,86321663090740),(121,1098995421160906885),(122,117108525670452),(123,117107988668468),(124,5756068780064155664437),(126,954848893111279669),(127,1139543211977195725),(128,1108003720129036441),(129,14430150809),(130,1107994920008982580),(131,3837359668178192695325),(132,116011362844724),(133,1139543209829449916),(134,15100207189),(136,702640713217089569),(137,139103657705574),(138,1540285504225009689),(139,886439425257561279649062641747),(140,1035951623716372582),(141,633898146455062669634592882864),(143,139103522553943),(147,959354692097482888),(150,131956899356850),(151,115465624150917801633890374),(153,139103255052384),(155,120407060545683),(156,1585320401322631193),(157,1139534415615680711),(158,1153060607929049303),(159,123709488226502),(160,16107044928),(161,16980385985),(162,132505782591621),(164,138552828133500),(165,633898146602654646519524098222),(166,4868303237699082711736079260287060),(167,13208620941484076343320),(168,16577765509),(171,131953408917636),(172,7895895596213285339188),(173,7748189982017836973216184903639070),(175,7121298993149788815517),(176,8560302678328850612356),(179,106115624312989),(180,132506252222621),(181,131956832239721),(184,4612154446120653176863),(185,1135037413527888044),(186,309517050192924524573888847897),(187,4612109403525766094877),(188,123155503644737),(189,1085493419378843801),(190,689125516221259806),(191,932349587209052314),(192,4612122915425703165972),(193,5756068766864311230488),(194,4612154439521905385492),(196,135252682326188),(198,520010609654045720836650860347833543065631),(202,8264852992934283845665),(205,16980123760),(210,1013427027905290292),(211,1080982118807576628),(212,138548733771828),(217,131949717749847),(220,1040455223410688064),(221,10268860468),(223,4219246330294658315468693994274948),(225,15100780697),(226,1135039062862471301),(231,135800693096500),(232,139103523487844),(234,125907034644532),(235,1616859344019447902),(236,1157531218247622792),(237,74357793388417197140197542),(241,1315079681447600132),(242,11611185204),(245,11074052148),(246,15369281588),(248,309518561313305554164122075180),(249,15504023604),(250,1139528366354497600),(251,1026915284114505781),(253,161631296610310),(255,1080990365010173982),(256,279807698175895012607363776544),(260,127558718332980),(262,117111746961555),(263,131951194325124),(264,4612122919271846379549),(266,1080989267847356468),(267,14020088513048594522141),(269,123709488201875),(270,16174817415),(271,9445818460806594437293),(274,1013427578130858008),(279,125907034955828),(280,139102516387987),(281,1720442135448510495),(282,1966311),(283,32038895686787773401235486),(284,62642404882371106219488308550749929525),(285,117108525703313),(287,596757224676839743213832044608),(288,13208337187768711503919),(289,4203844295167190426645003827241622556453019679),(290,12483674284),(292,13578406981846893895725),(294,1153045214363517088),(295,14429765684),(296,8523422700980581638276),(297,1098981675118133300),(299,12819341489),(300,1013427578130890780),(301,108211478896886720404004943),(302,4949474988141426546028659145416852),(303,135255031505111),(304,117110941655092),(305,139098422173749),(306,1099010815599329485),(307,12751806599),(310,9445872508950931791924),(312,1693478818444795988),(313,14295441541),(314,37783433390982036237852701),(316,127558450077903),(317,14020088505353087230043),(318,1040437628741451942),(319,4058720597063177322528),(320,1892484),(321,1022658462396072986221040287822),(322,132506252222623),(323,9445818460806795747517),(324,32040039443471537736613919),(327,13208765033582005379110),(329,127558852821127),(332,1080950232232017972),(333,1139528367697231896),(337,7896075727001489162325),(343,945843343459516563),(344,115465993126336620609208367),(345,1013422629388877957),(346,1466420),(347,20771337627078145682051410975177211933),(348,12013690932),(352,1031441424602669108),(355,37782695435645196773670965),(358,881448370804924729788666912789),(359,309519165776233357734404456468),(360,103914923008052),(361,125359158239381),(362,103365100077108),(363,1098976176620339252),(364,1098981675118002228),(365,95118292983860),(366,132502963724421),(367,1139528367697264668),(368,1556646),(372,16510337076),(373,124826203034163481707995218),(377,127006546477231),(383,7139886074005424758706061074628632),(387,4612122919271846354961),(389,959348643239198744),(391,2535576054278340768734262642180125),(393,4612194978517433884692),(394,126035128889807458127020068),(399,1153027619224281241),(400,1585320401323090000),(401,7822090597270244720668),(402,1531277205459083284),(403,8560149536147491823752),(404,103916399468596),(405,1153045214095073440),(406,1044961020584706100),(407,106115557072948),(408,106115556941876),(409,1098998719897116820),(410,106115557081245),(411,1892505),(413,103915527053364),(414,139100905906228),(415,1085495067304034440),(416,116561118134325),(417,963854439339966528),(418,574473397533615127269223890997),(419,135256305991732),(422,1085495067840979080),(423,127556637982873),(426,1139528367697559616),(428,9334921798841399500947),(431,32945590051500394952376348),(432,981900731069595794),(437,13245325257006199382081),(438,309516747924576128923100258336),(440,210015110283311),(441,127008962683013),(443,117110606028852),(444,1139542661952872654),(446,8892362087702593601669),(447,131956496613585),(450,1153027620096680081),(451,14094852772111974023247),(452,959372835448791092),(453,15237519568823500128294),(456,4612194981816908103740),(457,4612194981816908365884),(458,106389641527148872808505361),(459,74353550101282061042884673),(460,80273342496881),(461,132506252222617),(462,1099002018432000147),(463,1711436585126027349),(464,689132665597231156),(465,108311694327940),(466,109411205955716),(467,116008275722372),(468,113945870693662265891635229),(472,114852565098909482709590053),(474,1031441972680376372),(476,10268770325),(480,25233858661),(481,70126184003809825900249221),(483,1026937276964839556),(485,13134644792563942072388),(486,1098981675117879348),(487,1013427578131193942),(488,14430101663),(490,968387732492722311),(494,37783101291041914310008861),(496,125908847075492),(498,1035945575865442438),(499,68176902283348),(500,16980549684),(501,16443416628),(502,16443547700),(503,1062975419496824969),(504,990909030103982132),(511,1044941228032983092),(512,1035953269224841246),(513,15053020595190753755202),(515,112709740839044),(516,127558852550792),(517,134153036398644),(518,113809252466820),(520,1080990367291875392),(521,120406322233476),(522,139098758094900),(523,1098976177224319028),(525,5192920853160968408155732638793927),(526,933444573054567718107344601165),(527,623995531359238160629116338228),(529,139100905914420),(530,1108019661637845044),(531,1433759),(532,1892542),(535,8560316192426536075462),(539,959370086669557812),(540,3791284592382675540214807494145994126824554516),(542,16510214196),(543,968361341596360756),(544,134698496589876),(545,14429962292),(546,139101174136884),(547,139101174267956),(548,134153036267572),(553,1080990364607520792),(554,118210453299252),(555,117112082309172),(557,959364588843016244),(558,959348643239198748),(564,77378373745313420347080756),(565,831929559901757939104627564577),(566,37782510954689810357551133),(568,9445872513898734166068),(569,968358592548855860),(570,1892567),(571,1031422181739896884),(574,1139527816666357812),(575,869299742584144005),(576,1044926383015370804),(585,8117436673482284015668),(589,4237311747681774479715133414076786582412017710),(591,15369142324),(593,945840594076459060),(594,117108324327476),(595,117108257128500),(596,1107991623152009382),(597,135802303709236),(598,127554490237063),(599,1842030525603495980),(600,1013427578131185728),(605,1008923427472613428),(606,1108019664926843070),(607,87971199082548),(609,35063018201412597824348177),(610,954848892909838389),(611,1035953271506542656),(612,117110941622324),(613,14295277620),(614,125904350126132),(616,14899929286),(617,139105066647604),(619,15101255887),(620,123709353599109),(621,125909182669013),(622,16846086342),(623,13208364209916567248934),(624,139098758258740),(626,16175079617),(628,5460799257900634308660),(629,9076807008792956420254),(630,609140252142318315476731732115),(631,125907034505268),(632,702645110458195989),(635,5608481308422950846488),(638,139098824826910),(641,127555161399429),(644,1892404),(647,1157564208629153856),(650,12953559197),(651,869290396601188404),(656,126035128903318257009442861),(659,15369470004),(665,73752740007113499922038812),(666,783716505653289012),(667,139098758209588),(668,1044961022799028276),(671,8744801651408015507509),(673,9445872508950931685428),(675,604168542015505107841442095156),(679,134154848575540),(680,120960574447668),(690,116561118134297),(692,990909030104334388),(693,117111142899764),(694,309520072839555492371090653213),(696,114852565098911131977089069),(698,37782326446705681499455508),(703,9335151509363181977757),(708,129757741752484),(712,9482639885309171630216),(716,34156139369264188121022502),(723,15436906723),(731,118210453455007),(734,1062977070777794724),(740,14130701413602044723238),(749,15973802199),(757,77380587377115861690359832),(760,1080989267780247616),(771,122060220711091),(774,16980123837),(778,9076798001589674623108),(785,13429788193594314162220),(786,963875880353570880),(798,76171182117838041323208837),(799,1135037413527748780),(815,131407076245678),(825,1139538264443338925),(826,127555161415844),(833,131956899356863),(837,139103254085719),(883,9445818460808271995045),(889,138555311210682),(891,9445602263833345523871),(895,1711436585126035516),(896,4612194981816908087344),(897,135254628819103),(900,522479686162112606),(904,1153060608667254972),(923,1751958533056086060),(925,135252883652780),(929,1878069771875614780),(933,208915598770268),(937,9445872502353861918877),(942,3547421),(945,3252517),(946,12544222866021097381908),(947,2150170653798176453410861072367660),(949,3252519),(950,563013732478550110),(952,3350823),(955,3910970977696532979718),(959,14352044320389790793794),(964,633901471333153050184327233708),(965,117658348167263),(966,122609909473438),(968,1697925786579542076),(969,995412629462950021),(971,7121298999746992775313),(975,12953575596),(979,1040455223410417817),(985,3318097),(988,126035018123768025208995866),(989,14610298737421724516418),(990,1612345298226036774),(991,118207298977924),(992,1026900988382969956),(999,1535796200195457084),(1009,864771401797632064),(1013,113260906021007),(1018,279807698323500492044639010848),(1019,3514721),(1023,15385052987366054699085),(1024,3449189),(1025,896314743211597958),(1030,3449191),(1031,3481959),(1033,9335137996365679403184),(1038,3006791),(1044,114852565098911131977130029),(1045,3481969),(1048,15237560107816880586802),(1049,684627416702812184),(1050,7084252354570109820981),(1051,1008886589873487968),(1055,12544348967910376710164),(1060,657604719426961424),(1063,15503728812),(1078,1612349146651205670),(1095,140752589430941),(1118,132506520756388),(1125,711649014467035166),(1138,1085493419378278533),(1141,14429864071),(1144,8265145769249046364316),(1149,14020088513050473963580),(1167,37783211944482009554321440),(1171,127558852821190),(1177,119861197504711),(1179,15385147564608570695757),(1183,132505111412872),(1187,15302557813),(1193,135252883685548),(1215,1112516666678870180),(1219,210013029621791),(1223,1108005369530695884),(1226,210015110283326),(1227,1540282755446382614),(1228,14430027942),(1230,3416421),(1232,1107994921686679684),(1233,3383639),(1234,3416445),(1238,1071984270166614182),(1240,115465624610289911897849959),(1241,3383679),(1242,3137917),(1253,123705729687688),(1254,106113543643272),(1255,13208364209916567396422),(1259,725165861937610782),(1265,36876406926330942429200416),(1268,3416405),(1270,128105990357056),(1273,1540281106178498585),(1276,15503909074),(1277,210015110414430),(1279,117108727029907),(1283,14899929223),(1284,5192920853160968421677524556570796),(1285,1035953273654026336),(1286,689125514073587740),(1287,869283249036443676),(1288,309521886228302928163606331430),(1289,7010478906672380321934),(1291,12953534641),(1298,1657386792527913008),(1302,262470492037476332793191841836),(1306,118210855846020),(1307,12987016787981905371153),(1309,123705729687700),(1311,1139531666433941652),(1312,1153054010858799257),(1313,1556615),(1314,12953313415),(1316,16510337171),(1323,127557107761288),(1326,9445818463007429730480),(1327,14430126215),(1328,1080989265095893016),(1329,9076807008793224528027),(1330,14899929254),(1334,1556655),(1335,3514709),(1336,9297843613625530097688),(1340,1085495066498465928),(1342,725165861937872960),(1344,725166961448943632),(1345,1711436584387518493),(1346,3449209),(1348,3383655),(1353,1157560357117903009),(1356,4612194981816908103728),(1359,131407076188334),(1364,14020088513050473963612),(1368,14429864102),(1369,111225344864159682556985361),(1370,1085495066498482312),(1375,117111746961556),(1376,87971199090833),(1380,10738671761),(1383,1044961022799683748),(1390,623995533130310267332200071364),(1391,130307698565256),(1393,4612122919272450531357),(1394,309521886338924840862301519904),(1395,309521886338924839761984585760),(1404,4501442454832206561312),(1409,1585329197751197713),(1413,102763306875732796166021140),(1415,1153027619291390109),(1420,210013029638203),(1422,127006076666023),(1423,76473450466227646140825776),(1424,1860048775491149918),(1433,1044931881580273797),(1435,864776896871931929),(1440,12987070831177568067609),(1448,117108659953811),(1452,563003283292282909),(1454,75566940623001156840734867),(1457,113260906135695),(1463,4612068869479717904404),(1465,12953370783),(1466,1720442135448969310),(1467,12544348966810663755796),(1471,13171538285660035973180),(1474,14430027923),(1482,33551491928950896100589612),(1484,7221260810945623479514783197593604),(1487,4612194981816907989030),(1488,91819959591047),(1489,1612350795918647366),(1490,1153027619291398301),(1494,15238055567002373464151),(1496,7748727293939270622022410609287230),(1497,15827743311141397766173),(1499,12987070831177568526368),(1500,132504104681649),(1505,68726456811580),(1507,563007133730701341),(1508,13208765030283403370534),(1510,127555161415816),(1513,68726456827966),(1514,107601666485341776270606372),(1516,9445872510600199495868),(1518,123708011389076),(1519,27918237800),(1521,1153027620096696473),(1522,1080990368634101844),(1523,1035945576267300947),(1524,1720443784515035223),(1525,131957436039345),(1527,15503704242),(1529,138553766846531),(1533,1859774),(1534,135251876716679),(1535,15503605895),(1537,954849988797194324),(1540,864796144500588702),(1541,37783211921961261162004511),(1546,139101174472878),(1548,127006345150639),(1549,27649802344),(1553,1359935),(1557,37782141889192951520952351),(1559,8560316187477793742984),(1562,1085494518889906311),(1566,35062427860559644097486873),(1570,135254360342599),(1571,1720443782971269151),(1572,1720443782971244575),(1574,1080989269122424916),(1577,14161166468),(1579,9445818456959444811983),(1582,7121298999747663880337),(1588,4612154446121257369632),(1589,210013231210558),(1590,123314603042287727034376258),(1593,1657386792460812336),(1597,4612122919274463871008),(1602,1153060605445120093),(1603,287231409033736142290602426388),(1606,8265100695865148883040),(1611,1720442134777831503),(1612,13577871053491706593360),(1619,8855301951524279926928),(1621,1711436585461653564),(1625,14020088509750529450013),(1626,1711436585461653596),(1630,277330608654923736974124138512),(1636,107598678076773038438522948),(1650,1139516821281710215),(1651,108312969494662),(1654,15503909077),(1664,210014103388219),(1666,139102919499972),(1668,75566940623003356736667826),(1673,14899929298),(1677,4169428086951623770150),(1682,127006345150599),(1686,37783211944482007742152735),(1689,4280113052794351124512),(1697,8560316187477793636484),(1706,1139543209829195929),(1708,12544348966810663755801),(1720,125908377288852),(1729,12986944727088997072925),(1730,8301994206003068993669),(1736,10738671751),(1737,127006345150630),(1740,37782769222625337754779677),(1741,120960574529669),(1743,91820295135380),(1746,12953264273),(1751,106113409425556),(1753,87421443252359),(1754,1720437186975481918),(1756,711654512695975969),(1761,135254360367302),(1763,194072191836261),(1765,1720437186371412047),(1768,125908847091925),(1769,869283249036984348),(1774,9445818463007429894320),(1775,107598678099293235598630948),(1777,1720435537103675423),(1778,1892530),(1781,1098999269653364869),(1782,127555161342105),(1786,12987016787982039638033),(1787,1153054010859307228),(1788,4612172460519766794272),(1795,1253524),(1798,5756073283106241740816),(1803,135254360342735),(1804,87421443276945),(1808,4612181467719021535264),(1809,1044931881714524295),(1810,711647912471830561),(1812,139102651064525),(1829,981897982155882520),(1833,16510140563),(1839,4058720597062372016160),(1842,1004416529646256264),(1844,1085495068646211720),(1850,14094852763865636397081),(1851,15100797081),(1852,1008928926910234782),(1858,15101075609),(1863,1468229559052197894),(1873,118208238657671),(1875,1585320401457225760),(1881,125908511531156),(1884,12987016787982039621649),(1888,1720497661390233703),(1889,14093875484396838723671),(1900,83572077821968),(1902,1044961019443912840),(1910,9335047910074916995096),(1913,14899929235),(1914,8892123365033083240584),(1916,8523188486857896902680),(1920,123705595469972),(1922,13909394532861196697679),(1923,1044962122311327879),(1924,120960574496901),(1928,108208159050442192588677190),(1929,107598678058758090038738980),(1933,15973802213),(1934,1819512527936544812),(1941,8264848494286016135264),(1942,16174760113),(1943,35063018201412598159900689),(1944,1720443784716410942),(1963,12819202207),(1964,1720443784716410974),(1971,10268868641),(1978,126035128804232467466305562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691014 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147c04a806906f9 0x761dd801d0132 0xd8401985390819 0x2afc6b883330d62) (w 0x15ac2fb86d501ea 0x2ba04ac3bb003a 0xe9c1f985690906 0x17dc1d28407081a)) (q (w 0x2541dd801d0ad6 0xcc23c8046812b 0x14e435884568067 0xeec01980948133) (w 0xce2fb801d0132 0x26435286b31341 0xeec00e856b0bee 0x2545fe83f8812b))) (q (q (w 0xcc20986a50d66 0x17dc00e856b0132 0x7b456740338776 0x762fb801d0066) (w 0xce24c849706c1 0xb5a04ac6bb0df1 0x8bc170409981c6 0x2de4d98ec2815f)) (q (w 0x261a062c54b056d 0x10c3bb41878aa6 0x15642af84028363 0x1a3c76081168427) (w 0x1fdc02b41178c86 0x190c41c88431512 0x31c278889280af 0x3bc08483f0818f)))) (q (q (q (w 0x8b60778e068433 0x1420ebc1d71745 0x1ef400083c9170a 0x814419889b019e) (w 0x140c11181f90406 0x226417681e5053e 0x190c0a7423d8bfa 0x228411a824f1136)) (q (w 0x20cc2698b5c829f 0x102c1e685a703ca 0x37941f484230a4e 0x1b7c21e82b511d6) (w 0xc1427686f2846b 0x127436f85a70d6e 0x18ac1f78b8484d7 0xbf412b822b048a))) (q (q (w 0x9ac29381ed0bf2 0xad41728de5084a 0xbb411a86df087a 0x1d0c405426b911a) (w 0x13541e485cf0543 0x1b7c27b83170a22 0x1aec176824f03f2 0xa8411e42ad893a)) (q (w 0xc2419d88850a22 0xc0c12281e505aa 0x33c2d082ad0946 0xfac1f688931132) (w 0x379444d849d04d6 0x10f415a82e511d6 0x8d445186bb0dbe 0x91211ec88d05da))))) (q (q (q (q (w 0x9ae17e825705ba 0x2f427b83170309 0x7ac067826b05aa 0x17e412b8b3284d7) (w 0x224c1358527093e 0x8f441984cb03d6 0xb9421e82351146 0xad46f286df11d6)) (q (w 0x2a211ec88d05da 0x149c0a884bd04ae 0x42ef80cf07da 0xad46f284cb1126) (w 0x14143e78b0a8153 0x1afc018810d112e 0x88c12b82e082a3 0x224c185826b8406))) (q (q (w 0x17e418480bd02a2 0xbb4293849f03da 0x95c2fe822282a3 0xc2c168820305c2) (w 0x54406780011126 0x225417682b51bca 0x22150c88d047a 0x3d5c4438c0b09ea)) (q (w 0x105c02688a3083e 0x444983eb056a 0x1292004c88d05da 0x80c12288330602) (w 0x1a9c00482e114da 0xc241508425082e 0xfac44c86bd0152 0x54406780011126)))) (q (q (q (w 0x8f444a82b51bca 0x15a2004c88d05da 0x13d442e899d17aa 0x3d5c4438c0b188e) (w 0x80c44282e1062e 0x79418580f518a6 0x102c16c837703ba 0x1341f588a30012)) (q (w 0x1af42d080011126 0x2a40a88899019e 0x379444d823d112a 0x2644682ed056a) (w 0x14404888eb1065 0xad4211804d03fa 0x1662054c2ed0996 0x7e42cf86110516))) (q (q (w 0x12042df85bd0456 0xfb44508035004e 0xad4096889b03da 0x9142cf8092804f) (w 0x10f445182fd055a 0x9c07d823505ca 0x7b429383ed0532 0x402886df1136)) (q (w 0xbb415a812d08a6 0x17ec44688930012 0x212c544814e804f 0x184c18b85110dfe) (w 0x402882351146 0x13dc013889914c2 0x24450888d05da 0x7cc53040279126)))))) (q (q (q (q (q (w 0xe5c451409388a6 0x2264284889b046a 0x1b7c4758027093e 0xad4449800100a2) (w 0xbb400480931142 0xc545ef4027911a 0x2a40ee86bd1146 0xb6416b88990612)) (q (w 0x24c45082b5093e 0xbb401383eb0012 0x26d462340a9911a 0x1aec2b6412d9956) (w 0x7b42fd84ac829f 0x134451814f1132 0x80c4758885112a 0x9c054830b01ea))) (q (q (w 0xad400488a10126 0x223444e800705da 0x1347598894804f 0x5b4219898e8127) (w 0xe0c35586ad04ba 0x1b3c2bf87110e26 0x7a413440a98c6a 0x114a0a8c15d029f)) (q (w 0x9fc69986411e36 0x1e4433819708ce 0x1c94450815102ca 0x154c1a483810706) (w 0x1b344438143112e 0x13d431a822f1126 0x305414d86df0152 0x5461ae879f06b6)))) (q (q (q (w 0x2a477686ad0119 0x544386829b0dbe 0x3054367879f0c6a 0x644643408d86b6) (w 0x23444284f10a0e 0x154c1a488930d9a 0xd744438143112e 0x19ca046c093045e)) (q (w 0x217c54286e10bbe 0x24e35586e30e3e 0x24c3898163029d 0x30541a483810d82) (w 0x50c44b855306b6 0x1b3c117835d110e 0x24e046879f0c6a 0x50c44b85eb15f1))) (q (q (w 0x1d4c38684f50dc6 0xd6c60a83490126 0x221c0a188970aa6 0x1e7c31a86cf06ba) (w 0x98c70b88948127 0x1ab4377852d1c96 0x1b3c38687110d46 0xde2054c0fd0c6a)) (q (w 0x12546e8814f9c2e 0x1c9402688950dbe 0x23404980fd0152 0xd6c60a879f045e) (w 0x125436f814e811b 0x346a049c04d112a 0x33b4048889b03f2 0x297c25a8deb0746))))) (q (q (q (q (w 0x13444a8093092a 0x24e45085530da2 0x63412181dd088d 0x26744d9818718d6) (w 0x29841e0883b1072 0x154c44e80071142 0x50c44b88990d92 0x2a4330803a8153)) (q (w 0x1984049403b9126 0x22640a188970336 0xd2460a808d0076 0xee1ae888706b6) (w 0x60a046c2b50711 0x13c47d808d111e 0x2254624885d134a 0x221c3cf83490136))) (q (q (w 0x228c44c86e506ba 0x14fc34340938076 0x2984067845f040a 0x1fdc5e982ff0bbe) (w 0x22145d2899510c6 0x24477c40a995c6 0x11fa0a7c0cf040a 0x546048883300d2)) (q (w 0x81426a8bc91135 0x53c52f815103f2 0x2a444a86df092a 0x1e7c1ab8a17011a) (w 0x265442f880d1132 0x221c04988970aa6 0xec451834906ba 0x33c2818280811b)))) (q (q (q (w 0x228c36186e10bbe 0x312442f8a851132 0x31142e740939146 0x217c406815103f2) (w 0x297c44b8553132a 0x225424a86df0136 0x1e7c1c08093019e 0xec451808d0692)) (q (w 0x226c2d0835d110e 0x225424a89f91132 0xd2404683810126 0xec1ae88870f3e) (w 0x24e00e80ca811b 0x2ee431585f90295 0x13d404a40a98e52 0x7a42c483e10c22))) (q (q (w 0x2284798885d134a 0x24c44d86e50152 0x1e7c01d88a3011a 0x2561a4835b06ae) (w 0x219c2c484671931 0x20ac229872b070a 0x225c2a9899510c2 0x226c45086431146)) (q (w 0x154c571888503d2 0xcd400e88a3112e 0x225c2a98ae3110a 0x2341178093012a) (w 0x221c3cf835b0692 0x23601d88a306ba 0xcd4134807910cd 0x2be444281e9032e))))))) (q (q (q (q (q (q (w 0x1b945dc862b15c6 0x1e644985050aa6 0x1c0b8868308a5 0x23411780791126) (w 0xd74443803b1146 0xd241ad83570f3e 0x24e12f8e4a80f3 0x9a413c85bd0866)) (q (w 0x1b7c50b81e90bf6 0x9e431b8092812b 0x221419a85fb012a 0x24e45186df02ee) (w 0x3bcc50381c51065 0x89427280930a82 0x8bc03c88971126 0x1e7c1ab835b0692))) (q (q (w 0x32d203cc08d0076 0x20ec11c89a50a1a 0x226c32085da8127 0x2563728f310e3a) (w 0x227400380930dc1 0x26cc04a40938d8a 0x13dc2888aa91096 0x1b940f288eb0a2e)) (q (w 0x22845308093056a 0x224c086889509ca 0x3b6420440939132 0x2be42ef80cf032e) (w 0x225c2a9850502e2 0x23444980790126 0x221c01d88a30dca 0x1c1ad835d0f3e)))) (q (q (q (w 0x1e6013803b8692 0xcb2046c4f51815 0x24e2f78097163a 0x25604580d51181) (w 0x25e23381a10b0d 0x6b40bf87eb1425 0x21d400688768153 0x256c2f3807a801b)) (q (w 0x32d401b407b876a 0x1b8441d82a3134a 0xed44ad86bd00f6 0x32c25d89488197) (w 0x3ae443b40cb8aee 0x6d40e488b30f16 0x1b44a440d58382 0x2c0c43b80d500ee))) (q (q (w 0x1b8442187f7119e 0xed44ad86bd00f6 0x32c4b2802f12c6 0x1de27088b280db) (w 0x1b6065896500da 0x1b603680e70105 0x7c041c47d1291 0x32c4b2857700da)) (q (w 0x1af403d86e11086 0x1e2a036c3b512b6 0x20a010c06d0042 0x119c0d08d330a0e) (w 0xbc4b1802110ee 0x1af403d80cb12ca 0x259403b83b512b6 0x48a010c0c10196))))) (q (q (q (q (w 0x5141fa402f81d6 0xbe033802e80db 0x12fc10787291481 0x12fc41b4067839a) (w 0x110a03bc02f00ce 0x1274531407b86f6 0x1dc0da807b0956 0x19c41b80db08e6)) (q (w 0x110a017c021005e 0x269465a8967045e 0x13442a08f5910ba 0x19e6e9851107b6) (w 0x1984033808f12d1 0xf1a00ac00f002a 0x16c1ea83fb0bee 0x25bc00784eb08a2))) (q (q (w 0x5436f84d100c6 0x93a00ac94b036a 0x11c200ac0150096 0x134426e806311e2) (w 0x12c1c184428097 0x29f400a81a907b6 0x8401781b506ce 0xbc0108ea30992)) (q (w 0x12e0e68d90802b 0xb5a00ac02f002a 0x31a2017c0db0572 0x944268816b0a82) (w 0x15dc25d8a3509de 0x1c40dd818b01d6 0x7ac51a8d4280b7 0x1c42fe8a7909de)))) (q (q (q (w 0x15dc25d80210376 0x11a42494063802a 0x25407383310382 0x19e27a85770e56) (w 0x19c03bc3e90a9d 0x381a033c5770976 0x1dc0d481a700b6 0x54010806300ce)) (q (w 0x8622281a8802b 0x13a202dc54b17a5 0x252c4a68955012a 0x18c10a800080c7) (w 0xad4224843707da 0x36bc01086f5002a 0x198401b402197ba 0x282a010c02100c7))) (q (q (w 0xbcc00085df0412 0x8400a894b0112 0x18c10a4067856a 0x6a4184849f1786) (w 0x19c0458021013e 0x8404f81a90662 0xe82010cbdd0976 0x8400a810d0096)) (q (w 0x19e2f280008097 0x53203bc037002a 0x252c04a80370cc2 0x253436180e70096) (w 0x1dc05a81a903aa 0x8407780150982 0x1de1d483c08097 0x27a443d87f1012d)))))) (q (q (q (q (q (w 0x388c2838b77054a 0x24c10388b712ce 0x123401080e7017a 0x1641ff8031021a) (w 0x7544b9407b802a 0x83c04e85e700f6 0x12c01080db01d6 0x18c00a810d0bbe)) (q (w 0x1ee15a8bfe80c7 0x5600a80630001 0x541d0807b129d 0x56025802101de) (w 0x3c02010c55308d9 0xbdc680404b81d2 0x20e064818480c7 0x23e0cf818f10d5))) (q (q (w 0x24e41b81a30035 0x25e0d181991149 0x36c00d818f1195 0x23c12c401b81d6) (w 0x2e84092824f00aa 0x62c7b380ef0036 0x15618b8b6e8037 0x562047c18b1b21)) (q (w 0x36c1d087bf021a 0x6c0478a3b01d6 0xb9c34c84168037 0xad413380451eae) (w 0x6c0738120808b 0x38940ca401b8316 0x21e40cf88b4811f 0x73c21e85350222)))) (q (q (q (w 0x3ac08e805f0052 0x20da02fc01b0316 0x4740848045055e 0x386443c409d81ce) (w 0x17c04e88b5033e 0x27e00d83670316 0x36c049cdb30125 0x22d40cf8879013e)) (q (w 0xd9c0c588d1013a 0x44204ec05f0036 0x39c06d80970126 0x3832049c05f0036) (w 0x27404981ab0346 0x1141578848812f 0x42404b8ac1011e 0x2740d58093023a))) (q (q (w 0x17c00d83670316 0x22d40738ac0808b 0x5bc0c78199011e 0x6e0c5801b008a) (w 0xd9c022c2f1004d 0x39e45ec401b8036 0xc41f3405f8ae6 0x24e241837e811f)) (q (w 0xc8a04bc2bf06b1 0x20fc018409d88ba 0x2d60c08030813f 0xc2065c2c70061) (w 0x1b0c41440d5976e 0x14e02980308213 0x1db2088c2b50951 0x26c58f41458d76))))) (q (q (q (q (w 0x53618885468297 0x148205cc0b909d9 0x5410c414f8d7a 0x566177817482a3) (w 0x1c22061c0c30061 0x12345d9415d8bca 0xc4372821710aa 0xbbc01b87e282c7)) (q (w 0xd3c419839905e2 0xe9410783a30bfa 0x2464050891282cb 0x5d610187e282db) (w 0x5de0e0879f02bd 0xcd20bfc35d0851 0xb841c6818183fa 0x2cc491418386ba))) (q (q (w 0x5920c2c2ef05e2 0xa6014818d8122 0x248a0c6c0650319 0x1c4113418f85da) (w 0x364c0f3879e832b 0x20440974199844e 0x80c4cc419f90c6 0xf0a0d3c3db0343)) (q (w 0x1c449f400f801e 0x6ae0328d848353 0x6b6451804d1125 0xb9c1a486b31761) (w 0x268c36e820505c2 0x71660d81bb9366 0x73e092805902c9 0xd0a0eac1ef0445)))) (q (q (q (w 0x1e4c6cd420785da 0x2ee09a80ba8413 0x4d603882ed094d 0x48c090806b03a5) (w 0x2d8c21980a480d7 0x17f4154822907fa 0x6c2052c47b080a 0x173479882b106a2)) (q (w 0x202c413885d0b96 0xb3a107c6e50c86 0x20c210cc2c50586 0x45e54489b3022e) (w 0x190c54489b31361 0x91415d8198845f 0x89c14e829503ee 0x6662fa82050452))) (q (q (w 0x2ad41018c8d0245 0x3cb211ac96f0bfa 0x8e655882290576 0x8f61db85f7067d) (w 0x90e07581eb05a9 0x632128ce65099d 0xc9c173418d840a 0xa7c111425d85c2)) (q (w 0x409a894a84c7 0x15747ac8234826b 0x252c03889cd11a2 0x1b8441c89b30002) (w 0x130409989710d76 0x5209ac135122e 0x29bc48b8855042e 0x25c4372809f00aa)))))))) (q (q (q (q (q (q (q (w 0x15624684c10266 0x15405e80d1093d 0x171450580a11296 0x2ad448b4055826a) (w 0x39c79582ed0406 0xbb453e811c813f 0x15445a809f093e 0x282c2f2896f00e2)) (q (w 0x1562e281350bbe 0x27e02a850912d1 0x8a42ae85df0389 0x213c1ae829d11a2) (w 0x25a410286bb05c2 0x15404f82ed122e 0x27e260813312e2 0x1640328e5302c9))) (q (q (w 0x25a436e8205013e 0x17cc114405580aa 0x1540bc409f840a 0x47612e822681cf) (w 0x88a09ac20300ba 0x1d9a0bcc2e304ae 0x1c744e789fb0482 0x71637285a1172a)) (q (w 0x1b1c30f81df0b61 0xc6430f8b7f03bf 0x7f408842358d8e 0x2972120c32f0112) (w 0x640b242578bfa 0x146c009c013002e 0x159c62b40178a52 0x19f414b865e8033)))) (q (q (q (w 0x244a12bc5fd04ae 0x6ac0e7425d8286 0x4a0d5c1cd13fe 0xcac126859d086a) (w 0x1640328164839f 0x1960f2840a80b3 0x9a126c0db0849 0xcf4032426785de)) (q (w 0x1894489406587d2 0x9fe02a895884f3 0x18204ec09d05a9 0x50c451406181a2) (w 0xa461488ab28503 0x360a14dc2cb0649 0xa943cb41a38346 0xa840c082288543))) (q (q (w 0xf3a037c2a500de 0x9fc44b4181821a 0xabe1468a2c855b 0xade48c80151131) (w 0x4a080c4950201 0x17ec05642bf8a3a 0x3b40b242c580d2 0x26941d885b081db)) (q (w 0x29240b242c7933a 0xb3e71488a28597 0xb462fe80710699 0x22aa16ec3111069) (w 0x24402c42f785da 0xbee2f982050472 0x1cea0c1c1af0305 0xec1c6829d052a))))) (q (q (q (q (w 0xbf6446818b0dbe 0xe32054c1310151 0x1abc03f41318382 0x4c2d380b880ff) (w 0x3e470b8e291ba2 0x3d5c0c440b9892a 0x4f400c801281f3 0x2b2200cc72301fe)) (q (w 0x141449140ff8396 0xbfe4898189922e 0xc064c18505129d 0x67a182ca711125) (w 0x2e20cfc38b0362 0x125451f8deb19da 0x67a05cc6df0da2 0x1fdc376861704de))) (q (q (w 0x1fd41008e5f0fde 0x1784321858513c6 0x5945f581d4833f 0x3c1c04885d707be) (w 0x1b7c2d28205124e 0x8a412a81f683ab 0x67e2a9819e83ef 0x60c14e829501f1)) (q (w 0x1d465e41838dbe 0x55464b812b0842 0x1d744d9835302a6 0x215c425846d15c6) (w 0xc6c54186e50aa6 0x1f40f3826880eb 0x7f415e873b02ca 0x1b7c52182e105ca)))) (q (q (q (w 0x103c1e9806c80fb 0x1b61048069077a 0x4a0f3c7030025 0x39a2100c4d704be) (w 0x594034822b19ce 0x87c06642098bfa 0x71c10e82090436 0x120c2fe8ddd039e)) (q (w 0x3363948143054e 0xff42de84850109 0x1a41df81ef0072 0x24cc0a540398bf6) (w 0x216391813d1026 0x16209dc13b085d 0x644010413d81ba 0x8bc41282908043))) (q (q (w 0x7a42de414b8c86 0x17ec76e41cf95be 0x48c401822083d3 0x266402c8ca707c6) (w 0x3fc04882e105ce 0x3fe36d82050f4e 0xf4c1bd86a100bd 0x266417082e714ca)) (q (w 0xa7c340405f8dbe 0x7f407c865f0c62 0xf442fe80710472 0x36402c421b8dbe) (w 0x6a202cc1250242 0x1bda10fc46f07a6 0x221a110cb0f035e 0x45c42542558306)))))) (q (q (q (q (q (w 0x1b942f085a1196a 0x52e0a58a8084d3 0xa5460c82c502ad 0x169414981db06b6) (w 0x55e36e82050bea 0x27cc4ca8371046d 0x76e2aa89a31366 0xbca0afc1af02bd)) (q (w 0xcd432b820b135a 0x2e5418c8570835f 0x1b1c3728be9030e 0x2c3c00182208417) (w 0xc7c19a40038e56 0x1fbc581422197c6 0xaac0548bb8846f 0x7041ae82e1071a))) (q (q (w 0x3b606e80ec8153 0x3dd2074c0e90245 0x492137c5570256 0x6dc51d813d827a) (w 0x73e2fd81ce836f 0x245a148c5fb0c79 0x29140b240e781ce 0x1740b2429396a2)) (q (w 0x7444c405d80d2 0xa7e235857c852b 0xaae1f9804707c9 0x15040fc828f0c0d) (w 0xd742db8b2105c2 0x260a147c6431512 0x6e448d41138226 0xc560a189148617)))) (q (q (q (w 0x173212ec25d12ad 0x25920d8c5cb0362 0xaec50b4315862a 0xaee1ae82e3071a) (w 0xa478386b317fd 0x17cc1538ab50446 0x17cc5d64029840a 0x246c48b8223840a)) (q (w 0x662928018863f 0x254a191c68b12e1 0x8d2192c6df057a 0x14b415f42358b42) (w 0x259c0a1897a857f 0xcae2a98de2864f 0x252a18ac31512b1 0x28c0b2432d84ba))) (q (q (w 0x66c48a40a386e6 0x23e04780be8667 0x3cc52f823102c9 0x972079c6d1092a) (w 0x4cc18a810d009a 0x57c02e8bcc8267 0x24ca0afc35d16a2 0x161209bcb85026e)) (q (w 0x2452118c54904b6 0xaea12dc959009e 0x246215dc2050dba 0x131c4878335838a) (w 0x5042e2801d009e 0x29c30e8cc88677 0x246c0dc8914814f 0xcf61e789148373))))) (q (q (q (q (w 0xcfe2ad8dcb070d 0xd0e177804f004d 0x1c0c02e834d1265 0x16dc36f82bd1b86) (w 0xaf402e434d8bfa 0x15d40ee85b70456 0x142c1a68893018e 0xa9c17785fd110a)) (q (w 0xd0c44b88a10306 0x60e17782ed111a 0x168403a86110599 0x190444d80cf0d02) (w 0x26cc40089fb0052 0x644425885108be 0x1b04541850b0042 0xa9c2fe889d000e))) (q (q (w 0x221c2a982ed111a 0xa541a188970306 0x8617788a1003a 0x594070820d026d) (w 0x22140368a5f0053 0xbbc45084950042 0x1e403788668043 0x2b945ac8197110a)) (q (w 0x221c2a98021060a 0x1b04176888d0306 0x1b9437a88a10bfa 0x861778343112e) (w 0x2254036821d0051 0xc6c4428311111a 0x954446402985de 0x8418d88850622)))) (q (q (q (w 0x1f2036c2ef112a 0xbf403c8df90c22 0xa4449806d0aa6 0xc6c4468885054e) (w 0x225c01083090622 0xbbc45088950686 0xbb40cd888c8043 0x8617780211146)) (q (w 0x306a014c03b0719 0x5fc44d8453051e 0xbbc44a86c104ce 0x9a2036c0210cc2) (w 0x66444c889b0432 0x290c16580690072 0xa0436f803b0a22 0x224c06380fd04ce))) (q (q (w 0x8444a86c10136 0x94201cc2ef110a 0x2e468282bf1266 0x226c1ee88a3059e) (w 0x154c24a83bd19da 0x8436f82cb00d2 0xbb4446803b1486 0x221c4428039112e)) (q (w 0x1be177889500da 0x177c22981d514c1 0x6440378893020e 0x221c01c88970aa6) (w 0xbbc44a888500da 0x83a01cc0210cc2 0x226c11a85a1058e 0x226453081990c26))))))) (q (q (q (q (q (q (w 0xa040a182910dca 0x1b4443889d0d82 0x198436f82cb00d2 0x99c01d8a430042) (w 0x662037c2ef112a 0x51203ec5f503aa 0x15c1e040b98c86 0xce407982fd1126)) (q (w 0x1c2d080b91146 0x209202bc895113a 0x18440fc8a250716 0xb142de82270516) (w 0x22642fd83bf03de 0x1f444d845300ae 0x1a403788970aa6 0xec36f8a430596))) (q (q (w 0x1b444382ed04ce 0x225401086610072 0xef40b2402185de 0x17f402e8e69186a) (w 0x11c05183448073 0x1b5456e80930a46 0x1342d283bb09b6 0x17d401084c1044a)) (q (w 0x2dc41c404785de 0x1b601881ac80af 0x1984229804714c1 0x11e1778267009e) (w 0xbbc037c0790851 0xa4c107888680fb 0x22142d884d9133a 0x1b0418d82c90632)))) (q (q (q (w 0x11c2608225113a 0x184c03e889b0b42 0x840368267009e 0x1e4437040a385de) (w 0x99c02786c10146 0x225c023802100da 0x2fec56e404785de 0x1b5404982ab080a)) (q (w 0x22642fd83bb09b6 0x13c330807d008e 0x1bd42608897044a 0x84036807904ce) (w 0x10a4067404785de 0x212a03cc2ef00f2 0x6bc37e889b05d6 0x62c44280290612))) (q (q (w 0x12340b1854b0dca 0x7444983050186 0x227400386c100f2 0xa9c2fe80470dea) (w 0xbbc010806d04ce 0x1b841118838803b 0x8400e80470d82 0x82c0af88868053)) (q (w 0x2f0c055888509f2 0x1c2a586e51506 0x1b413382a70bfa 0x26940008893052a) (w 0x1fdc41c89b31076 0x1b0400e86e11086 0xa444d8021008e 0x12440e2407985de))))) (q (q (q (q (w 0x2ac161830d1062 0x77c2a586e500f2 0x1fdc014889b0b42 0x26744d28a891366) (w 0x20ec41c8843052a 0x7400086e11126 0x1b444e80070d82 0x76010804705de)) (q (w 0x99c229815714c1 0x226a014c01d05de 0x1b84036807d00ae 0x7445080470d82) (w 0x7617780210052 0x72010c39b1235 0xbec00e4029840e 0x3a8c0c68124808f))) (q (q (w 0xbb44908057839a 0x11e014801d008e 0x11c4c082ed0041 0xbec4b74021803a) (w 0x74014802112d2 0x11e02c801c8043 0x7402b80ff0039 0x8601480210cc2)) (q (w 0xbb40108e851235 0x11d44b44021803a 0x231a010c0290042 0xa600e81ab036e) (w 0x48202bc3370039 0x246a02cc01d027a 0x15c08c82ed0356 0x7401084c100aa)))) (q (q (q (w 0x1e60e0812680ab 0x1f60a482ed06a9 0x1f2c051c29b0df9 0x269405140b79096) (w 0x28e28286c113d2 0x2e600e81c1008d 0x22aa061c3d103cd 0x248c2a68d9901d2)) (q (w 0x74092818b009a 0x3860768122818f 0x275a079c2ed1235 0x84426388ab018e) (w 0x28402b82ed0a96 0x7402c818b00e2 0x5d40fb8194818f 0x17f4007812301ba))) (q (q (w 0x5b42ae83931242 0x1c405084a10052 0x9fc0e182dd00aa 0xbb400e8057018e) (w 0xa60b38130801f 0x44063c21d01c1 0x62c10888b902ba 0x152c038807900b2)) (q (w 0x1b0400781ab04fe 0x63c007c01d00ae 0x1c406340dd809a 0x9fc2a5815d131a) (w 0x3c08980dd0356 0x15c360801d009a 0x142c1dc8074801f 0x62c467878b07ba)))))) (q (q (q (q (q (w 0x1e402c89cd1166 0xbb448a80c100e2 0x257c00e810f000e 0x1d602b800f12ba) (w 0xe5433481d91909 0x1fbc412820319ca 0x1640918b2101da 0x21dc2338643003a)) (q (w 0xccc4e681c90f16 0x178c1768915062a 0x3a402c895b1166 0x1d44b280a100e2) (w 0x15c00e800f12ba 0x16617580b6801f 0xc6c2ba4075891a 0x9e40c4807480f3))) (q (q (w 0x1b9437a86c11226 0x3cc176854b0aee 0x12c203ac00f00ae 0x3c03a827f05da) (w 0x1d6007807d003a 0x3a3c333881d0049 0xc845f483870082 0x1f643f8885d132e)) (q (w 0x32c2a580010146 0x1544a78be70602 0x1b9437a800f00ae 0x2a0c01488b0804b) (w 0x1b841a4883b134a 0x44153800f00b6 0x74360854b02ba 0x21d2014c075004a)))) (q (q (q (w 0xc1c043818b1dea 0x22c434c82650422 0x1e7c0bb873b17f6 0x178c4a682c503d2) (w 0x17f455a81fd0052 0x44153800f00e2 0x74360854b02ba 0x162014c075004a)) (q (w 0xa424680010a0a 0x9437286c10a96 0x94742827e804b 0x66a012c075003a) (w 0xc4196854b02ba 0xd9c01281490226 0x15c00786c100ea 0x884054872a804b))) (q (q (w 0x2f0c46788b30612 0x43c003817100c2 0xa8c00e827f0dea 0x22cc06880788053) (w 0x7a40fe81dd02ee 0x258c1538ab50456 0x177c2f185e512b6 0x245415180710052)) (q (w 0x252400e82ed067a 0x15c012895d001e 0x19b4233800c8053 0x190c1c6828b054a) (w 0x6d40fe8963182a 0x25745b98d5506ba 0x740a48355062a 0x1b84420882b0052))))) (q (q (q (q (w 0x9417680570d82 0x1dc4636400d801e 0xf4375804303f6 0x2dd4097838b0656) (w 0x61c19986431bea 0x20ac00688cf0f16 0x210454489b30fee 0x1b0437088391086)) (q (w 0x257c00e810f000e 0xc540a4805712ba 0xa4007802505da 0x342f2819a801b) (w 0xa40a482ed06aa 0x15c007802512ba 0x8fc2188256801b 0x120c2fe821f07fa))) (q (q (w 0x11c452400f80e2 0x7403889cd141e 0xbb40838912804b 0x1b7c080855305ee) (w 0x7403881250316 0x11e410d4029801a 0x52c06188bf007b 0x15c4528a0d1172)) (q (w 0x7403881250dbe 0xf40614041801a 0x4041a0403d8dbe 0x10e00e800d0dbe) (w 0x344c4f4848b0ec9 0x41c37085411076 0x1b0401480410086 0x48c05e81250316)))) (q (q (q (w 0xa600e800d00e2 0x3943df8a350341 0x106038812301b2 0x3e48b850f001d) (w 0xf240fc85c91b69 0xb2c5c280910692 0x1c409184c50f7e 0x8432186df0202)) (q (w 0x130400e80410052 0x118c1574043801a 0x19a451286eb0dda 0x27b430881d70492) (w 0xacc1fe843b0792 0x1c021802b005a 0x21c409180bf021e 0x24c03881250396))) (q (q (w 0x245c100841904be 0x20943fe86430dbe 0xa40108921045e 0x3400e84c10082) (w 0x289414684ae8087 0xbd44f686110492 0xb941b283fd0876 0x1ad40fe802b005a)) (q (w 0x344c5328ef30c2a 0x209402185410426 0x24c20c822f0ffa 0x248426b801710e2) (w 0x72c12f8201001e 0x1c1768923122e 0x49405f8057021e 0x4040388123098a))))))))) (q (q (q (q (q (q (q (q (w 0x10401480210dbe 0x5bc00684c1003a 0x1cc0bd8334801f 0x554490812b0252) (w 0x2a244d9822f02a6 0x212c43884190eba 0x85c0e5820110ae 0x244c45589170a22)) (q (w 0x3c37282dd05da 0x40405f810f000e 0x2f4092818b0dbe 0xa401080710246) (w 0x34260801d0082 0x1c4020802902fa 0xd92007c00d003a 0x24405d82e503fa))) (q (q (w 0xa636f82bd093a 0x72015c5f90159 0x6fa016c00d0082 0x2d8c015c02b03d2) (w 0x8f410f82a9090e 0x74c17684c70822 0x494016805702de 0x1b7c00e8071023a)) (q (w 0x10600785df001a 0xaa424380a50055 0xf45b181d30802 0x4940168057043e) (w 0x1b7c00e8071023a 0xae00785df001a 0x3e406183b7039d 0x10401581ff02d6)))) (q (q (q (w 0x15c038811d03fa 0x177c006801d0dbe 0x162c779402b801e 0x10c40b587c10cfa) (w 0x7f454f83b7006a 0x4740918a5707fa 0x80409a8093024a 0x97c2ef805700e2)) (q (w 0x842f186df003a 0xac00684c10aee 0xe0c373400f801e 0x7f4401873b05ca) (w 0x87c11c822b09d6 0x273436f82a70bfa 0xae0388123024a 0x22e4434822f046d))) (q (q (w 0xd60ec805e805b 0x305403f8a930e21 0x184427a803503fa 0x20944ab86690b06) (w 0x8bc1ee84670fde 0x41c4a7887517ca 0x36e40928553005a 0xac00889cd1b4a)) (q (w 0x4040388123098a 0x15c00680b90dbe 0x3cba016c00f003a 0x94466886b0a0e) (w 0x13140158011005a 0x36944e681231b72 0x15c36080710202 0x3405c801d0dbe))))) (q (q (q (q (w 0x8740154011801e 0x20e4117896f004b 0x1b0400880210dc2 0x3400e80570982) (w 0x3a1400e4011801e 0x460088021801e 0x7f439d829d03d1 0x1c4012811d02d6)) (q (w 0x3400e86df00ae 0x8400885df001e 0x17ec4bf8178801b 0x149c15a81ed0776) (w 0x340f9400f801a 0x341da88948023 0x1244280826e803b 0x3415c80988043))) (q (q (w 0x1864289874a804b 0x3e101800e8057 0x8411983510935 0x269401586e51892) (w 0xb0400781648043 0xfb40f68025056a 0x5448a400f801a 0x272012c00d112a)) (q (w 0x34045850b0662 0xb600682528057 0xb6a01ac00d05ad 0x34174403d801a) (w 0x10e00682d88083 0xb52023c00d065d 0x3407a4055801a 0x16600680da80af)))) (q (q (q (w 0x3aa02dc00d01c5 0x3407b405f801a 0x1ce00681e280c3 0xfaa03ac00d07d1) (w 0x341f64079801a 0x1fe00682b480fb 0xfc2043c00d0651 0x34205408b801a)) (q (w 0x26600684148127 0x105a044c00d0111 0x3420f409d801a 0x28e00684228143) (w 0x10fa052c00d0879 0x3422040a9801a 0x2de0068444815b 0x116a05cc00d088d))) (q (q (w 0x341e640bb801a 0x30e00684728183 0x2a063c00d08ed 0x34266400b801a) (w 0x34600684e08197 0xd1a06cc00d09d1 0x3429940db801a 0x386006853681bb)) (q (w 0x150a071c00d04d9 0x342a840e5801a 0x3ae006837681d3 0xd7a076c00d0849) (w 0x345cc40f3801a 0x3de006811081eb 0x41207cc00d049d 0x3400f40fd801a)))))) (q (q (q (q (q (w 0x2c600680b0803f 0x852059c00d0165 0x3401b40ff801a 0x40600681a4806f) (w 0x982062c00d0189 0x3406b4105801a 0x37e00680de81af 0x1152087c00d0741)) (q (w 0x340774111801a 0x476006829881df 0x2ba078c00d01e1 0x340f640af801a) (w 0x5600680148243 0x7aa03dc00d00f5 0x3400d4125801a 0x49e00681508037))) (q (q (w 0x792094c00d0459 0x34017412f801a 0x4c60068526805f 0x90a09ac00d093d) (w 0x341264137801a 0x1960068064827b 0xada0a5c00d0481 0x3c40b2400d801a)) (q (w 0x2a2426f8d5881e3 0x54641d883913d2 0x13fc247812b0f71 0xa22095c6eb0ab2) (w 0x3d6420e8083063a 0x26cc35f86e51e62 0x9aa0a9c6431072 0x2554449810f0bf2)))) (q (q (q (w 0x4d40988121001e 0x28c0fe817882ab 0xbc0b241578bf2 0xbe090807d0196) (w 0xbc03ec367004d 0x2d415640cb834e 0x7409a80bd021a 0x7600d81550196)) (q (w 0x22f40b0806911c9 0xbc400e40698906 0x31c06f8164803b 0x222063c13500fe) (w 0x17e4065c2a70cea 0x48400789551226 0x248a0aac01d0262 0x1fc0a5892102ae))) (q (q (w 0x55e00e81310242 0x1b7c0a480b91229 0x484007803102ae 0xb920abc155003a) (w 0x1cbc573845f050e 0x1bd4184807f0dca 0x144449085f90d8a 0x2cdc0aa81571156)) (q (w 0x52c44680c7122e 0x69c01781310dbe 0x24842fc8069003a 0x4c409086df0296) (w 0x2cdc05a4069803a 0x32c48a8917111a 0x17e4135802f018e 0x4d405e81310242))))) (q (q (q (q (w 0x5040348155003a 0x32c25840b5803a 0x4c4090800f0bf2 0x7605a8069003a) (w 0x2d400e810d12c5 0x28a00ec15500d2 0x17ec1354069814a 0x4c40908045005e)) (q (w 0x1b7c052402f86ce 0x248c2088bc6816b 0x244c45580b50146 0x1b7c0d3814b018e) (w 0x4c41848011001e 0x2d6017801d0cc2 0x48400780b906a9 0x2ba063c0b5005e))) (q (q (w 0x3c489808903fa 0x2f0a057c02f0262 0x257448a82a30bca 0x19c18989688197) (w 0x4c418480110196 0xbc00e8135017a 0x3c05a80c70292 0x6042584011815e)) (q (w 0x2d4017800f0022 0x174114400f815e 0x30bc1ed810e8023 0x3c03885fd0246) (w 0x3ac0608164803b 0x40c022402f80f2 0x255400e804480bb 0x49401a401d80ba)))) (q (q (q (w 0x17603c8061006b 0x1740b2805b01d9 0x28c01740af834e 0x3d5c17081fd0406) (w 0x14205ac07f00ca 0x1fc057401d803a 0x2454057c6df00f2 0x2b200ec01d1226)) (q (w 0x2f9406d886d06d6 0x69c23a810f129e 0x1fc33082e703f2 0x114007894d0dbe) (w 0x7600e80af1226 0x74063c0511229 0x16402f8164803b 0x17e0d380710246))) (q (q (w 0x154181812f0489 0x4dc0b280590186 0x30e02f804480b3 0xb940b2803d1ead) (w 0x69c36f807f0152 0x38404c8164807b 0x2a602f888c8133 0x37e463d827701e5)) (q (w 0x64c2a98d2d1c42 0x26446382ff1246 0x245c2508147007a 0x81417140cb834e) (w 0x30f40838349098e 0x38600786bf00fe 0x1ffc041830f02a1 0x1b8469989231076))))))) (q (q (q (q (q (q (w 0x246c263824700ca 0xb940fc82051eae 0x154c2a288c701f2 0x2cdc455850701c2) (w 0x243c48b80a90196 0x7435f80c31232 0x7600786df00fe 0x19404c8f571485)) (q (w 0x7600e80c68133 0x152054c60d0215 0x52c01740c3824a 0x31e03f86df034e) (w 0x30a065c0151126 0x72030c16500c2 0x1944a940c3818e 0x255c070c07f0dbe))) (q (q (w 0x592061c01d0186 0x69c0978125064a 0x4e46e3803681db 0x25340d380ed0056) (w 0x444466402b801e 0x32c06180c70056 0x3ac030402b803a 0xac063894a80c3)) (q (w 0x33c0b8402b803a 0xb8c05c82050162 0x44401d80ed110e 0x54003807f0dbe) (w 0x198408e40c3801e 0x69c076803700aa 0x32d446e40cb8a2a 0x26943fb813911a6)))) (q (q (q (w 0x3ae007883b1086 0x198407580ff0dc1 0x12840658095006e 0x25600780c30d7e) (w 0x252061c0df01e1 0x74015811101c2 0xdc2f3856c812b 0x1544b880c3116a)) (q (w 0x69c0a580ed0172 0x259c496896b0dbe 0xac35f801d012a 0x1dc01b402b801e) (w 0x3c4af895b1252 0x13ec14187ba80ef 0x20423084651072 0x1684321819f0dc2))) (q (q (w 0x25740b58963119e 0x80c69280a916e6 0x183403280610f3e 0x22cc0ce807712ca) (w 0x1af44af8929020a 0x1fc1b3802512b6 0xc0754081801e 0xdc45986610782)) (q (w 0x256c0a482a300ee 0xd9c01280811292 0x3c015801d12b2 0x233c58188768007) (w 0x258c30680990542 0x1de032879f0152 0x25c51b8c5d10ed 0x7c07d85070f16))))) (q (q (q (q (w 0x210c3fb80771166 0x1e7c05489630782 0x183405b80650182 0x2044a4800300ea) (w 0x944ad895900fe 0x7400a83670056 0xf5c0b24003801e 0x6a404580e90066)) (q (w 0x4a00ec2d11e12 0x78431140138836 0xeac07a8f131992 0x205c01f83c907ee) (w 0x1dfc22f87630ed6 0x16142fe80710f76 0x1fdc11881a31d4e 0x210c4ce89a31512))) (q (q (w 0x9c42d0883b1072 0x23c018854b0bc6 0x47c35e801b01a6 0x130402680d105be) (w 0x3794089401f801e 0x1b40fa807f003e 0x2c401880070982 0x34405a806a803f)) (q (w 0x7e00f8002804b 0xa5c015c5fd1bd9 0x1fc05d803383fa 0x1ecc14f8580807f) (w 0x1fdc0558f1d03e2 0x180c32689a5029e 0x51441d88430696 0x178c2d086e117a6)))) (q (q (q (w 0x1ae35d86e50a96 0x253203bc36d0001 0x6c03b8899007e 0x1c0358979116e) (w 0x1b9435d854b04ea 0x4f40b2406b801e 0x1de03d86dd04e6 0x206007807912e6)) (q (w 0x1fc10280a11b25 0x1dc4c0408b9172 0x1e4077808b007e 0x1aec2a582750dea) (w 0x1fbc06a403f8dca 0x25cc4a681bb0036 0x247a03bc00f0a96 0x152c1808c7b06d2))) (q (q (w 0x6c6f286bb0dea 0x226a01fc03f00fe 0xfe035803f00de 0x13042f1812904f1) (w 0x246a035c00f1232 0x223403f806b1bca 0x7e001801f007e 0xfe260804d0309)) (q (w 0xc00f80310aca 0x27414b878880d7 0x22ac32080570176 0x178c0ac81450bfa) (w 0x246403f86f50a96 0x1be0078079123a 0x2ec04e82971411 0x1fbc5a088ab00ae)))))) (q (q (q (q (q (w 0x1bc48d831f0be6 0x1bd4001854b00f2 0x98a037c00f00fe 0x8146c98f57025e) (w 0x14c2ef84c7118e 0x2484037891304f2 0x7c260807f05e2 0x1ac37a872f0006)) (q (w 0x134058401f801e 0x1ae026892280a7 0x1be260804d0165 0x9200fc037003d) (w 0xc03680b101de 0x3c0e8897a804b 0x23e0dd81128117 0x96001803f0049))) (q (q (w 0x20e4260815d011d 0x9401fc9470782 0xc2a584c10116 0x572012c00f003e) (w 0x152c44c80810d76 0x8ec4384081801e 0x42445584c3111a 0x2ac51683a902b6)) (q (w 0x180c655827b1632 0x26944d987f704ee 0x210c7828bd3028a 0xf042f3883b1072) (w 0x1b0c00386e50a96 0x7c00180810c26 0xbc448c4081804a 0x4540a7408f801e)))) (q (q (q (w 0x2c640558a2d02b6 0x9dc3018cab04f6 0x26944d189b30fee 0x210c7828bd3028a) (w 0xf042f3883b1072 0x1b9437a854b17e6 0x25600786130d86 0x7c0018081011e)) (q (w 0x19c03b4081804a 0x19e0078919129a 0x40a281bb17c9 0x152c1e085e71072) (w 0x9404080670cc2 0xa012c01f0006 0x2212033c02500de 0x22742f380c5020a))) (q (q (w 0x541b38007001a 0x31445b406f801e 0x24c44ba80ff020a 0x1bc04a800f06ce) (w 0x9400f86610006 0x152c01f406780ce 0xc0078031129a 0x36201fc067003e)) (q (w 0x224c1828313017a 0x1bd400a8367001a 0x3fc000406f801e 0x198404a800f129a) (w 0x94033803f00de 0xa00fc003003e 0x39a012c01f0646 0xdc01fc003003e))))) (q (q (q (q (w 0x15c06e803e80cf 0x179c37083a9116a 0x1b0c03c896b125a 0x7c4b3802500ce) (w 0x179c0004025801e 0x259c012894b00ce 0x60078003003e 0x120c2fe813b1bed)) (q (w 0xe00780190e46 0x3cb42b3801701c5 0x5a001c0850006 0x36c07280fd027e) (w 0x43918075014a 0x11448c40178dbe 0x5c0008577064e 0x3c4bc897b12b6))) (q (q (w 0x5c260808a802f 0x256c02f8898802f 0x246200cc2f1001e 0x400c801f809e) (w 0x302c4694019801e 0x28ec18b802589ea 0x3bc02588b7024e 0x5c35d800d1132)) (q (w 0x64000810d129a 0x109c05d4017801e 0xbc400f401980fe 0x5e0078001002e) (w 0x7e2f186bd014d 0x2444fc83c91e21 0x69c104849d170a 0x342201fc5fd010a)))) (q (q (q (w 0x12740488049040a 0x69c03280c102ca 0x3c03a807f0dbe 0xe39180028093) (w 0x3cb4092808700a9 0xa4061820902ca 0x2bc48940298186 0xc153892280cf)) (q (w 0xa2001c5fd007e 0xe2014c001034e 0x28201fc079073a 0x334000405b80b6) (w 0x40b4802880df 0x29460480588053 0x540d386df0082 0xa9c0a5838e80b3))) (q (q (w 0x164004803b0e52 0x201dc0010dbe 0x1b8441c8a890006 0x6e2001c0170d7a) (w 0x24dc659831d038a 0x26cc00185110106 0x20e44d2812b1512 0x19c48786e11076)) (q (w 0x1af400088c71156 0x13c05f82f1002e 0x1a4024404f8002 0xa4027803a8093) (w 0x27a449b84388053 0x246c41d8151089a 0xd2400186e117a6 0x22ac06481f9040a)))))))) (q (q (q (q (q (q (w 0xf403382e70082 0x2474487807f0dbe 0x15dc35e8045004e 0xa1473b816f002e) (w 0x96a001c0290002 0x15dc001802780a2 0xf6408d40038002 0x26c2418729054e)) (q (w 0x3c2ef8009019e 0x6e2014c00100be 0x178c01482f100de 0xe0018001002e) (w 0x9a014ce7700b1 0xe00085770006 0x9e001805f12c5 0x9c45082f10281))) (q (q (w 0x290c08740038006 0x1940518f570086 0x109c03f8149015a 0x4cc059806a804f) (w 0x434260857704ba 0x180c73a88d68077 0x3a40ba8010807b 0xbd46598f2d09ea)) (q (w 0x462fe807f00ba 0x400881db0675 0x2a2400180170d7a 0x37da008c91d1366) (w 0x1a1c0b9863f0f1a 0x3c00084830bfa 0x10402380608083 0x41428729043a)))) (q (q (q (w 0x544554041854e 0x5448e4047910a 0x4c0d44015913a 0x11406b81010027) (w 0x3c2fe848306ce 0x1c42c8801c809f 0x2400ec48301de 0xd9c02986f5009e)) (q (w 0x13e000800305e2 0x39405182d30085 0xc405680b10e46 0x1ef44a74031801e) (w 0x2034015809f03f2 0x311c615885f0516 0xc00b810d119a 0x120c0d483c90036))) (q (q (w 0xc5c00080711396 0x96473480330062 0x13042fe81c300e2 0x13c03f80010006) (w 0x2617883670012 0x35c080801d0025 0x223400785fd0906 0x1bd426080010082)) (q (w 0x400180090076 0x76c00f8b948027 0xd444ce89a5029e 0x5145e9883b1072) (w 0x1b942d085e30dc2 0x247448780170d86 0x364a00dc0030aba 0x81401c803f00b6))))) (q (q (q (q (w 0x22aa00ec07900fe 0x53c00c801f0022 0x20e4463899d134a 0x1b842d0801b1076) (w 0x10400e84c71236 0x1bd400480010982 0xc00b86c30dca 0xc01d8013001e)) (q (w 0x12c2008c0090002 0xc2608011006e 0x236a004c0090002 0x39dc093814d011a) (w 0x5c35e81b300fe 0x4086895500f2 0xd9c02280090006 0x1f2001c0090282))) (q (q (w 0x2602880010052 0xc54c83750721 0x4e36f80488023 0xc008836f0e01) (w 0x22008c01106d2 0xc9c48c400985e2 0x1ca00bc00f0aee 0x21b200cc7370ec2)) (q (w 0x6200dc0030c86 0x4c49140198046 0x6c4c140138012 0x2a2407c81f9040a) (w 0x4c0a186e11072 0x5c00185e70d7a 0x712009c0010012 0x45c655839f05f2)))) (q (q (q (w 0x26940a78a891366 0x1b8441d8839083a 0x1aec37286430b42 0x19842f8891d121e) (w 0x4c00189190c26 0x3c00480670dbe 0x5e00080090616 0x22dc4b981530dc1)) (q (w 0x24c400688d3129a 0x3600786bb0006 0x377c15880630031 0x267441288610796) (w 0x202c544880f0496 0x190c508801b173e 0xc30986bb0dca 0x24d42b688b88033))) (q (q (w 0x7e4102800d0032 0x2fc02a80c301f2 0x69c076814b01fe 0x5c36f8111018e) (w 0x4c00486610d76 0x3cc2006c00f0006 0x257c00c81f91846 0xc544ad80030bce)) (q (w 0x40048577001a 0xc240164013801e 0x26946ef8cab03ba 0x1b0c009885d133a) (w 0xc54001895b0c26 0x419e80790aee 0x3c006800900fe 0x3dc09780928027)))))) (q (q (w 0xbcc10286dd0112 0x1e403f801312ba 0x3448a8001067a 0x15740ae40098012) (w 0x1b4026802709fa 0x1af4000810d0162 0x24260808b0006 0x24000803b05e2)) (q (w 0x2401d8000801b 0x43c01a81648027 0xd9c022807b027a 0x44c03f86dd0026) (w 0x43426080ad001a 0x6c0090002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,224),(1,112),(2,869298092913451057),(3,548888),(4,86),(5,117109935079577),(6,124),(7,229),(8,68726389776449),(10,7181172760),(16,4650225346121769727879198207410413930451034141),(18,4624936606887127078010296690286652),(22,134153036513444),(23,117110606282886),(30,14094852790255258099737),(33,134153036513428),(34,12886147137),(35,85766202163224),(37,123709353599129),(43,14295474325),(48,14295728262),(49,210014103380027),(60,2007253),(63,179),(68,12953559214),(73,16376103076),(80,76171329511625752029921428),(119,14295441557),(127,131956697735273),(130,14295769245),(134,15100207189),(140,1035951623716372582),(147,14765695129),(150,37783101282029215551029279),(151,1417381),(166,73751042726502088359551037),(216,7261375016956312401913240065785900),(219,123709353615513),(221,227064654053463),(292,13578406981846893895725),(300,1013427578130890780),(318,1040437628741451942),(344,115465993126336620609208367),(349,1040437629412442271),(368,1556646),(415,14094852772113718894671),(468,113945870693662265891635229),(531,1433759),(600,1013427578131185728),(650,12953559197),(694,309520072839555492371090653213),(1045,3481969),(1230,3416421),(1233,3383639),(1234,3416445),(1241,3383679),(1313,1556615),(1348,3383655),(1527,15503704242),(1529,138553766846531),(1537,954849988797194324),(1574,1080989269122424916),(1593,1657386792460812336),(1621,1711436585461653564),(1743,91820295135380),(1775,107598678099293235598630948),(1778,1892530)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2691014 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x31cc38e81bd0009 0x4301891d007a 0x2400686e50006 0x1842138088800b) (w 0x84469835d1486 0x20e44d189b3067e 0x9f445c40139076 0x80c09780571156)) (q (w 0x1e4017802d0086 0xaec601401780fe 0x9409340198376 0x253403c81b7029a) (w 0x3435d8009021a 0x1fc1b380450002 0x2fbc46a401b801e 0x12c0a680a1025a))) (q (q (w 0xc03c80ef036e 0x437a8009021a 0x4403f8367008a 0x46200ec00d0036) (w 0x6c008801d1bca 0x3400484c100fe 0x4c37040118002 0x246407f8105116e)) (q (w 0x19842bb893112ea 0x1aec004810d0006 0x3c0008011001a 0x2846cf82e08027) (w 0x2234077804b0016 0x11a005c07f00f2 0x5400581050ada 0x3435d86f5000e)))) (q (q (q (w 0x4c2f380110002 0x377c00b40078006 0x24c00281dd0752 0x26cc4158cab0612) (w 0x21044ce89a51346 0x2fcc370883b1072 0x4c30985e7000e 0x1aec37a800300f2)) (q (w 0x160078011001a 0x168412480630361 0x2a244ce89510c86 0xac441d89a51956) (w 0x184c37288411056 0x1b8441c89b3129a 0x14626800d0d76 0x408680030cc2))) (q (q (w 0x462003c00f0012 0x14540e380070032 0x1b841d4883904b2 0x25446268925129a) (w 0x1aec00880050962 0x1984000810d001a 0x3c00484c10006 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h60 h63 h64 h75 h81 h84 h91 h100 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2691014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3778,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z969 84),(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z294 u69 69),Z3914,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1167 85),Z2053,Z2908⟩,⟨⟨Z510,Z4041,Z510,Z510⟩,(R u85 Z1481 85),Z2339,Z3183⟩,⟨⟨(R Z772 u75 75),Z4150,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1641,(R (R Z2458 u44 44) u64 64),Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1036 84) u92 92),(R u37 Z1909 37),Z2776⟩,⟨⟨Z399,Z3936,Z399,Z399⟩,Z1222,Z2117,(R u121 Z2934 121)⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z4075,(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,Z1524,Z2365,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z792,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3862,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1068 85),(R u37 Z1960 37),Z2806⟩,⟨⟨Z466,Z3959,Z466,Z466⟩,Z1288,Z2170,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R Z665 u69 69),Z4095,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,Z2382,Z3328⟩,⟨Z815,Z1755,Z2592,Z3670⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3884,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u85 Z1109 85),Z2019,Z2859⟩,⟨⟨Z492,Z3987,Z492,Z492⟩,(R (R u91 (R Z1388 u75 75) 91) u92 92),Z2299,(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z710,Z4128,Z710,Z710⟩,(R u91 Z1591 91),Z2404,Z3488⟩,⟨Z902,Z1810,Z2648,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z979 91),(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z305,Z3920,Z305,Z305⟩,Z1180,Z2061,(R u57 Z2915 57)⟩,⟨⟨Z521,Z4045,Z521,Z521⟩,Z1500,Z2343,Z3204⟩,⟨⟨(R Z776 u75 75),Z4158,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1648,Z2465,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1040 84) u92 92),(R u101 Z1932 101),Z2791⟩,⟨⟨Z404,Z3944,Z404,Z404⟩,(R u84 Z1227 84),(R Z2140 u44 44),(R u121 Z2938 121)⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,Z1532,Z2369,Z3310⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),Z2541,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R u63 Z2814 63)⟩,⟨⟨Z472,Z3967,Z472,Z472⟩,(R u28 Z1299 28),(R (R Z2194 u44 44) u59 59),(R u57 Z2954 57)⟩,⟨⟨Z674,Z4114,Z674,Z674⟩,Z1553,Z2387,Z3339⟩,⟨Z820,Z1765,Z2606,Z3696⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3896,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1128,(R Z2033 u36 36),(R Z2880 u64 64)⟩,⟨⟨Z498,Z3997,Z498,Z498⟩,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨⟨Z720,Z4134,Z720,Z720⟩,(R u28 Z1607 28),Z2415,Z3496⟩,⟨(R u84 Z922 84),(R u100 Z1848 100),(R (R Z2670 u20 20) u36 36),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1016 84),(R u101 Z1896 101),Z2753⟩,⟨⟨Z336,Z3927,Z336,Z336⟩,Z1202,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z566,Z4066,Z566,Z566⟩,Z1513,Z2348,Z3208⟩,⟨Z781,(R Z1655 u92 92),Z2477,Z3587⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1052 21),(R u101 Z1937 101),Z2795⟩,⟨⟨(R u1 Z414 1),Z3950,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1254 57),Z2161,(R u121 Z2942 121)⟩,⟨⟨Z647,Z4087,Z647,Z647⟩,Z1538,Z2374,(R (R Z3315 u124 124) u127 127)⟩,⟨Z807,(R Z1734 u36 36),Z2563,Z3644⟩⟩,⟨⟨⟨Z146,Z3876,Z146,Z146⟩,(R u21 Z1083 21),(R u101 Z1986 101),(R u63 Z2826 63)⟩,⟨⟨Z478,Z3972,Z478,Z478⟩,Z1331,(R (R Z2218 u75 75) u108 108),(R u121 Z2978 121)⟩,⟨⟨Z687,Z4118,Z687,Z687⟩,(R u63 Z1569 63),Z2391,Z3418⟩,⟨Z825,(R Z1788 u36 36),(R Z2619 u59 59),Z3712⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3903,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u21 Z1133 21),(R u100 Z2044 100),Z2896⟩,⟨⟨Z502,Z4006,Z502,Z502⟩,(R u60 (R u28 Z1413 28) 60),(R u101 Z2320 101),(R u121 Z3138 121)⟩,⟨⟨Z727,Z4139,Z727,Z727⟩,(R u28 Z1612 28),(R Z2429 u127 127),Z3506⟩,⟨Z926,(R u100 Z1857 100),(R u100 Z2679 100),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1022 84),Z1905,Z2767⟩,⟨⟨(R Z350 u69 69),Z3932,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1216,(R u121 Z2100 121),(R u121 Z2930 121)⟩,⟨⟨(R Z587 u44 44),Z4071,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1518,Z2356,(R u63 Z3231 63)⟩,⟨Z787,Z1659,Z2485,Z3608⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z2799⟩,⟨⟨(R u65 Z441 65),Z3954,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),(R Z2166 u108 108),Z2946⟩,⟨⟨Z654,Z4091,Z654,Z654⟩,Z1542,Z2378,Z3321⟩,⟨Z811,(R u100 Z1751 100),Z2588,Z3663⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3880,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u85 Z1105 85),(R u101 Z1996 101),Z2842⟩,⟨⟨Z486,Z3976,Z486,Z486⟩,(R Z1337 u92 92),(R Z2222 u75 75),(R u121 Z2982 121)⟩,⟨⟨Z700,Z4124,Z700,Z700⟩,Z1582,(R u63 Z2398 63),Z3439⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1799 100),Z2644,Z3718⟩⟩,⟨⟨⟨Z287,Z3909,Z287,Z287⟩,(R u85 Z1156 85),(R u100 Z2049 100),Z2903⟩,⟨⟨Z506,Z4036,Z506,Z506⟩,(R u21 Z1452 21),Z2332,(R Z3179 u64 64)⟩,⟨⟨Z748,Z4144,Z748,Z748⟩,Z1634,Z2437,Z3524⟩,⟨Z936,(R (R u100 Z1868 100) u108 108),(R u84 Z2686 84),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 (R u84 Z970 84) 91),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3916,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R u100 Z2054 100),Z2909⟩,⟨⟨Z511,Z4042,Z511,Z511⟩,(R u85 Z1487 85),Z2340,(R Z3184 u64 64)⟩,⟨⟨(R Z773 u75 75),Z4152,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1642,(R Z2459 u64 64),Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1037 84) u92 92),(R u37 Z1910 37),Z2777⟩,⟨⟨Z401,Z3938,Z401,Z401⟩,Z1223,Z2135,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z4077,(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,Z1527,Z2366,Z3304⟩,⟨Z793,(R u101 (R u65 Z1692 65) 101),Z2511,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u63 Z2811 63)⟩,⟨⟨Z469,Z3961,Z469,Z469⟩,(R u28 Z1289 28),Z2188,(R u57 Z2951 57)⟩,⟨⟨(R Z668 u69 69),Z4096,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1547,Z2383,Z3331⟩,⟨Z816,Z1756,Z2593,Z3689⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3885,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1110 85),Z2021,Z2860⟩,⟨⟨Z495,Z3989,Z495,Z495⟩,(R (R u91 Z1389 91) u92 92),(R u101 Z2304 101),Z3105⟩,⟨⟨Z715,Z4129,Z715,Z715⟩,(R u91 Z1596 91),Z2409,Z3491⟩,⟨(R Z904 u20 20),Z1811,(R u60 Z2649 60),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z980 91),(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z331,Z3923,Z331,Z331⟩,Z1182,Z2064,(R u57 Z2917 57)⟩,⟨⟨Z525,Z4046,Z525,Z525⟩,Z1504,Z2345,Z3205⟩,⟨⟨Z777,Z4159,Z777,Z777⟩,Z1652,Z2471,Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1041 84) u92 92),(R u101 Z1933 101),Z2792⟩,⟨⟨Z405,Z3946,Z405,Z405⟩,Z1228,(R Z2141 u44 44),(R u121 Z2939 121)⟩,⟨⟨Z622,Z4084,Z622,Z622⟩,Z1533,Z2371,(R (R Z3311 u124 124) u127 127)⟩,⟨Z797,Z1712,Z2547,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u37 Z1971 37),(R u63 Z2815 63)⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,(R u28 Z1300 28),(R (R Z2195 u44 44) u59 59),(R u57 Z2955 57)⟩,⟨⟨Z678,Z4115,Z678,Z678⟩,(R u63 Z1557 63),(R u63 Z2388 63),Z3341⟩,⟨Z821,Z1782,(R Z2615 u59 59),Z3707⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3897,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1129,(R Z2034 u36 36),(R Z2881 u64 64)⟩,⟨⟨Z499,Z3999,Z499,Z499⟩,(R u91 (R Z1393 u75 75) 91),(R u101 Z2313 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z722,Z4135,Z722,Z722⟩,Z1608,Z2417,Z3501⟩,⟨(R u84 Z923 84),(R u100 Z1850 100),Z2674,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1018 84),(R u101 Z1898 101),Z2764⟩,⟨⟨Z343,Z3929,Z343,Z343⟩,(R Z1203 u20 20),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨(R u28 Z568 28),Z4068,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1514,Z2349,Z3209⟩,⟨Z784,Z1656,(R Z2482 u108 108),Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1053 21),(R u101 Z1938 101),Z2796⟩,⟨⟨(R u1 Z420 1),Z3951,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1256 u27 27),Z2162,(R u121 Z2943 121)⟩,⟨⟨Z648,Z4088,Z648,Z648⟩,Z1539,Z2375,Z3317⟩,⟨Z808,(R Z1735 u36 36),Z2565,Z3645⟩⟩,⟨⟨⟨Z152,Z3877,Z152,Z152⟩,(R u21 Z1085 21),(R u101 Z1987 101),Z2829⟩,⟨⟨Z479,Z3973,Z479,Z479⟩,Z1334,(R (R Z2219 u75 75) u108 108),(R u121 Z2979 121)⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,(R u63 Z1573 63),(R u63 Z2392 63),Z3424⟩,⟨Z827,(R u100 Z1796 100),(R Z2620 u59 59),Z3713⟩⟩,⟨⟨⟨Z261,Z3905,Z261,Z261⟩,(R u21 Z1140 21),Z2045,Z2899⟩,⟨⟨Z503,Z4009,Z503,Z503⟩,(R u28 (R (R Z1415 u20 20) u27 27) 28),Z2325,(R Z3155 u127 127)⟩,⟨⟨Z730,Z4141,Z730,Z730⟩,Z1614,(R Z2432 u127 127),Z3517⟩,⟨Z927,(R (R u100 Z1865 100) u108 108),(R u84 Z2680 84),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3820,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u84 Z1027 84),(R u37 Z1906 37),Z2768⟩,⟨⟨(R Z352 u69 69),Z3933,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1217,(R u121 Z2102 121),(R u121 Z2931 121)⟩,⟨⟨Z602,Z4072,Z602,Z602⟩,Z1519,Z2358,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z788,(R u37 (R u1 Z1666 1) 37),(R Z2486 u108 108),Z3609⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,(R u85 Z1062 85),Z1957,Z2802⟩,⟨⟨(R Z455 u75 75),Z3955,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2167 u108 108),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z656,Z4092,Z656,Z656⟩,Z1543,Z2379,Z3322⟩,⟨Z812,(R u100 Z1752 100),Z2589,Z3665⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3881,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1106 85),(R u101 Z1998 101),Z2851⟩,⟨⟨Z488,Z3977,Z488,Z488⟩,(R Z1338 u92 92),Z2276,(R u121 Z3039 121)⟩,⟨⟨Z701,Z4125,Z701,Z701⟩,(R u91 Z1584 91),(R u63 Z2399 63),Z3446⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1800 100),Z2645,Z3719⟩⟩,⟨⟨⟨Z288,Z3910,Z288,Z288⟩,(R u85 Z1157 85),(R u100 Z2050 100),Z2905⟩,⟨⟨Z507,Z4037,Z507,Z507⟩,(R u21 Z1458 21),Z2333,(R Z3180 u64 64)⟩,⟨⟨Z749,Z4146,Z749,Z749⟩,Z1635,Z2444,Z3525⟩,⟨(R (R Z957 u20 20) u27 27),(R (R u100 Z1869 100) u108 108),(R u100 (R u84 Z2689 84) 100),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 (R u84 Z971 84) 91),(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z297 u69 69),Z3918,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1169 85),(R u100 Z2055 100),Z2910⟩,⟨⟨Z516,Z4043,Z516,Z516⟩,(R u85 Z1488 85),Z2341,Z3199⟩,⟨⟨Z774,Z4154,Z774,Z774⟩,Z1646,(R (R Z2460 u44 44) u64 64),Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1038 84),(R u37 Z1911 37),Z2778⟩,⟨⟨Z402,Z3940,Z402,Z402⟩,(R u84 Z1225 84),(R Z2138 u44 44),(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z4081,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,Z1529,Z2367,Z3305⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1962 37),Z2812⟩,⟨⟨Z470,Z3964,Z470,Z470⟩,(R u28 Z1290 28),(R (R Z2191 u44 44) u59 59),(R u57 Z2952 57)⟩,⟨⟨(R Z669 u69 69),Z4099,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1550,(R u63 Z2385 63),Z3333⟩,⟨Z817,Z1758,Z2594,Z3690⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3886,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u85 Z1111 85),Z2025,Z2862⟩,⟨⟨Z496,Z3990,Z496,Z496⟩,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R u101 Z2307 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z718,Z4131,Z718,Z718⟩,(R Z1603 u127 127),Z2412,Z3493⟩,⟨(R u84 Z920 84),Z1817,(R u60 Z2652 60),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z334,Z3925,Z334,Z334⟩,Z1192,(R u57 Z2067 57),(R u57 Z2923 57)⟩,⟨⟨(R Z533 u27 27),Z4048,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1507,Z2346,Z3206⟩,⟨⟨Z779,Z4163,Z779,Z779⟩,(R Z1653 u92 92),Z2475,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1045 21),(R u101 Z1934 101),Z2793⟩,⟨⟨Z406,Z3947,Z406,Z406⟩,Z1232,Z2142,(R u121 Z2940 121)⟩,⟨⟨(R Z643 u5 5),Z4085,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1536,Z2372,(R (R Z3312 u124 124) u127 127)⟩,⟨Z804,Z1729,Z2553,Z3641⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3874,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R u63 Z2823 63)⟩,⟨⟨Z475,Z3970,Z475,Z475⟩,(R u28 Z1302 28),Z2213,(R u57 Z2956 57)⟩,⟨⟨Z681,Z4116,Z681,Z681⟩,(R u63 Z1562 63),Z2389,Z3412⟩,⟨Z822,Z1785,(R Z2616 u59 59),Z3708⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3898,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1130 21),(R u100 Z2042 100),(R Z2884 u64 64)⟩,⟨⟨Z500,Z4001,Z500,Z500⟩,(R u60 (R u28 Z1407 28) 60),(R u101 Z2316 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z723,Z4136,Z723,Z723⟩,Z1609,Z2421,Z3503⟩,⟨(R u84 Z924 84),(R u100 Z1851 100),(R u100 Z2676 100),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1019 84),(R u101 Z1901 101),Z2765⟩,⟨⟨(R Z348 u69 69),Z3930,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u84 Z1213 84),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R u28 Z571 28),Z4069,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1515,Z2351,Z3210⟩,⟨Z785,(R Z1657 u92 92),(R Z2483 u108 108),Z3602⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1057 21),(R u101 Z1939 101),Z2797⟩,⟨⟨(R u65 Z437 65),Z3952,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2164 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z650,Z4089,Z650,Z650⟩,Z1540,Z2376,Z3318⟩,⟨Z809,(R u100 Z1749 100),Z2567,Z3651⟩⟩,⟨⟨⟨Z172,Z3878,Z172,Z172⟩,(R u85 Z1103 85),(R u101 Z1988 101),Z2838⟩,⟨⟨Z480,Z3974,Z480,Z480⟩,(R Z1335 u92 92),(R (R Z2220 u75 75) u108 108),(R u121 Z2980 121)⟩,⟨⟨Z697,Z4120,Z697,Z697⟩,(R Z1574 u27 27),(R u63 Z2394 63),Z3425⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),Z2641,Z3715⟩⟩,⟨⟨⟨Z262,Z3907,Z262,Z262⟩,(R u21 Z1142 21),Z2046,Z2900⟩,⟨⟨Z504,Z4013,Z504,Z504⟩,Z1447,Z2329,Z3158⟩,⟨⟨Z746,Z4142,Z746,Z746⟩,(R u28 Z1617 28),(R Z2434 u127 127),Z3519⟩,⟨Z929,(R (R u100 Z1866 100) u108 108),(R u100 (R u84 Z2683 84) 100),Z3761⟩⟩⟩,⟨⟨⟨⟨Z35,Z3821,Z35,Z35⟩,(R u84 Z1028 84),(R u37 Z1907 37),Z2770⟩,⟨⟨Z353,Z3934,Z353,Z353⟩,(R u84 Z1219 84),(R u121 Z2106 121),(R u121 Z2932 121)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4073,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,Z1520,Z2361,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),(R Z2487 u108 108),Z3611⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1064 85),Z1958,Z2803⟩,⟨⟨Z459,Z3956,Z459,Z459⟩,(R u121 (R u91 Z1277 91) 121),Z2168,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z657,Z4093,Z657,Z657⟩,Z1544,Z2380,Z3325⟩,⟨Z813,(R u100 Z1753 100),Z2590,Z3666⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3882,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R Z2856 u127 127)⟩,⟨⟨Z489,Z3979,Z489,Z489⟩,Z1339,(R u37 Z2278 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z706,Z4126,Z706,Z706⟩,(R u91 Z1585 91),(R u63 Z2401 63),Z3458⟩,⟨Z883,(R u100 Z1801 100),Z2646,Z3721⟩⟩,⟨⟨⟨Z290,Z3911,Z290,Z290⟩,(R u85 Z1159 85),Z2051,Z2906⟩,⟨⟨Z508,Z4039,Z508,Z508⟩,(R u85 Z1475 85),Z2335,(R Z3181 u64 64)⟩,⟨⟨Z760,Z4148,Z760,Z760⟩,Z1636,(R (R Z2456 u44 44) u64 64),Z3545⟩,⟨(R u91 (R u84 Z967 84) 91),(R (R u100 Z1870 100) u108 108),(R u100 (R u84 Z2692 84) 100),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z972 84),(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3919,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),(R u100 Z2056 100),Z2911⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,Z1496,Z2342,Z3203⟩,⟨⟨(R Z775 u75 75),Z4155,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1647,(R (R Z2461 u44 44) u64 64),Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u84 Z1039 84) u92 92),(R u37 Z1913 37),Z2790⟩,⟨⟨Z403,Z3941,Z403,Z403⟩,(R u84 Z1226 84),(R Z2139 u44 44),(R u121 Z2937 121)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4082,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1530,Z2368,Z3306⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),(R Z2537 u81 81),Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u37 Z1969 37),Z2813⟩,⟨⟨Z471,Z3966,Z471,Z471⟩,Z1294,(R (R Z2193 u44 44) u59 59),(R u57 Z2953 57)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,Z1551,Z2386,Z3337⟩,⟨Z819,Z1763,Z2600,Z3694⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3895,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1112 85),Z2031,Z2865⟩,⟨⟨Z497,Z3995,Z497,Z497⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u101 Z2310 101),(R u57 Z3111 57)⟩,⟨⟨Z719,Z4133,Z719,Z719⟩,Z1606,Z2413,Z3495⟩,⟨(R u84 Z921 84),(R u100 Z1845 100),(R u60 Z2658 60),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z982 91),(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z335,Z3926,Z335,Z335⟩,Z1196,(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨Z565,Z4065,Z565,Z565⟩,Z1510,Z2347,Z3207⟩,⟨Z780,(R Z1654 u92 92),Z2476,Z3582⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1048 21),(R u101 Z1936 101),Z2794⟩,⟨⟨(R u1 Z408 1),Z3948,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R Z2143 u44 44),(R u121 Z2941 121)⟩,⟨⟨Z645,Z4086,Z645,Z645⟩,Z1537,Z2373,(R (R Z3313 u124 124) u127 127)⟩,⟨Z806,Z1732,Z2562,Z3642⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u63 Z2824 63)⟩,⟨⟨Z477,Z3971,Z477,Z477⟩,Z1313,(R Z2217 u108 108),(R u121 Z2977 121)⟩,⟨⟨Z684,Z4117,Z684,Z684⟩,(R u63 Z1563 63),(R u63 Z2390 63),Z3415⟩,⟨Z824,(R Z1787 u36 36),(R Z2618 u59 59),Z3710⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3901,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u21 Z1131 21),(R u100 Z2043 100),(R Z2885 u64 64)⟩,⟨⟨Z501,Z4003,Z501,Z501⟩,(R u60 (R u28 Z1410 28) 60),(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨⟨Z724,Z4137,Z724,Z724⟩,(R u28 Z1611 28),Z2426,Z3505⟩,⟨(R u84 Z925 84),(R u100 Z1854 100),(R u84 Z2677 84),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z1021 84),(R u101 (R Z1904 u69 69) 101),Z2766⟩,⟨⟨(R Z349 u69 69),Z3931,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u84 Z1215 84),(R u121 Z2096 121),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u28 Z577 28),Z4070,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1516,Z2353,(R u63 Z3226 63)⟩,⟨Z786,(R Z1658 u92 92),(R Z2484 u108 108),Z3603⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),Z2798⟩,⟨⟨(R u65 Z440 65),Z3953,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1268 121),(R Z2165 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z651,Z4090,Z651,Z651⟩,Z1541,Z2377,Z3319⟩,⟨Z810,(R u100 Z1750 100),Z2574,Z3661⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3879,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1104 85),(R u101 Z1995 101),Z2839⟩,⟨⟨Z484,Z3975,Z484,Z484⟩,(R Z1336 u92 92),(R (R Z2221 u75 75) u108 108),(R u121 Z2981 121)⟩,⟨⟨Z698,Z4122,Z698,Z698⟩,(R u91 Z1580 91),Z2395,Z3430⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1798 100),Z2642,Z3716⟩⟩,⟨⟨⟨Z284,Z3908,Z284,Z284⟩,(R u21 Z1144 21),(R u100 Z2048 100),Z2901⟩,⟨⟨Z505,Z4035,Z505,Z505⟩,(R u21 Z1449 21),Z2330,Z3166⟩,⟨⟨Z747,Z4143,Z747,Z747⟩,(R Z1630 u64 64),Z2435,Z3521⟩,⟨(R Z934 u81 81),(R u100 Z1867 100),(R u100 Z2685 100),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1031 84),(R u37 Z1908 37),Z2771⟩,⟨⟨Z387,Z3935,Z387,Z387⟩,(R u84 Z1221 84),(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z4074,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,Z1521,Z2362,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),Z2488,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R u37 Z1959 37),Z2804⟩,⟨⟨Z463,Z3957,Z463,Z463⟩,(R u121 Z1280 121),(R Z2169 u108 108),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z660,Z4094,Z660,Z660⟩,Z1545,Z2381,Z3327⟩,⟨Z814,(R u100 Z1754 100),Z2591,Z3668⟩⟩,⟨⟨⟨Z178,Z3883,Z178,Z178⟩,(R u85 Z1108 85),Z2011,(R Z2858 u127 127)⟩,⟨⟨Z491,Z3983,Z491,Z491⟩,(R Z1340 u92 92),(R u37 Z2287 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z709,Z4127,Z709,Z709⟩,Z1587,(R u63 Z2402 63),Z3467⟩,⟨Z901,Z1808,Z2647,Z3722⟩⟩,⟨⟨⟨Z291,Z3913,Z291,Z291⟩,(R u85 Z1166 85),Z2052,Z2907⟩,⟨⟨Z509,Z4040,Z509,Z509⟩,(R u85 Z1478 85),Z2336,(R Z3182 u64 64)⟩,⟨⟨(R Z771 u75 75),Z4149,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1640,(R Z2457 u44 44),Z3555⟩,⟨(R u84 Z968 84),(R u37 Z1875 37),Z2700,Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
