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
private def s2691013 : Store4 := (node (node (node (node (node (lf 1106053) (lf 4228341791) (lf 68726792429613) (lf 125358687682646)) (node (lf 7822122132367603810436) (lf 127557309087880) (lf 2023655) (lf 7822122132367603810436)) (node (lf 99517413499013) (lf 1098999269653364884) (lf 3408231) (lf 99517413499013)) (node (lf 12953460881) (lf 122610245099679) (lf 116558836432926) (lf 12953460881))) (node (node (lf 4765048839) (lf 141300197744801) (lf 62129856897103) (lf 131956831289446)) (node (lf 120409073901723) (lf 14027432133) (lf 9445872513900345131196) (lf 120409073901723)) (node (lf 11208532105) (lf 794711) (lf 3416479) (lf 11208532105)) (node (lf 103915996881045) (lf 1153045214430625952) (lf 16107044899) (lf 103915996881045))) (node (node (lf 24740957921293) (lf 13758931077) (lf 8892402629997261095088) (lf 24740957921293)) (node (lf 35736342732817) (lf 16040845519) (lf 3416479) (lf 35736342732817)) (node (lf 128655344124076) (lf 53332555767837) (lf 116557896908816) (lf 128655344124076)) (node (lf 1531963) (lf 1612349146651181126) (lf 116561118134336) (lf 1531963))) (node (node (lf 99516071190675) (lf 14430036103) (lf 2023635) (lf 99516071190675)) (node (lf 7084274890716363292816) (lf 16174948497) (lf 3227975) (lf 7084274890716363292816)) (node (lf 3154436111) (lf 139103053652125) (lf 15771828248) (lf 3154436111)) (node (lf 106115557138605) (lf 16175145189) (lf 15436636262) (lf 106115557138605)))) (node (node (node (lf 1597575) (lf 12953575583) (lf 139104396091597) (lf 131955757547606)) (node (lf 1253401) (lf 1679555) (lf 1007707) (lf 1253401)) (node (lf 1368103) (lf 1761367) (lf 3408241) (lf 1368103)) (node (lf 1482931) (lf 1843297) (lf 126454441230366) (lf 1482931))) (node (node (lf 891803995215036551) (lf 1153027620231151776) (lf 132507192058031) (lf 891803995215036551)) (node (lf 85837127663781805736230924) (lf 15906480325) (lf 9445872510601273245884) (lf 85837127663781805736230924)) (node (lf 15637717129) (lf 696345) (lf 3359103) (lf 15637717129)) (node (lf 1098981675319574676) (lf 1053968771944571074) (lf 13087703092) (lf 1098981675319574676))) (node (node (lf 114910844690577) (lf 125908377247941) (lf 1007715) (lf 114910844690577)) (node (lf 123705863954589) (lf 62128917192781) (lf 3522847) (lf 123705863954589)) (node (lf 11879686309) (lf 123709890978005) (lf 86871619387416) (lf 11879686309)) (node (lf 12819325083) (lf 128108608413863) (lf 126456722931776) (lf 12819325083))) (node (node (lf 117110136283283) (lf 127008023044231) (lf 2056371) (lf 117110136283283)) (node (lf 319523) (lf 14698586323) (lf 3293515) (lf 319523)) (node (lf 16040468655) (lf 6510338139) (lf 98966515908636) (lf 16040468655)) (node (lf 139101174472877) (lf 893035) (lf 16107724912) (lf 139101174472877)))) (node (node (node (lf 10000343173) (lf 1581121) (lf 139104127590573) (lf 15033262176)) (node (lf 10268868744) (lf 1794255) (lf 1135045110511911098) (lf 10268868744)) (node (lf 1368199) (lf 135804653068487) (lf 3359091) (lf 1368199)) (node (lf 1466515) (lf 123710025212065) (lf 12885426211) (lf 1466515))) (node (node (lf 1122439) (lf 581699) (lf 1974385) (lf 1122439)) (node (lf 86441664369572614550765582) (lf 8707854109071898083468) (lf 210014103650366) (lf 86441664369572614550765582)) (node (lf 127555161342088) (lf 16846135515) (lf 3473791) (lf 127555161342088)) (node (lf 12752142502) (lf 1603340847750348836) (lf 125356405981236) (lf 12752142502))) (node (node (lf 14161191059) (lf 1630279) (lf 1666398938913718322) (lf 14161191059)) (node (lf 123708011454623) (lf 15101206735) (lf 3244331) (lf 123708011454623)) (node (lf 15906218149) (lf 123709890928845) (lf 10201096216) (lf 15906218149)) (node (lf 68723839311901) (lf 9076870068535266164902) (lf 138551351017536) (lf 68723839311901))) (node (node (lf 99516071190661) (lf 13356277897) (lf 9224480056518695862450) (lf 99516071190661)) (node (lf 55528894341157) (lf 14698569875) (lf 3375457) (lf 55528894341157)) (node (lf 62125695688721) (lf 6376087583) (lf 117658213859356) (lf 62125695688721)) (node (lf 139100905971869) (lf 1941739) (lf 123159530176596) (lf 139100905971869)))) (node (node (node (lf 11074183301) (lf 4362575921) (lf 9298240007368015970476) (lf 15301697636)) (node (lf 50029859676187) (lf 1053962173398220994) (lf 1711436586065559612) (lf 50029859676187)) (node (lf 15503581351) (lf 135254360342726) (lf 3187075) (lf 15503581351)) (node (lf 33538661834773) (lf 1153045214564942032) (lf 15033172003) (lf 33538661834773))) (node (node (lf 1122437) (lf 1859779) (lf 1657386792527724592) (lf 1122437)) (node (lf 53328528793629) (lf 16040730831) (lf 141303419248833) (lf 53328528793629)) (node (lf 1532077) (lf 14698569883) (lf 86871082516496) (lf 1532077)) (node (lf 16510337190) (lf 8707908163813707907236) (lf 131953475846196) (lf 16510337190))) (node (node (lf 46731190542357) (lf 14430101703) (lf 2007251) (lf 46731190542357)) (node (lf 123708011454621) (lf 16174948557) (lf 3408193) (lf 123708011454621)) (node (lf 1433647) (lf 139103322218653) (lf 123155503644696) (lf 1433647)) (node (lf 106115557187741) (lf 15638257893) (lf 14362894422) (lf 106115557187741))) (node (node (lf 117108525670533) (lf 127557309087940) (lf 16443547861) (lf 117108525670533)) (node (lf 15369347237) (lf 134705007206549) (lf 3424613) (lf 15369347237)) (node (lf 132504104607919) (lf 123710025195679) (lf 98966650126366) (lf 132504104607919)) (node (lf 1564735) (lf 1941613) (lf 15772319828) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 4228243487) (lf 139104396091621) (lf 126458199326806)) (node (lf 7822230220957885309074) (lf 127557309071496) (lf 2023639) (lf 7822230220957885309074)) (node (lf 125906229502117) (lf 1098995421161226388) (lf 3424615) (lf 125906229502117)) (node (lf 16174817457) (lf 122609976598687) (lf 117658348077086) (lf 16174817457))) (node (node (lf 11208302727) (lf 106115557105825) (lf 7584210991) (lf 138553901154406)) (node (lf 837756402579759250) (lf 14832771277) (lf 9445872513900345000124) (lf 837756402579759250)) (node (lf 15637733541) (lf 712729) (lf 3441021) (lf 15637733541)) (node (lf 134702322458773) (lf 1859683) (lf 16912449571) (lf 134702322458773))) (node (node (lf 42333143965709) (lf 15369674949) (lf 9445818464107209818288) (lf 42333143965709)) (node (lf 53328528777233) (lf 1712209) (lf 3547567) (lf 53328528777233)) (node (lf 1417261) (lf 68725987057741) (lf 117657408552976) (lf 1417261)) (node (lf 4228358203) (lf 1612349146651181094) (lf 117660629778496) (lf 4228358203))) (node (node (lf 117108257235091) (lf 15503777927) (lf 2023603) (lf 117108257235091)) (node (lf 8264866511433774596240) (lf 8855446076609906966672) (lf 3162443) (lf 8264866511433774596240)) (node (lf 7449600047) (lf 8265136760400524181660) (lf 131951596797976) (lf 7449600047)) (node (lf 106115557138589) (lf 16175145189) (lf 1925187) (lf 106115557138589)))) (node (node (node (lf 1597587) (lf 12819325087) (lf 139104396091565) (lf 138552827412566)) (node (lf 87971199090824) (lf 1794253) (lf 1007675) (lf 87971199090824)) (node (lf 1324083581831888902) (lf 5839151175) (lf 3441009) (lf 1324083581831888902)) (node (lf 12550840499) (lf 53332690051153) (lf 131951999451166) (lf 12550840499))) (node (node (lf 84122371432583) (lf 1153027620231053472) (lf 131407143362735) (lf 84122371432583)) (node (lf 88521223397525) (lf 13758931085) (lf 210014909087838) (lf 88521223397525)) (node (lf 96768164659336) (lf 794649) (lf 3383707) (lf 96768164659336)) (node (lf 1098977826827436180) (lf 1603340847750594628) (lf 116560312827956) (lf 1098977826827436180))) (node (node (lf 7674638247921714299016) (lf 117111747289221) (lf 1007699) (lf 7674638247921714299016)) (node (lf 88521357598865) (lf 62127843418129) (lf 3178789) (lf 88521357598865)) (node (lf 12685025453) (lf 139103322218715) (lf 10200834072) (lf 12685025453)) (node (lf 16845889723) (lf 9076870068535266394310) (lf 12885778496) (lf 16845889723))) (node (node (lf 86321931657349) (lf 8486466157489704943750) (lf 1859795) (lf 86321931657349)) (node (lf 417827) (lf 14295916691) (lf 3342667) (lf 417827)) (node (lf 12819226791) (lf 6510338135) (lf 105563585773596) (lf 12819226791)) (node (lf 139101174472861) (lf 909419) (lf 16912449603) (lf 139101174472861)))) (node (node (node (lf 11074084997) (lf 4362592317) (lf 130307497500845) (lf 15772418144)) (node (lf 10738671752) (lf 1925327) (lf 2072701) (lf 10738671752)) (node (lf 1892519) (lf 1108007568553951430) (lf 3391859) (lf 1892519)) (node (lf 1482805) (lf 141302345490593) (lf 1597475) (lf 1482805))) (node (node (lf 84122371432581) (lf 1614019) (lf 1657386792662171728) (lf 84122371432581)) (node (lf 1318945) (lf 6375989319) (lf 141304224686305) (lf 1318945)) (node (lf 127555161325704) (lf 14967070931) (lf 3539327) (lf 127555161325704)) (node (lf 135252682358950) (lf 130307497681061) (lf 126455917625396) (lf 135252682358950))) (node (node (lf 945853788618653843) (lf 56630687948871) (lf 2023669) (lf 945853788618653843)) (node (lf 106113677893785) (lf 16174948559) (lf 3309867) (lf 106113677893785)) (node (lf 15906349229) (lf 139103322218709) (lf 13087473688) (lf 15906349229)) (node (lf 68723570810925) (lf 9076870067985174806694) (lf 14227767363) (lf 68723570810925))) (node (node (lf 117108257235077) (lf 15638077639) (lf 16980549861) (lf 117108257235077)) (node (lf 10773132750418740527108) (lf 1744981) (lf 3408225) (lf 10773132750418740527108)) (node (lf 62126769446929) (lf 6376054815) (lf 123155772080156) (lf 62126769446929)) (node (lf 7084401006900703232156) (lf 1958123) (lf 125358553464916) (lf 7084401006900703232156)))) (node (node (node (lf 13221666949) (lf 11806208975238779502624) (lf 9298226494919463764140) (lf 131956697071716)) (node (lf 87421711769747) (lf 1679437) (lf 14020088513050138345532) (lf 87421711769747)) (node (lf 127005338427527) (lf 135254830145734) (lf 3219847) (lf 127005338427527)) (node (lf 4094074917) (lf 1013431976714698912) (lf 15301640227) (lf 4094074917))) (node (node (lf 10268844169) (lf 1613893) (lf 141303419314353) (lf 10268844169)) (node (lf 35736342749201) (lf 14027448463) (lf 141304157569248) (lf 35736342749201)) (node (lf 1532079) (lf 9224371956933029675162) (lf 98965710602256) (lf 1532079)) (node (lf 532533) (lf 9003056068993060733092) (lf 138550545711156) (lf 532533))) (node (node (lf 46732801155093) (lf 15503843527) (lf 2007219) (lf 46732801155093)) (node (lf 106113677861009) (lf 132506252353741) (lf 3522881) (lf 106113677861009)) (node (lf 4228259887) (lf 139103053717709) (lf 125354526933016) (lf 4228259887)) (node (lf 139101174472891) (lf 16175145191) (lf 15033172035) (lf 139101174472891))) (node (node (lf 117110136348821) (lf 114362498449544) (lf 16443547829) (lf 117110136348821)) (node (lf 12148056197) (lf 134704470204565) (lf 3457381) (lf 12148056197)) (node (lf 12953460909) (lf 123710025162959) (lf 105563719991326) (lf 12953460909)) (node (lf 4362592315) (lf 68727060930661) (lf 131955623329876) (lf 4362592315))))) (node (node (node (node (lf 1597573) (lf 12953575611) (lf 132507057823949) (lf 14362173526)) (node (lf 7822230220957683957892) (lf 12175328519692063703106) (lf 2056315) (lf 7822230220957683957892)) (node (lf 125906229436549) (lf 9003002017000365523092) (lf 3457383) (lf 125906229436549)) (node (lf 16174686353) (lf 1008928926708908190) (lf 123155906297886) (lf 16174686353))) (node (node (lf 13355786375) (lf 869299194305052832) (lf 7449927759) (lf 16912449643)) (node (lf 981886983952629915) (lf 15906513101) (lf 9445872513899808129212) (lf 981886983952629915)) (node (lf 11879620745) (lf 794709) (lf 3473789) (lf 11879620745)) (node (lf 846776247694688404) (lf 6913040483) (lf 105565196386356) (lf 846776247694688404))) (node (node (lf 918828892453732493) (lf 14295801989) (lf 9445818464106941382832) (lf 918828892453732493)) (node (lf 53330676293661) (lf 62128917192783) (lf 3383707) (lf 53330676293661)) (node (lf 3288703013) (lf 68725987057693) (lf 123154966773776) (lf 3288703013)) (node (lf 12819341499) (lf 1612345298024710182) (lf 123158187999296) (lf 12819341499))) (node (node (lf 99516339626131) (lf 127008023109831) (lf 2056419) (lf 99516339626131)) (node (lf 8265006124671624773776) (lf 1728595) (lf 3195211) (lf 8265006124671624773776)) (node (lf 11879702695) (lf 9298167940976811278492) (lf 138548666662936) (lf 11879702695)) (node (lf 139101174472885) (lf 1908965) (lf 1597547) (lf 139101174472885)))) (node (node (node (lf 106662426886276) (lf 12819226783) (lf 132507057627309) (lf 125359358771296)) (node (lf 87971199090824) (lf 1925325) (lf 16980599003) (lf 87971199090824)) (node (lf 1433767) (lf 6376054855) (lf 3457393) (lf 1433767)) (node (lf 12148170899) (lf 6510321745) (lf 138549069316126) (lf 12148170899))) (node (node (lf 10268778631) (lf 1153027620096835744) (lf 1080995317913600174) (lf 10268778631)) (node (lf 1302559) (lf 15906611405) (lf 210014909087806) (lf 1302559)) (node (lf 127555161342116) (lf 1794139) (lf 3408255) (lf 127555161342116)) (node (lf 9002857884217955877012) (lf 1603340847750594596) (lf 117659824472116) (lf 9002857884217955877012))) (node (node (lf 10403094675) (lf 125908377182341) (lf 1007667) (lf 10403094675)) (node (lf 106113677910169) (lf 62128917192721) (lf 3227943) (lf 106113677910169)) (node (lf 15906250925) (lf 139103053766869) (lf 98966247473176) (lf 15906250925)) (node (lf 1548349) (lf 9076870068535266394278) (lf 15772155968) (lf 1548349))) (node (node (lf 99516339658901) (lf 14027382981) (lf 1859763) (lf 99516339658901)) (node (lf 811043) (lf 14698602707) (lf 3178833) (lf 811043)) (node (lf 16040583343) (lf 6510338127) (lf 13087506460) (lf 16040583343)) (node (lf 103915996946589) (lf 876643) (lf 16913031292) (lf 103915996946589)))) (node (node (node (lf 13221568645) (lf 35738356260913) (lf 139104127393965) (lf 131956428636256)) (node (lf 87971199090824) (lf 1794243) (lf 1711436586065690716) (lf 87971199090824)) (node (lf 15503515783) (lf 122060220809414) (lf 3252619) (lf 15503515783)) (node (lf 4094074931) (lf 123709890896033) (lf 14227767331) (lf 4094074931))) (node (node (lf 10268778629) (lf 1630403) (lf 1657386792662171696) (lf 10268778629)) (node (lf 18144022470673) (lf 14027448519) (lf 141304224686273) (lf 18144022470673)) (node (lf 10994736881380318609442) (lf 16846151899) (lf 83572547584016) (lf 10994736881380318609442)) (node (lf 16510337202) (lf 9003074085041039229124) (lf 12080472116) (lf 16510337202))) (node (node (lf 1220629) (lf 56630687883271) (lf 2056437) (lf 1220629)) (node (lf 123705863938201) (lf 132506252353743) (lf 3326251) (lf 123705863938201)) (node (lf 15906218125) (lf 123709890928797) (lf 116558433779736) (lf 15906218125)) (node (lf 68723570810909) (lf 132506789404901) (lf 14228676692) (lf 68723570810909))) (node (node (lf 117110136316053) (lf 14027382921) (lf 16980549845) (lf 117110136316053)) (node (lf 12148121765) (lf 6241820741) (lf 3375461) (lf 12148121765)) (node (lf 12953460911) (lf 6375989279) (lf 125354795368476) (lf 12953460911)) (node (lf 9298023808194401632412) (lf 1925347) (lf 126458065109076) (lf 9298023808194401632412)))) (node (node (node (lf 13221798021) (lf 106115691421857) (lf 1957999) (lf 138553766936676)) (node (lf 120407060603027) (lf 5436448781) (lf 1711436585126035516) (lf 120407060603027)) (node (lf 15503515783) (lf 6510272597) (lf 3375485) (lf 15503515783)) (node (lf 3557072917) (lf 1153045214564941984) (lf 15435874339) (lf 3557072917))) (node (node (lf 1187977) (lf 14295867589) (lf 9445818464107210014928) (lf 1187977)) (node (lf 53328528793617) (lf 14966972615) (lf 141304157569216) (lf 53328528793617)) (node (lf 1925295) (lf 1810525) (lf 105562780467216) (lf 1925295)) (node (lf 434201) (lf 9003074085041038983332) (lf 12885450816) (lf 434201))) (node (node (lf 46732801187861) (lf 13893165191) (lf 2056439) (lf 46732801187861)) (node (lf 123705863905425) (lf 16175079633) (lf 3547567) (lf 123705863905425)) (node (lf 7449485359) (lf 121510330736797) (lf 126454038577176) (lf 7449485359)) (node (lf 103916399665309) (lf 16175145191) (lf 15033983072) (lf 103916399665309))) (node (node (lf 117110136283269) (lf 1044949476048404616) (lf 16443416757) (lf 117110136283269)) (node (lf 15369412773) (lf 1098999269653364932) (lf 3539301) (lf 15369412773)) (node (lf 16174686381) (lf 123710025162911) (lf 10603749406) (lf 16174686381)) (node (lf 4362592303) (lf 62129722662989) (lf 138552693194836) (lf 4362592303))))) (node (node (node (node (lf 1204359) (lf 12953575599) (lf 132507057823917) (lf 15772336214)) (node (lf 7822230220957885309060) (lf 1695949) (lf 1024123) (lf 7822230220957885309060)) (node (lf 1026919682631049348) (lf 1098999269653250196) (lf 3375473) (lf 1026919682631049348)) (node (lf 8855301943827497320592) (lf 1004422578034032798) (lf 125354929586206) (lf 8855301943827497320592))) (node (node (lf 13356032135) (lf 1153027620231151792) (lf 7449927727) (lf 138554572243056)) (node (lf 85837127663781805736280084) (lf 14832738501) (lf 9335178535360133824700) (lf 85837127663781805736280084)) (node (lf 15637815461) (lf 6510256153) (lf 3539325) (lf 15637815461)) (node (lf 1098981675319574692) (lf 15504023779) (lf 12080144436) (lf 1098981675319574692))) (node (node (lf 927837191354310790) (lf 15369543813) (lf 9445818463007429755056) (lf 927837191354310790)) (node (lf 53330676293649) (lf 62127843434513) (lf 3522845) (lf 53330676293649)) (node (lf 4094042157) (lf 68725718556701) (lf 85772107743256) (lf 4094042157)) (node (lf 12685107355) (lf 1612349146650951718) (lf 125357211287616) (lf 12685107355))) (node (node (lf 117108525670547) (lf 127007486173319) (lf 2056403) (lf 117108525670547)) (node (lf 303139) (lf 14430150867) (lf 3244363) (lf 303139)) (node (lf 12819243183) (lf 1826911) (lf 86871887822876) (lf 12819243183)) (node (lf 106115557073053) (lf 1974505) (lf 1925315) (lf 106115557073053)))) (node (node (node (lf 4630814725) (lf 864796144299262110) (lf 139104127590605) (lf 126458870415456)) (node (lf 10738671764) (lf 1695939) (lf 16980598971) (lf 10738671764)) (node (lf 11745419399) (lf 5839052823) (lf 3482023) (lf 11745419399)) (node (lf 1532083) (lf 12986944728738600452128) (lf 12080021539) (lf 1532083))) (node (node (lf 10268778631) (lf 1597507) (lf 1076488969238724782) (lf 10268778631)) (node (lf 86441664369572614550798358) (lf 15906480269) (lf 210014908956734) (lf 86441664369572614550798358)) (node (lf 127554490237064) (lf 14967087323) (lf 3441023) (lf 127554490237064)) (node (lf 1098981675319459988) (lf 1603336999258325028) (lf 123157382692916) (lf 1098981675319459988))) (node (node (lf 12013707411) (lf 8412670172895966150788) (lf 811091) (lf 12013707411)) (node (lf 123705863954585) (lf 12396716465226540220432) (lf 3162411) (lf 123705863954585)) (node (lf 12684992677) (lf 121510733455517) (lf 105563317338136) (lf 12684992677)) (node (lf 68723839311925) (lf 9076843046387410583718) (lf 131954281152576) (lf 68723839311925))) (node (node (lf 117108525703317) (lf 15637995717) (lf 1728691) (lf 117108525703317)) (node (lf 1351717) (lf 14430134419) (lf 3318163) (lf 1351717)) (node (lf 1450033) (lf 6510338079) (lf 116558702215196) (lf 1450033)) (node (lf 139100905971885) (lf 1007723) (lf 117661971955796) (lf 139100905971885)))) (node (node (node (lf 10000375941) (lf 4362592305) (lf 8855504637150434525356) (lf 138553498501216)) (node (lf 32437673631771) (lf 1925339) (lf 1711436586065690684) (lf 32437673631771)) (node (lf 11745419399) (lf 135254830145746) (lf 3449251) (lf 11745419399)) (node (lf 3557187621) (lf 141302345474209) (lf 14362001443) (lf 3557187621))) (node (node (lf 10268778629) (lf 1728707) (lf 1657386792661942320) (lf 10268778629)) (node (lf 35736342749213) (lf 14966989007) (lf 141304224555201) (lf 35736342749213)) (node (lf 1433773) (lf 14967070875) (lf 85771570872336) (lf 1433773)) (node (lf 16510238886) (lf 9003074085041039229092) (lf 15772057652) (lf 16510238886))) (node (node (lf 29139004497941) (lf 12027664488512300269574) (lf 2007267) (lf 29139004497941)) (node (lf 106113677893777) (lf 15101206733) (lf 3522869) (lf 106113677893777)) (node (lf 8707709976289488437388) (lf 139103322218701) (lf 117657945423896) (lf 8707709976289488437388)) (node (lf 106115557187765) (lf 15638257893) (lf 14362001475) (lf 106115557187765))) (node (node (lf 99516339626117) (lf 15637995657) (lf 16980549813) (lf 99516339626117)) (node (lf 11611185285) (lf 121510330671253) (lf 3391845) (lf 11611185285)) (node (lf 16174686383) (lf 123710025195735) (lf 138548935098396) (lf 16174686383)) (node (lf 9298010295745849426076) (lf 2056427) (lf 14227955796) (lf 9298010295745849426076)))) (node (node (node (lf 7231862348606289805445) (lf 106115691323553) (lf 7584211047) (lf 15435915366)) (node (lf 120407194820755) (lf 7315497029) (lf 9445872513900345131228) (lf 120407194820755)) (node (lf 11879637157) (lf 712789) (lf 3391869) (lf 11879637157)) (node (lf 11363464594523139899412) (lf 1153045214564843680) (lf 1925155) (lf 11363464594523139899412))) (node (node (lf 1253513) (lf 15369609413) (lf 9445818464107210014896) (lf 1253513)) (node (lf 53330676293663) (lf 16040714439) (lf 3350935) (lf 53330676293663)) (node (lf 1925307) (lf 68725987057749) (lf 13087408144) (lf 1925307)) (node (lf 532505) (lf 1892455) (lf 13087801408) (lf 532505))) (node (node (lf 86321931657363) (lf 15503909063) (lf 2023651) (lf 86321931657363)) (node (lf 123708011454617) (lf 15101206673) (lf 3211591) (lf 123708011454617)) (node (lf 4228243495) (lf 139103053717661) (lf 10201423896) (lf 4228243495)) (node (lf 139100906021045) (lf 1908967) (lf 15302418532) (lf 139100906021045))) (node (node (lf 6641530511650192507012) (lf 127556637982856) (lf 16577781975) (lf 6641530511650192507012)) (node (lf 15369281669) (lf 990909030104334484) (lf 3359079) (lf 15369281669)) (node (lf 132504104607917) (lf 123710025097375) (lf 13087522846) (lf 132504104607917)) (node (lf 4362592287) (lf 62129722662957) (lf 123159664394326) (lf 4362592287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18a62f783210be1 0x18a4192831f0bfd 0x6c423181b88c53 0x69422d81ae8363) (w 0x6be0c481b4834b 0x13da0dcc487095d 0x18ae28484f78a42 0x129625484550949)) (q (w 0x13cc254c5210a3d 0xee422b83bc89e7 0xef620f84ac8773 0x136055804d0145) (w 0x2ae183845905fd 0x11d424f84670601 0xc1e295852885ff 0x1264257862d8a3a))) (q (q (w 0x18c624383730c5f 0xc5618a84610635 0x6a218dc37b04b2 0x914181463388a6) (w 0x142231bc07d0c6b 0x10cc24a86398952 0x18f606780928c77 0xf0231fc0cd0125)) (q (w 0x1d41804641874a 0x136629084d88c87 0x191606f80cd0b09 0x144422846478126) (w 0x191c2e244c5898a 0x37c067857a8a23 0x171a288c0930a22 0xf941da464787ca)))) (q (q (q (w 0x11fc08983ce8c93 0x15742ab864b84be 0x193e24181b48c9b 0x19362ae83df0c99) (w 0x12aa328c25f0631 0xdf418b4653890e 0x195e11e82fc8cab 0xc52321c47d0c85)) (q (w 0x14ac28e465984c2 0x15a403a856e8cb7 0x197e0bd81408cbb 0x8b2330c23d0155) (w 0xb741d046638306 0x199e29585068ccb 0x1d4048466989fe 0x11dc23a85aa8cd7))) (q (q (w 0x10e631584388cdb 0x19be2dc80750bf5 0xa1426984ef09d1 0x4440db44d3826a) (w 0x1a40c681a889d3 0x19c6130800c89df 0x128a339c1f90369 0x19de23b867583ca)) (q (w 0x12fe09a84bf09a9 0x4ba26ac2e70601 0x4440d84679804e 0x6d233ec2090cf7) (w 0x11dc251467f8322 0x123c0a0468183e2 0x1b403785aa8d07 0x11d4180465d8cba))))) (q (q (q (q (w 0x6240d4468586be 0x9fc15082808d0f 0x1a2e0a481408d13 0xe12346c2610631) (w 0x644006468f866e 0x1a4e24083d08d23 0x6c234ac1f10351 0x37c2d24697821a)) (q (w 0x8d433846998b5e 0x17c406f85c08ce3 0x17fc06f85c28d37 0x35406985c48d3b) (w 0x1a861c984a28d3f 0x1962351c3f90949 0x14ac27f46a586ee 0x118423781b68a57))) (q (q (w 0x1aa6246833a8d4f 0x14a2355c2210369 0x199e25685298cce 0x1ab61ef81150261) (w 0x10f2357c2bf085d 0x1a440db46b18552 0x1a46089848104c6 0xaf419782a70531)) (q (w 0x127a359c39f0742 0x3d409946b588b6 0x60c11546b782f6 0x102c0be84468d73) (w 0x34c03680948d77 0x15fe2bf800c8d7b 0x1a5235fc483036d 0x4c234ac18908ee)))) (q (q (q (w 0x1b0e1f386c18306 0x1262362c5170a45 0xd7433046c7868a 0x23601d808c8d93) (w 0xe3a365c4870931 0xec04946cd8186 0x1b3e24384968077 0xeea26cc4d90a3d)) (q (w 0x54420c46d18486 0x4ca369c3b50776 0x106620c814d02a2 0x1b560ef81ef0281) (w 0x1b5e260851f0931 0xed236cc4490759 0x63402946db881e 0x82c0a781408dbb))) (q (q (w 0x6240d781ab0352 0x1b8624384948dbf 0x106c222814d0879 0x1642b446e3887a) (w 0xdac1b7858280b3 0x1b960c481a686d7 0x1b92261c4c309ad 0x134409a41038206)) (q (w 0x135e10481ae89a3 0x502273c4e70509 0x7740a046e783ae 0x136424e41dd83da) (w 0x1276287850c83db 0x6a226cc0190351 0x16c02c450d829e 0x1ba620883b680b3)))))) (q (q (q (q (q (w 0x1306260851f0d95 0x2aa28fc24d0775 0x26c02946eb849a 0x126a376c0670137) (w 0xfec24a449b890e 0x1bc617383168ddf 0x15aa379c03f0129 0x78437346f583aa)) (q (w 0x53e0a781f48dcf 0x12ba37bc2ef08e1 0x10d237cc37303fe 0x6431946678cce) (w 0x1bee22981890dca 0x134a37ec41f0955 0x14ba37fc0970132 0x4e410747018a2e))) (q (q (w 0x1b1427c4139826e 0x1b92381c4970d8b 0xddc18944d989b2 0xbbc18c470585da) (w 0x79c0a047078906 0x196c27f41d983b2 0xfec1e1849703cf 0x9c0db44ff874a)) (q (w 0x1c2615f842c8cb7 0x109e212842709a5 0x140c21a85170a15 0x1c2e1fd850b8786) (w 0x13fa386c0230125 0x1c2a387c487083e 0x10d2385c3a5083e 0x107c1e0462b8c56)))) (q (q (q (w 0x8b410381d88e23 0x107c21a47138456 0x1c5e22483c08e2b 0x1c661ab82d70741) (w 0x140a27cc51709f1 0x143c28247018e02 0x1c6e1fd84968a0b 0xf2618c83c9036d)) (q (w 0x23a27dc50f09f5 0x53a287c0930022 0x53e0d581a9038a 0x6ca38ec1650455) (w 0x9441e241198232 0x8140a0471f874a 0x1c8e11d827a8e43 0x692392c23b075d))) (q (q (w 0x6ba393c0110026 0x37c04747298902 0x17ec20f85f48e57 0x1a2e0b3868a8e5b) (w 0x69a397c0750605 0x6aa398c45708da 0x1bfa399c45708da 0x2d405380a90082)) (q (w 0x1cd61bb83148dff 0x6da39bc023036d 0x7141074739823a 0x1cf60ff86308e77) (w 0x6aa24cc3470931 0x6da39fc47b020a 0x1d060c481af02d6 0x1d0e22e848f0282))))) (q (q (q (q (w 0x4623a2c3a50785 0x1d0439d41198902 0x11840294747835e 0x143628681aa8e93) (w 0x4243a5c1f90361 0x1d3e1cb80948e9b 0x86c26dc4dd09b5 0xe941e247518a66)) (q (w 0x1d0436f87468ea7 0x129236fc1890352 0x145c281475582a2 0x145e1a983008a07) (w 0x7a60f481db0281 0x7de09b813b03ed 0x7b61fd81ed0435 0x7fc24387510df1))) (q (q (w 0x132626e84c88ea3 0x1be23abc2510631 0xdcc0dc46f9890e 0x12461fb84908eb3) (w 0x9aa217c3f3085d 0x8e41d4426b846a 0x93e119824e8753 0x105a216c3f30859)) (q (w 0xfc420d441787e2 0x1abe1f986ae8837 0x18ca1f9c3f30e11 0x3a4085463388c6) (w 0x8c611882568217 0x1ab2073c0e701e5 0x11e436840f38062 0x1ab623986e884af)))) (q (q (q (w 0x1cba28fc4790a3d 0x8cc35946d188fa 0xfc61f884188d67 0xf2220cc2350d21) (w 0xfac21343c988fe 0x4d62678134884f 0xa12267c4e30509 0x13ac14244e389ca)) (q (w 0x14842898450850b 0x131e26e84c688a3 0x133a09ac5190269 0x146c27144cf8a32) (w 0x133628a84cc89bb 0x32270c51509c1 0xa3c00644e38bce 0x8de11b800c851f))) (q (q (w 0x32119c2330019 0x179400644e58b26 0x8be117800c89d7 0x3211ac2350019) (w 0xa2400642398472 0xa5614a800c8513 0x32289c5df0019 0x16fc00645158baa)) (q (w 0x146e2f6800c8a33 0x32290c5e90019 0x178400645938bb2 0x154e2a9800c8b7f) (w 0x322eac5dd0019 0x14fc00645a98b52 0x362b6800c8a7f 0xa62005c00b0531))))))) (q (q (q (q (q (q (w 0x2414c4005800a 0xbac12282368013 0x11d41a983010156 0xf8412182828533) (w 0x12041e7456d85ba 0x128a2eec1130bb3 0x119c2efc41702a6 0x11d418080ab0552)) (q (w 0x61a17fc35305fe 0x524083418782ce 0x4541ef80f3025e 0x3f40c681aa8bc3) (w 0x179e1f382808bcb 0x107c2d945e985ba 0x3ec0d545ed8b72 0x1ba623b81890d23))) (q (q (w 0x1c263538111046d 0xaa42efc5df093d 0x81c115472f85fa 0x1d760a884168eb7) (w 0x128425181a7055a 0x1a0a3afc45d08c6 0x53625284a3029a 0xb1616282c90509)) (q (w 0x14a341c4670631 0x135a3b0c18d05de 0xcf435144d78906 0x1d8e24784a28d47) (w 0xc023b2c25d04f5 0xd6c32b476780f6 0x2400585188ed3 0xfe4219476b800a)))) (q (q (q (w 0x1c461d287108edb 0xeaa3b7c201095d 0x121c38d477187f6 0x18de23e86368ee7) (w 0x12b2370c3fb0dc1 0x13b20adc15b02ba 0xeb20aec2cf099e 0xe941d542cf87da)) (q (w 0x11dc0f286e48757 0x7ec24584ae899f 0x13b623e85fc83f7 0xb3a1e5c25f0795) (w 0x7411942cf87d2 0x1dd61738650803b 0x6ba276c47709d9 0x1f428d47778906))) (q (q (w 0x1dee0fc84ae8ef3 0x1daa3bec3670629 0x11bc18b476b8b9a 0x1df6128877c8eff) (w 0xd923c0c48b0959 0x8d23c1c303054e 0x242c947858016 0x1e1e303800b000a)) (q (w 0xc5a3c4c207044d 0x120c346478b8906 0x1e3638084b08d1b 0x139a3c7c48f0941) (w 0x5021b4c36d06d2 0x8b2273c17f02f2 0x1f400640d781ae 0x9843c2479180f6))))) (q (q (q (q (w 0xb9c31b478584b2 0x1e5612082828f27 0xe0e12c83830625 0x1a26344824f04fd) (w 0xea23c8c0690f21 0x5413c43a987ea 0x1a418147978502 0x98413782350f33)) (q (w 0x8da137c79305ce 0x84118479b85de 0x1e7608681b28463 0x1a523cfc1cf092d) (w 0x90c181469580da 0xdfc168839e8f43 0x107c243863a873f 0x86421a47a387f6))) (q (q (w 0x9aa3d2c3fb0e36 0x121c33347a7857a 0x1c404a466787f6 0xe4435047a9806e) (w 0x1eae259849e8d43 0x1ce23d6c3530155 0xbc04947398902 0x13ce279838e8f5f)) (q (w 0x1ec60db80230121 0x2aa3d9c2e70d19 0x45c0d847b5848a 0x121c36b852c822f) (w 0xd140ea81b90daf 0x1ee606d803a8f6f 0x8da3ddc6a70631 0x32c04947bd805e)))) (q (q (q (w 0x107c25847bf8056 0x1c439380908f83 0x11f403a86868f87 0x1f1e23e81a88f8b) (w 0x1dc23e4c2e70631 0x14a42194771874a 0xbf2294c41f0dfa 0x1dfc0da47cb85ce)) (q (w 0x1f3612182fc8eff 0x111a3e7c3530949 0x75431747d185ba 0xeb2317c487068e) (w 0x44c0db47d3874a 0x1e2439047d58902 0xe9c2384721844e 0xbf400d83008faf))) (q (q (w 0x1f6e16e83988fb3 0xf2a3dac0790f69 0x11fc18c43cb88fe 0x1f7e01f80908fbb) (w 0x128a328c47f0ca1 0x11d428b47e183d6 0xc5c15e83188fc7 0x32e065808c8fcb)) (q (w 0xf023c1c7830601 0x11e43d047e78e02 0x1da623a87688f43 0xb4c14147e985ce) (w 0x1fb61be86588fd7 0x1d823f7c2430155 0x1a94004476180c2 0xbac18046a58636)))))) (q (q (q (q (q (w 0x1e3e201878e8fe3 0x1e823f9c2d704f5 0xddc35447f585d6 0x9843f986a48d53) (w 0x1c4030822f005e 0x12dc33a46a58bc6 0x1fce233849e8ceb 0x11d415082a505fa)) (q (w 0x11fc12f83d08543 0x33c1c343d187be 0x1cc031822e8fef 0xf8412182788ff3) (w 0x9ea3fdc25905a6 0xc5401787fd856e 0x1f2e12187ca8fff 0xed2400c2ed062d))) (q (q (w 0x1842f2480388d6 0x6440db45e588f6 0x201e16e8282900b 0x1f7a3fac0630fe9) (w 0x174c173868d0ff2 0x202619085d7064a 0x18f2405c32f0709 0xfc141480d807e)) (q (w 0x204601f8092901f 0x6ec2de881381be 0x205e40485db102b 0x20661a9847505f9) (w 0x206e03a847d0355 0xc7c2eb86a50fbd 0x205c2d388090bb6 0x3ec3d8822e8d4b)))) (q (q (q (w 0x1b44175881b08c2 0x62435285d300ea 0x17aa352c8170b4e 0x145c2eb833d0c62) (w 0x118424181ff0c86 0x33c2de86df0afa 0x6a40e6808f01be 0x6242f1807508fa)) (q (w 0x7413887068a2f 0x15f624187b10122 0x15f403081110039 0x62424181b70d4a) (w 0x37c3a381a6803b 0x1a343f687af08b2 0x2422bec4830312 0x24200ac0150036))) (q (q (w 0x8bc383806104e2 0x175c00e857d002a 0x1a9428b85d3063e 0x8c01287ba803b) (w 0x20542d3422f8906 0x1fe4048401d803a 0xb9c18c868d04e2 0xc942eb85d30906)) (q (w 0x1a9400e85db0642 0x145e1458384803b 0x6aa2bec4830de1 0x14a2dec18908f6) (w 0x16f204ec2f1013a 0xc409742f181fa 0x18403885148b7b 0xc5c134879a8baf))))) (q (q (q (q (w 0x10b22f1c47f062a 0x62c0d3416982d2 0x5d432f442d81fa 0x18c624081b28bd7) (w 0xa0c15f802504d5 0xbdc127465f84f2 0x11fc3ba46a58036 0x1d1e1d385dc8de3)) (q (w 0x1dd606380bf0a71 0x14004800b0aa5 0x1a436e479b8ac2 0xbb435447b185d6) (w 0xb5c00446a98696 0x7140a047f985a2 0x1f2e23c87ca9013 0x1b1e24381d50d8d))) (q (q (w 0x12823a3c3d90e8d 0x119622b846503d6 0x115c32bc3510cad 0x1c439f481588d6) (w 0x20760a5812a902f 0x168240fc2070f39 0x1d43ef482187ce 0x6dc091881a9047)) (q (w 0xf12091c4830312 0x9442d086fd0e02 0xc5c18c83e706ce 0x167424180ed01d2) (w 0xf143be84ae8b43 0xb9422885010a5a 0x3ac074859d0b42 0x1c43ef40eb81da)))) (q (q (q (w 0xf2408e82ef09ca 0x6bc0db81f901d6 0x2082075c1890906 0x734074859b0e1e) (w 0x11f41ef859d0352 0xc7c2ca80750312 0x3a624380eb0b2e 0x1cfc048802f09c9)) (q (w 0x165403a80e90fea 0x6240758597063e 0x9bc3e440e9890e 0x11f419185970906) (w 0x3a42a583290b2a 0x11f403e869081d3 0x152c091859681d7 0x152a076c32b0642))) (q (q (w 0xc942ca4123837e 0x1c82076c0ed04df 0x7942cf80f5024e 0x133c0768599096e) (w 0x1ba2076c0e90b46 0x4a4048412780e2 0x11dc0c481ab0253 0x6fc2a580e90b46)) (q (w 0x165a1e4c0ed0b22 0x4440db8483063e 0x1d4030859509ca 0x6fc2a581270792) (w 0x3a42d180ed0b22 0xc7c2ca40e98312 0x1f7c241859700ea 0x4cc0a5880881db)))))))) (q (q (q (q (q (q (q (w 0x167c07d8035034a 0x52c01f81328793 0x1b9c0ee81c503ea 0x167c0d581a508ee) (w 0x6240d7874101d2 0x116402941f581da 0x50410281c90dbe 0xf2427281f501ea)) (q (w 0x6bc3a080e90b3e 0x3b40c481b70222 0x18403884e481d3 0x3b40db811101d2) (w 0xca42ca40e98312 0x3a42a5806901db 0x139407580ec83eb 0x6240db811103ea))) (q (q (w 0x4ba076c0e90a96 0x152a0fac0fb0022 0x120c2cb80e90646 0x81c34b40ed81da) (w 0x48e07481228793 0x6ba257c4830e81 0x114c07a8141040a 0x167c37381a9034a)) (q (w 0x48c2c880ed0312 0x12bc191859681db 0x3a6074854b01da 0x1e82076c22f0125) (w 0x3d4096412385ce 0x165603881a4895f 0x1bf22cdc78d0785 0x1d4379459d86ce)))) (q (q (q (w 0x75c216459f81be 0x98c1e745a188f6 0x3dc09945a3822a 0xc8440985988d23) (w 0x6ec0de85910a96 0x152a374c0e90b1e 0xadc1d0470f837a 0x1cc03184e48e43)) (q (w 0x192e1d3864a89cb 0x10fc22382b9085d 0x1a3427280908573 0x1ba42cb82e7007e) (w 0x3a42c781bd0a96 0x204c2c8426f84de 0x1664074858f0376 0x3a42c7870f04de))) (q (q (w 0x9be38086fc81d3 0x139604982210361 0x1a9200ec01d0aa1 0x1d42eb454b854e) (w 0x163e23c87cc8aa3 0x1e3a150c2a30541 0x11dc33a459188e6 0x166624184e88b2f)) (q (w 0x192a216c47b0859 0x120c3dd45d787b2 0x178600085e08c97 0x21a33ac4530ebd) (w 0x1782001c0830006 0x6c34440838062 0x1c2418c408784fe 0x133a2f0c7070906))))) (q (q (q (q (w 0xea423846a581ea 0x1c3e15484a48dd3 0x1d7e20581ef0949 0x1df60168111025d) (w 0xc6418b82bd0d1d 0x1c00080848d1f 0x1e36030808e810b 0x252075c18901d5)) (q (w 0xd94182478f81be 0x1eee14482950466 0x1c6a087c10f0255 0x49404a46d98db2) (w 0xfc09842238446 0x88e03a82230f9b 0xb42f5810f0281 0x6343c187bb052e))) (q (q (w 0x7940eb81e308de 0x11f40d281ab03c2 0x242087c0eb00ea 0x1d408781218242) (w 0x1f14094822283af 0x43e03a810f03ae 0x30e29c80c30acd 0x30c05c80bd0a6d)) (q (w 0x30e390839c817b 0xeb414f83ff09a5 0x127a094c0e9075e 0x1bfa0ebc5df0822) (w 0x3a421341e381d2 0xa7e07484be8447 0x4d2213c0e909a1 0x3a4269413581d2)))) (q (q (q (w 0xb9c121881881d3 0xb40888130897f 0x44c1ec83cc89a3 0x44c1e843d9874e) (w 0x6dc086814087a3 0x134e22e8469091e 0x1bfe0a881490881 0x166e1d2841f0b35)) (q (w 0x42e21384cd0215 0x2c00280090ba9 0xbbc3c544278c26 0xa9e153870e899b) (w 0x3cc09880390aa5 0x4c096470f87be 0x11a435a47218262 0x16c02b856e8d6b))) (q (q (w 0x118c1ef83cc80af 0x11840da405b88da 0x9a41e7478388de 0x1123ddc47f022a) (w 0x1cc055404582aa 0x4413d4155848a 0xf2a3e2c2450156 0x12041ec43cb87be)) (q (w 0x1d418f85f89013 0x209624383bc9043 0x23a333c41f0ccd 0x1cc3c7482780c6) (w 0x20a616380e88f1f 0xfdc173848308e1 0x1e1c23e818907ea 0xa340de83230b6e)))))) (q (q (q (q (q (w 0x43a146c2970526 0x19fc27142938b3e 0x18403884e287eb 0x167e031809087ef) (w 0x1f62415c2e71031 0x20b61a9847505ce 0x69a353c6a7062d 0xef2417c45308c6)) (q (w 0x14c438d8435042a 0x14ac28284a90a0e 0x121c20f83fb0a02 0xffc1fe80e8842b) (w 0x33c28785e287fb 0x109621284aa8bc7 0x644376436d86da 0x11d426a46ed85d6))) (q (q (w 0x20c616f839a89ab 0x17e2419c4870df9 0xa362b08329051a 0xef2115c2090455) (w 0x208414643bd8e2e 0x1c5e083812a8ac3 0xee2375c0790dd5 0xfda138c27704e2)) (q (w 0xa340478093005a 0x138c3a483f484ef 0xb401a820f014a 0x9dc04880cf01aa) (w 0xa3414b813f027a 0x4fe2b0813d8312 0x181c2cc83f70279 0x4f61468189027e)))) (q (q (q (w 0xa3409e80df04ed 0x6ec40985cc827b 0x184c146813d0b6e 0x1bf422483c2827b) (w 0xc8409e413f883e 0x57c0b183c284ef 0x58e039809082bf 0x167c346807309c5)) (q (w 0x17e401f82e70122 0x9dc303813d064a 0x64404d413d851a 0xf6c16e82788137) (w 0x100c1f0844684ef 0x4fc3a687c0851b 0xf6e09e8742852f 0x1174242877b0369))) (q (q (w 0x814103814087eb 0x1dba1fbc13d036a 0x35433244498916 0x12d42e2435986b2) (w 0x133c2d744858966 0x16e2271c6170b8a 0x23a2b0c5af0966 0xf541da45b7819e)) (q (w 0x4f40a043d5874e 0x173609e86b28283 0x1b4a0eec13d03b9 0x4f437345f9827a) (w 0x76609e81d88c0f 0x1c4a309c13d0dc5 0x4f434546b3827a 0x7a609e81e88d17))))) (q (q (q (q (w 0x1b7a369c13d0da9 0x4f400246d5827a 0x53609e814c800b 0x2a004c13d0011) (w 0x4f4273400b827a 0x1b7e09e878489cf 0x1fe22f5c13d0bd5 0x4f426946e3827a)) (q (w 0x134e30381a4827b 0x19142ac80d10a91 0x34c06f85728c8b 0x1c4e00285a88dcf) (w 0x1d0e01f83e7100d 0x1c4e00580090e25 0xf8c07c8407076d 0x3e420383b88e93))) (q (q (w 0x76c2f5474d87c6 0x1dee07c81328edf 0x8b411482050bd5 0x7a42f5875a8f0b) (w 0x1bca0edc78503b6 0xfc2f4475b81aa 0x151c02e854c8bd3 0xf9c3e8405980b2)) (q (w 0x20860b781328ff3 0x20d60c283e70261 0x5021d8c3fb0761 0x1b9241bc17702fa) (w 0x50241cc47b01fa 0x8aa105c20d0416 0x2cc379422b8ede 0x1dbe20e86408de7)))) (q (q (q (w 0x151c03280770aa5 0xb741f384449077 0x20fe0c887d4907b 0x1f52420c2050281) (w 0x11b42ee48438312 0x1772422c3df0faa 0x18c2423c5bf07be 0x197c41e48498226)) (q (w 0x6c2425c18307ce 0x1a5a106c10d041a 0x1e12426c6d30416 0x8ae25b80d10456) (w 0x16841f285eb0265 0x44436145a181fa 0x21061038840909f 0x2132428c4b703b5))) (q (q (w 0x1a1e23b86870a1a 0x1592423c239108d 0x1a1e2a481890d0e 0x1532426c20b0361) (w 0xfcc1ec4853837e 0x15621ecc4810e8e 0x12e435c4747837a 0x6f42a946b98412)) (q (w 0x108e211843490ab 0x153a42bc1bb0a9d 0x1d142ae4859837a 0x4b242dc1090226) (w 0x211242ec721020e 0x12d411344198832 0x1b43ad485f8306 0x3f4167861890c3))))))) (q (q (q (q (q (q (w 0x5d40ec461981de 0xf32359c7850d66 0x5b41f9478587e6 0x21143ea805b0362) (w 0x90413d405b8226 0xfdc36a424185ae 0x181a1f9c1890a1a 0x2074417481f903e)) (q (w 0x107c285481d81ea 0x20be38083c68a17 0x1c6a40fc189103d 0xf441a46398c72) (w 0x1ab63568140807b 0x19e20f6c17303d9 0x19e601f85e907ce 0xaf441ac28b070d))) (q (q (w 0x17a416e8399049e 0x93a431c4b30e86 0x218e3a1886306ae 0x1b4c21687310d59) (w 0xf94097813302ca 0x6920b2c0fd007e 0xe62216c06d03ba 0xa2c15283a10fee)) (q (w 0x1ab62ef849f050e 0x10d20adc15b0845 0x3d40a04423828a 0x62e0d481a50316) (w 0x1732359c0d90d65 0x1d0c2f480df05ba 0x101411f83b88e63 0x219619783628fef)))) (q (q (q (w 0x219e1a583570e25 0x9fc14182b504d5 0x3fc12383b890d3 0x117c1dd486b87ca) (w 0x196c11a486d88a6 0x6760ce83ac8cb7 0xb742f485cd0e85 0x21be16c84468b9b)) (q (w 0xa5a438c2d5085d 0x1f0214bc52b060e 0x2104113487383fe 0x53243ac1830816) (w 0x11a41fa414d82ce 0x21de24684a287eb 0xeea35bc03f0d6d 0x89a43cc247020a))) (q (q (w 0x63c318487b82ea 0x21fe2f5813090fb 0x22062958307027d 0x10e054804303c5) (w 0x18c20f1c785079d 0x62408986a51082 0x1e163528840879f 0x2172146c2dd0519)) (q (w 0x1644273485d821a 0x1b6e11f86da8b23 0x1f4a441c40b0281 0xdfc1cc462b8c56) (w 0xd8424f437f85a2 0xa942ef4361881e 0x221e0e281f2910b 0x112442c885093d))))) (q (q (q (q (w 0x62440b4045855e 0x1fde1f087f6855f 0x20c21acc4b306b1 0x11ec43c481781ba) (w 0xa36259828c9063 0x1a9a1b0c47306c1 0xdf42f146a78906 0xff61f483fc8bc7)) (q (w 0x4a243ac4b510e9 0x11bc1804129859e 0x1ec23b835f0352 0xd2c1cc41f183e2) (w 0x123c44142cf86f2 0x21ca43cc4a3094a 0xd2c356488386e6 0xbc1404889891a))) (q (q (w 0x223620a80049117 0xde61a583790739 0x223e22f846d0369 0x16c2448c2630469) (w 0x1d8c0a048938376 0x8e23b1c4770da6 0x2256004800b000a 0x214a0b6c16d07b1)) (q (w 0xfc2b148538376 0x19c1758684912f 0x10a621484448d0b 0x93428f80190155) (w 0xe9c1eb8256888b 0x8a40a6822c9133 0x1c840a88106829b 0x59c0a04229825a)))) (q (q (q (w 0x60c43a844682cf 0x7a410e8696845b 0xe9c07f851e8e43 0x8e411a85dc8a3f) (w 0x5b60b688088473 0x11a4237872f0d69 0x202642081b08e5f 0x10243b484670f55)) (q (w 0xc8c429854e8f57 0x6442f5870e90eb 0x21d40d881b7040a 0x1c3e19181130902) (w 0x119c17587e100fd 0x12dc1a9858f0156 0x1c643cd47e18486 0x1524322839f06f2))) (q (q (w 0x20d21bcc4b70712 0x2c119439f850e 0x92612682490012 0x7ac25b80d90299) (w 0xd341ad8712829b 0x18c03985d483d7 0x1c6609c8186849b 0x20d625983530cc9)) (q (w 0x1a6a43ac1bb0b55 0x87408b489b8376 0x200c3d0411783d2 0x11d4201824307c2) (w 0xd3417482fc9007 0xfc361489d88ea 0x227e07a81a68d87 0x2411b807f0609)))))) (q (q (q (q (q (w 0x103c124800b000a 0x37c41a430588ea 0x228623382fc881f 0xa0243cc1e910f1) (w 0xd6c21348a385a6 0xf9c42e48a5869a 0x217643c81370306 0x21e60de81bf0b49)) (q (w 0xc0403186790469 0x5541c3810705d2 0xbf2453c0cf0bd2 0x18c15080090466) (w 0xe84444846700e6 0x11d406f86ad05fe 0x37c06142a186a6 0x46c13383d28187))) (q (q (w 0x11a40d3411b8856 0x99e0f2867701fa 0x30e1a980c30541 0x79444f84170f9d) (w 0x11d41a985df08d2 0x157420785c88543 0xc143f988188743 0xc161a984750492)) (q (w 0x119c1b08009046d 0xc1440c86850dd6 0x1d8a182c3530492 0x228425143618ebe) (w 0x46c00443d388ea 0x108412986408237 0x103e23086d484a7 0x22444b866f0121)))) (q (q (q (w 0x14dc0658566882f 0xfc1f282828843 0x11ac36d442b8486 0xf94121827c8d5b) (w 0x7943c2885e84fb 0x1d7e1f282568db7 0x9fa3e7c0fd099d 0xfc3fa82431122)) (q (w 0x1ab43b4451f8a3e 0x9fc15a826b0012 0x11d401f842b113a 0x5dc21446ad8486) (w 0x1a4180442986c2 0x1411b47f385d6 0x207640e820a9113 0x21f2426c84d01c9))) (q (q (w 0x1c3a43ec87f040a 0x21fe44c851f01fa 0xba4445825d070d 0x1d432180cf0532) (w 0xd4c3ed866505ba 0x11d43d543878966 0xb3c3cd47ab86a6 0x30e25b80c2859f)) (q (w 0x96141802504f1 0x87411087550255 0x19ec3d78841043e 0x1714048824d0222) (w 0x1e723aac03f0642 0x11bc23081e9043a 0xa415d827a8f3b 0xbdc126811104ba))))) (q (q (q (q (w 0xc84452803f0fbe 0xa619085590eaa 0xaee35d82bd114d 0xb743ed85e9070e) (w 0x11d4184883507ce 0xaf6190848506a6 0x1b6c1a9847510b9 0xaf42a78321090a)) (q (w 0x61c38b42bd8052 0x44433d8139030f 0x37404880630a32 0xfc0c98811019e) (w 0xc24061835302aa 0xbdc33585a485ef 0xa4184803f0186 0x1e741e942f7857a))) (q (q (w 0x76c23a801b0fb2 0x14bc281885a8e2f 0x177c22e83f5036e 0x1c5c03f82eb0ed2) (w 0x107c2ad8193029a 0xd4c23a872f0ac6 0x12dc1bc837305fe 0x79411e83d2829b)) (q (w 0x5342a682ff8542 0xaf417b854f096e 0xbfa014c02906a6 0xa20a6c4b706a6) (w 0x6ec2d740298646 0xc842ac803f0cd6 0xdfc16742bd8052 0x154a167c7ab05ba)))) (q (q (q (w 0x1e9c2f442f780fa 0xe1c45342ff8fb6 0x17a417f86bb04ba 0x11d41f382dd0fb6) (w 0xc2441a84b306a6 0x12cc1a982ce85ff 0x384086803c859f 0xb3c42981f106c2)) (q (w 0x84425982ff0cca 0xf615e83530052 0x4a408581450e29 0x6ec2bc412987fa) (w 0xfc406809100ea 0x15fc0318298859f 0x7fc33d8155101a 0x61a17fc35303f2))) (q (q (w 0x6c4408813901ba 0xfc0aa866b007e 0x6ec20b859b0212 0x84418f80ad06e6) (w 0x4e617f82cf06a6 0xfc04880751125 0x25c09441398272 0x2c405781610132)) (q (w 0xc3c0f88547016e 0x1c44129885304aa 0x132427b8503093a 0x14cc296852f0a62) (w 0x7fc1b988830b36 0xe942b1855f003a 0x19ec40e81b68253 0x1a42a980310222))))))))) (q (q (q (q (q (q (q (q (w 0x214c0c480eb0d0e 0x4e42ad81290a92 0xaf40148493007a 0xb4c16c8004807b) (w 0xa40df803c8253 0xf61f286ac8053 0xa419083090ab2 0xa4184803c8273)) (q (w 0x1f8438b87ee830f 0x61c2a781f1896e 0x4e41a9819308ea 0x99a129c1bb0052) (w 0x11ac3af4267896e 0xb3e07e82bd8b1e 0x4e41a981870a9a 0x138a09cc02904a6))) (q (q (w 0x124c0de85af01fa 0x16920c3c1bf0642 0x99c0f84253859e 0x22423a81bd04a6) (w 0xa409c818706a6 0x30a014c139037e 0xc242e483a1007a 0xa42ae83210c1e)) (q (w 0x19ac2d9403d8376 0xa42ae803f007a 0x17ac3c48140807b 0x165c234848f113e) (w 0x12dc0de85b303ca 0xc84307835308ea 0x1722061c03d0052 0xf401480c3037e)))) (q (q (q (w 0x20c12687de807b 0x171401e8559021e 0xf3c38740838642 0xf42e280830112) (w 0x210c2d740838642 0xf419080830376 0xb7415d85e88107 0x11d425988350fb6)) (q (w 0xf7c2d140c386a6 0x16a09cc46b08c2 0xc2438783df0186 0x6b2061c083007a) (w 0x1b4a0c3c4a70eba 0x8f40c382990236 0x119c237846b05d2 0x11d43f187ad08c2))) (q (q (w 0xb74214411b86a6 0x3ca0c3c3df0966 0x1a4c14082d102d2 0x3ce13181150062) (w 0x46c034807d0a32 0xf41ef8187029a 0x456061808306a6 0x46e3f181390531)) (q (w 0x1f42a9818701e5 0xd4c08d807500d2 0x30c08a81bf07be 0x21fa041c083007a) (w 0xf601e808307ae 0x20e06280c70a6d 0x1a42061c03702c5 0x1cfa079c03907ce))))) (q (q (q (q (w 0x44c0d8411580fa 0x53611784ea8237 0x58e1f683eb0785 0x1a9c0fc83670961) (w 0x53404941878362 0x1f0c275414d8a1e 0x6b60e281c90ec2 0x17da0a6c78d0299)) (q (w 0x83a0f8c3250de2 0x7c430885e301be 0x187c08e81ad029a 0x12b4297850302c6) (w 0x6bc0db81f90212 0xfac1f781890e82 0x6ec2e5411d8906 0x13aa0a6c81101be))) (q (q (w 0xb9c03180730d1a 0x184419285f70fbe 0x47608e85b5029a 0x17da0a6c1bd0b69) (w 0x166427580eb0652 0x13340de85b50312 0x58e302811d0abe 0x12dc0d9811f044d)) (q (w 0x6243c284cf03ca 0x6f40df85b50b96 0x11f42fb411f8906 0x53430c86e50652) (w 0x13dc2548497039a 0x47c31286530a5a 0x157c1f583ef07d2 0x181408e816306ce)))) (q (q (q (w 0x1844195855e823f 0x476302811d023e 0x221208fc16b0e39 0xd2c24682dd0b1e) (w 0x6fc2e0414d85d2 0x58e18f803d0aaa 0x155a0a6c4750299 0x41414a416b837e)) (q (w 0x9b4139880110da 0x170a082c7ed062a 0x2214082816b82d6 0xe64067816305ba) (w 0x32405081f3013e 0x127c0a9839d01a2 0x27e246834b0946 0x58c04f86a902d5))) (q (q (w 0xd2c1ce80d1019e 0x116418b816a813f 0x33c0b1809f08a6 0x27e1a5839d01a2) (w 0x384246868110a5 0xe74108839905be 0x242050c09f0696 0x9d425181c7009a)) (q (w 0x1aa418b831508a6 0xe6404f848d05da 0x7ca064c34b073a 0x75c0e380a30bca) (w 0x84422984a3110a 0x7cc1d98732820b 0x127c44281d708e2 0x58e246828b0946)))))) (q (q (q (q (q (w 0x11dc0b5c1bb0b59 0x6340b141ad863e 0x71c0f9804d0146 0x123414584a303ae) (w 0xa2c08281ad0672 0x354108834b091a 0x77c0b5404d85ba 0x5940f94105863e)) (q (w 0x128c44281d7020a 0x324026833b08b2 0xa2c10880a101aa 0xb7404f839d091a) (w 0x1a72026c34b0732 0xd2c1ce83890192 0x3260de85ac8143 0x12342e185570cee))) (q (q (w 0x1e2a082c31f0696 0x134050810505da 0xf42e1404d863e 0x6f42aa40a18b82) (w 0x58e0de85aa820b 0x5ae2aa80e10cee 0x5ac06c868110f1 0x59443a40d98aaa)) (q (w 0x123444280d90d36 0x53404f839d0712 0xd2c1cc82dd05be 0x226c06c4165809a) (w 0x19b404f839d0712 0xb7c0a68165091a 0x136026834b0732 0x13204fc1bd0aad)))) (q (q (q (w 0x36625b804d86ee 0x53622c879d0945 0x5962d5831f0b59 0x59404f831f0209) (w 0x1c84251416b88ea 0x12341a5867702d6 0x36606f80d9096e 0xc7c01e810502c9)) (q (w 0xf418f8514820b 0x36606c885082d7 0xfda0d6c03d0b55 0x79436d86a50cea) (w 0x7c625b81df8312 0x7c40d6c1bd0359 0x6b20f8c03d0aaa 0x7c401e85550f9e))) (q (q (w 0x20b403f87e2835b 0xdec18241f185ce 0xc5a0f9c2e70f16 0x1f3c064425386f6) (w 0x12dc3e781f30aae 0x27a064c1ad01b2 0x7ce0d685ad035a 0x1a943c2887b0ec5)) (q (w 0xd4c25b81f303ca 0x1b6c15382a083e7 0x2a0f2c4b703ca 0x6d41bd821d054e) (w 0x76c0f88191099a 0x120c41581e50d66 0x36425b80c903e6 0x62435283f68193))))) (q (q (q (q (w 0x1554241816303cb 0x3260d680c90bde 0x2920b1c48303c9 0xbbc0da8053040a) (w 0x1292052c4830322 0xc641c88235111a 0x120c06c831b062e 0x120d6c4b703b6)) (q (w 0x1c240a683570636 0xfdc10e81ad08ce 0x76c2418599036a 0x12dc359822b014a) (w 0x1a8418b40a581b2 0x11a422d846f0e42 0x12dc0ed8483014a 0x12dc35981630006))) (q (q (w 0x76a052c0c905e6 0x1f3c0ef40d98e42 0x53404f85ac829b 0x294064831f096e) (w 0x13343cb8236814b 0xb4412c82530cb2 0x292064c37b0906 0x117434140a59026)) (q (w 0xc641998384829b 0xf941dc4163862a 0x82c0da41ad8486 0x82432741df8906) (w 0x9241a882fc83cb 0xbbc0c8805283e3 0x8d411b831280a7 0x8ae18f85c283e7)))) (q (q (q (w 0x7340e8865d0351 0x3dc09542638326 0x34606886b884cf 0x4bc3be80350471) (w 0x17c211cc83f0226 0x2132136c31f007a 0x3e410f804900de 0x1df426887af0122)) (q (w 0x9fc43480270cf6 0xf94121851f0856 0x227c420421f807e 0x9ce3bb8189103e) (w 0x5920c5c6070315 0x3a214cc5ad007a 0x8c41e042a18566 0x18e421a42318786))) (q (q (w 0xa9e1fd841f090e 0xc62159c4bd0739 0xaee2418237046a 0x20e2167c47d05f9) (w 0x11e417e42ff903e 0x121c1b98528860b 0xc84213880d0afe 0x9fc16183df0b7e)) (q (w 0x6f43cd803f04f6 0xbf423a851b07f6 0x8d411983050a26 0xa5415d8787046e) (w 0x1e6a182c289051e 0x6ec0de876b0e56 0xccc19084268667 0xa5415d878705f2))))))) (q (q (q (q (q (q (w 0xbe61828289051e 0x5ac1b2806f10a9 0xa3c14a82bb0f0e 0x144a0b5c3050512) (w 0x9fc16183e50f46 0x146c03f803f04f6 0xc0c0b5881906aa 0x64c11b82350466)) (q (w 0x211c17c8305067a 0xc7c3c3416b846a 0xa2414782950576 0x154a0b5c16b0a2a) (w 0xc7c28a86d10646 0xaec3c382370466 0x16a4144828f052a 0x114c274416b82d6))) (q (q (w 0x44409542f988b6 0xcce0398302860b 0xce603080710b25 0x6ec2d688230c51) (w 0x1f7a1bcc1bf0aae 0x1d43e3437f8342 0x74436286ca870f 0x8ec30583af068e)) (q (w 0x17bc300874310c6 0x129c1cb84a08723 0x18ac33383f90c16 0xe44304841f02e6) (w 0x1174406867b03f2 0x150c2c98111036e 0x15c406e80610346 0xe1c43088110fbe)))) (q (q (q (w 0x210c30183a506fe 0x3bc07e80fb0c02 0x16b40c481bf0aae 0xce20d1c3790376) (w 0x6240d381a505f2 0x19e438c830486ff 0x37403085930cf6 0xfc40688110fbe)) (q (w 0x86c1f38820860b 0x149c0f684db0c12 0x3741a386cb0a86 0x49c3d486010c16) (w 0xdfc0e68305055e 0x160c2b881ff016e 0x17bc406803f10c2 0x155c10881a31036))) (q (q (w 0x6ec2d68189037e 0xd42c9412786f2 0x54415c41a3805a 0x20020f6c1370292) (w 0x113438d421b8702 0xfdc0c78140860b 0xafc160831486f3 0xd741a780048583)) (q (w 0x9ce241827286ff 0xe0609b86af0dfd 0xe46175847d0f31 0x67a1cbc3771001) (w 0x13ec2618525060a 0x67e1fd87d309fa 0xcca182c1830259 0xd3c1804333848a))))) (q (q (q (q (w 0xa0c16b83f0873b 0x1fca1d0c24710d6 0x13c11a43af88fa 0x114c18c43b38032) (w 0xd921e7c2e70cae 0x121e9c2870522 0x1c4a1f4c6df04b2 0xfae19782b70546)) (q (w 0x19521f6c62d1049 0x7fc0da857908de 0x122437e43ef83f2 0x137c27084dd06d2) (w 0x6d40fc859a86d3 0x192c1b3846f0212 0x1fa1f8c3150632 0x4240c343fd8002))) (q (q (w 0x424353413f827e 0xd9c18a8251078e 0xb6c389413f827e 0x20442a642d585aa) (w 0x153220bc32305b7 0x105e20b80df0646 0x10a601f86990125 0x1f4a226c42b0b61)) (q (w 0x5161ff8715028a 0x94412f87110b65 0x125e104877e891f 0xc1c118c3690461) (w 0x7a42c843698a56 0x7c4389417982f2 0xcd423841f188f2 0xf52027c04f062e)))) (q (q (q (w 0xc5414c43d5880a 0xd241688712893f 0xfac2be44a38546 0xc8419285ad0b56) (w 0xfac25185ae87d7 0x16ac19482da8947 0xfac2d783950946 0xeac0b9843885b7)) (q (w 0xb7c2d8853b07f6 0xe5616d82c30b1e 0xbe40aa806302d5 0x8ec05582fd10a6) (w 0xef211dc2db072a 0xbe620f852b060e 0x147417c848307dd 0xd1c0e882510d96))) (q (q (w 0xbe62d9831f0b5a 0xc541b386d71065 0x16b41a381d105f2 0x16ba17cc5b3063e) (w 0x10c402d82f9064a 0xe5616686cc85f3 0x21121d5c3e7101d 0x8fc38943bd84be)) (q (w 0x16bc2b0804c87d7 0x494141404d8532 0x49616c87f7047e 0xfbe1f488a30e25) (w 0x16a402f839701c9 0x166440887df07de 0x120c0c781df024a 0x20dc0c2817d07c2)))))) (q (q (q (q (q (w 0xa64435803f0306 0x12d40bc40e58806 0x1f2c3fd81ea824b 0x39442941798532) (w 0x16aa072c1250b4a 0x16bc0bc8125864a 0xf02072c0e5051a 0xb94227831304a2)) (q (w 0x6161bd831482f3 0xfaa0efc31b0531 0xfc2418283072e 0x1e2a146c29907ca) (w 0xb961f482ed06ee 0xb5c17287350e25 0xca42a681df051a 0x77e14c84bf0b56))) (q (q (w 0xfa40b5802f04f5 0xd343fa82db00e6 0x1f2c09187e90486 0xc9419585ab0a9a) (w 0x16e414c81df0b5e 0xd9c24f40e581ca 0xfe40b9843483bf 0xd5c40b82b10a76)) (q (w 0xc941f485af05ae 0x16ac17680170036 0x1e2c26687df0e12 0x14ac28388530afa) (w 0xa641b381df091e 0x16ba0b9c0e50b62 0xa7c21b80cf058a 0x85c24485791022)))) (q (q (q (w 0x7ec439885303fa 0x14c40a284b10956 0x14ac28284f70a0e 0x97c24785b30a02) (w 0x16c414c85b50b4e 0x16ca0b9c17301ca 0x3942d8805b07e2 0x39614c84830862)) (q (w 0x97c072417382e6 0x10c414c81730bda 0x77e01b87bc82e7 0x5ce0b980a50b49) (w 0x55426a80630b51 0x96413081eb03f7 0xcac2d5854d01ca 0x5cc2d78299064a))) (q (q (w 0x5ce143851681cb 0x158416e88670731 0xa3607285b90b5e 0xcac2d581fb0a99) (w 0x16aa0fdc299064a 0x96419281fb03d6 0xa34162c29904c2 0x1aec1ac8886851b)) (q (w 0x169442981b507ce 0x102405284a50d6a 0x13416e886707d2 0x16e416285af0ac2) (w 0xa64188825901ca 0x13614c8259051a 0x2942d285e910a5 0x16bc07285b9009a))))) (q (q (q (q (w 0x7ac34681fa809b 0xa6419285ab05ce 0x120c3f240e5809a 0x492072c0e50532) (w 0xa6402680e505ce 0x39613487dc809b 0x9f2092c4831009 0x16ea0f5c03104ba)) (q (w 0x19a421941fb809a 0x1cc3d9823484fb 0xc6401f859f0122 0xb161738483051b) (w 0xb6e162832b0a99 0x16ba172c48304a5 0x4243a942ed85b6 0x6e429781b70a06))) (q (q (w 0x94418b83670ce6 0x16ec229845b0b66 0x13432b8651079e 0xa1c17681f10b62) (w 0xff20f8c28b05ce 0xdec389428b800e 0xb9c17242ed86ee 0x16bc176878a8623)) (q (w 0x7c617381f105b6 0xfc12f83df0d11 0x21cc380871085b7 0x7140a5816686b3) (w 0x59e0b585208297 0x11ec42086070205 0x19403b81668207 0x155418f855680cb)))) (q (q (q (w 0x151405d858480ef 0x11e412483b48177 0xbf41a7828a8493 0x1a2a181c2e90606) (w 0x1f540d88131031e 0x8e61ef8239007e 0xa0a17bc06905ed 0x8e21bdc23d05b2)) (q (w 0x11e43eb42398226 0xd4e1a988a4879f 0x13ba014c3bf0051 0xdf42be43eb88fa) (w 0xbde03a82f687df 0x1cc21f8c1e1113d 0xf9428f43fd8972 0x40e10381028813))) (q (q (w 0x412204c4090d59 0x12d411641058612 0x10d601c83a0845b 0x1982021c0b50085) (w 0x35440840b580ce 0x21042f584ae886f 0x10e60898729040a 0x2721eac23f07a9)) (q (w 0x5f43e8409d8322 0x1ac4309444f880e 0x127e0028166891f 0x6ca251c31f0be5) (w 0x8ac2e044ab9082 0x12be03387f08457 0x12de18f803d0be9 0x11b40c787490281)))))))) (q (q (q (q (q (q (q (w 0x15bc0148576897f 0xd561aa87b48053 0x130e17483490b1d 0x4ca267c0390d21) (w 0xd2432144d181fe 0x18432d44db85d2 0x178226ec18900e2 0x182c030851b04c2)) (q (w 0x1c441185fd063e 0x62435f44df8fbe 0x138e089887c89c3 0x81442085eb04cd) (w 0x13a60f885aa84cf 0x16b204ac06f0129 0xc842a685ab058a 0x2aa275c32b064a))) (q (q (w 0xafc309424b8496 0x13be01c8794857f 0x16b40f883290b55 0x116c25f44fb8646) (w 0x6e40ff8578897f 0xeda27ec36706fa 0x8e42a6415382a6 0x543a143b789f6)) (q (w 0x120c18b84cd0e12 0x13f40fd44fb90a6 0x13f611f874283f7 0xe4c128876f091d) (w 0x20442f483e70756 0x140c02684fd0b62 0xb5442981fb0a5e 0x16cc27d837705da)))) (q (q (q (w 0x13ac2d741fb876e 0x596179816503f6 0x3542dd82f90ad1 0xc9440885af009a) (w 0x1360b285b910a6 0x214a06ac45b094d 0x8ec2264165901a 0x14c4254849d0f4a)) (q (w 0x6fc441854d0a5a 0x13ac2d781650af2 0x16b42d985b90bda 0x7c414c85bb090e) (w 0xe0408341658b56 0x10ac03185a90efa 0x1f7c06183e70bd2 0xb7402685ab076e))) (q (q (w 0x1341db816510a6 0x1c220b2c4eb0b5e 0x16ac0b282eb0186 0x1e2a026c853009a) (w 0x12fc0da41658f06 0xe426841f18792 0x7c642081f083f7 0x16bc02684170b49)) (q (w 0xca42a6423b89d6 0x13ac02684288533 0x16b2026c4e90532 0x1a72026c04d0476) (w 0x43c2f78211064a 0x18a211dc66301be 0xb5606f8299821e 0x181c16a811f0d85))))) (q (q (q (q (w 0x12e414c411f8476 0x181c026411f823e 0xa6616e884a8477 0x181c0c583eb0ef1) (w 0xfc440442d588fa 0xb52176c47d0312 0xf4176810d0222 0xbb61a085fc85ab)) (q (w 0x128a17cc459081d 0x5b43184341807a 0x3940b3416d8226 0x92e1a8824a81cb) (w 0xe06305831f0bf9 0x10fa03cc0790c69 0x17ea1c9c44710e2 0x19821d5c03d063e))) (q (q (w 0x103e03a83b786a2 0x1ea43c680ed02cd 0x10a603087de882f 0x10fe3ef83250cdd) (w 0x1682226c3210c11 0xcac2b1448f807e 0x185221fc615087e 0x113430a44a3864a)) (q (w 0x30c3468166889b 0x17ec22682e70b3e 0x158a226c03f0946 0x10fe21f844d037a) (w 0x9ea1d5c3ab0c4d 0x10d2226c0270046 0x1a40b3443587ca 0xf240d8818b0222)))) (q (q (q (w 0x17ec23e83f11082 0x17ea0c5c189063e 0x9cc23e84a38652 0x204c2b1818b0c12) (w 0x62c07584a28317 0x204c2b181bd009a 0x133c20d418b887e 0xf9c3e881fb09de)) (q (w 0x7ee16e84b90306 0x7ea21fc4a90d9d 0xab420d41fb814a 0x128e0ea8546855b) (w 0x12fe2b283290bf9 0x13a619183290bdd 0x62a13bc25b04ed 0xc7c2b741fb83f6))) (q (q (w 0x8c0d844eb8ae2 0x10bc089830489df 0x1fe420d813702a2 0x2940c183e7107a) (w 0x90c14c41378972 0x11f41f884390836 0x1fe41f380a50312 0x1e6a0a8c4b90306)) (q (w 0x130c13c865f04b6 0x10fc280425b8486 0x96c114855b10b6 0x6f42b2854703aa) (w 0xb740528151009a 0x10741f386b307fa 0x60c3fc83f9107a 0x13a403b41518972)))))) (q (q (q (q (q (w 0x5460c583fd02a2 0x210411381f7085d 0x29417f85d7089e 0x60c41e86b30906) (w 0x4dc1f380c90972 0xfa209bc3e70192 0x7de2418707072e 0x4de0c5813702a1)) (q (w 0x546301831f0be9 0x10641e4842f1079 0x4dc14384b90306 0xc0209bc18b03f6) (w 0x11f4173868d0f22 0x8a6018884e83f7 0x96e30582d50701 0x155216ac4df0ac9))) (q (q (w 0xbdc1f942ff864a 0x155423e82e70d1a 0xc842ab8483064a 0x15443ef4305809a) (w 0x11340b9824e8833 0x120c0db84190cb2 0x4042ca44398312 0x98416981628203)) (q (w 0xc9424184190872 0x181c08183870202 0x135c3a081af06f2 0x47a080c1890906) (w 0x13418281010642 0x47e1e486068203 0x40609b81010315 0xc1619f83450add)))) (q (q (q (w 0x17c2080c32b0201 0xe1e149833f863e 0x1d041bc83e70d6d 0xe1e1c385ff0906) (w 0xcfc1f582290ba9 0x17c21e4c4830bfe 0xfdc1f8847d0652 0x47c1e483f78312)) (q (w 0xf2437d83f68793 0x4041c38559023e 0x40602681370316 0x38a08fc32b05fd) (w 0xfc13a85d908ca 0xae417084e30226 0x102c1f381db045a 0x12d409b884109ce))) (q (q (w 0x81c10482050316 0x180a071c20703d2 0x9b42ff41db896e 0x38c42f818a845b) (w 0x9d61a0860081c7 0x62c25a80d901c5 0x38e103811881b3 0x396072813902d5)) (q (w 0xfec27b84a90db1 0xae6174839c8233 0xb860058009093d 0xb821a0c0091111) (w 0xb821c3c34d06b6 0x60406b42d785ae 0x606316877281af 0xf262ad839d9066))))) (q (q (q (q (w 0xda21fbc19b0e35 0x1bbc31d851d0592 0x121c1d2841f07f6 0xe2c13e82308593) (w 0x20cc1b682c90686 0x8c61fd8487074a 0x8c213ec0550121 0x9144344231883e)) (q (w 0xd0e12887228593 0x8c6118862d0dc1 0x13205ac35d0169 0x9643ff436989b2) (w 0xffc21183ac8717 0x1ee03d804c87ff 0x132036c06d0099 0x18b4363418d831a))) (q (q (w 0x1cc125440b9066 0x189401e85f68497 0x3d607a804c8833 0x1320d3c1a70099) (w 0x6bc02641ab8356 0x6a60d4804c835f 0x1320f0c1e10099 0x694026407580ea)) (q (w 0x1fe0c9807e834b 0x132030c0610099 0x1c4026406980d2 0x1f603e804c80e3) (w 0x132211c4770099 0x11ec026443988fa 0x3ee07d804c887f 0x1320c4c1890099)))) (q (q (q (w 0x64c08340fd81fa 0x6860d0804c820f 0x1320f7c1ef0099 0x1af4026444f8c86) (w 0x11de372804c88cb 0x1320eec1dd0099 0x1434026447b8e4e 0x53e0a7804c88fb)) (q (w 0x13224fc6d30099 0x1d0402644b78daa 0x1366276804c89af 0x132271c7770099) (w 0x19dc02644ed8c6e 0x14363b0804c89f7 0x132289c5510099 0x206c02641f583ea))) (q (q (w 0x147e36e804c8a2f 0x132290c7b10099 0xbc402645258f26 0x14de319804c85e3) (w 0x132087c10f0099 0x64c042453b8f1a 0xe0c98002810b 0x132149c2930099)) (q (w 0xabc02640eb81d6 0xf6e1ed804c855f 0x1322a6c6950099 0x168402643f387e6) (w 0x1660c980588aa3 0x1322b0c83b0099 0x134c02645699086 0x15e641c804c89a7))))))) (q (q (q (q (q (q (w 0x132216c42d0099 0xfc402645919062 0x164e394804c87e3 0x4121b0c3610099) (w 0x98c02641058326 0x9ce139804c84c7 0x1321d7c3af0099 0xe4402642cf859e)) (q (w 0xfae1f5804c8723 0xc0a081c1030099 0xbdc02643038326 0x196032804c85ef) (w 0x1320c9c1930515 0x136c0264115822a 0x136e270804c8517 0x13226fc4df0099))) (q (q (w 0x105c02644dd89ba 0xb5616a804c882f 0x13219cc3390099 0x7ec026425b84b6) (w 0xbe617c804c83f7 0x132214c4290099 0x103c026448f891e 0x1363b3804c881f)) (q (w 0x4e61758139046d 0x17bc19488130aad 0x1656218813689c3 0x23c04980630345) (w 0x84434e85ff09c2 0xf418f85808347 0xf7c08981e28b2f 0x107c186864083c7)))) (q (q (q (w 0xb4416b430d873a 0xd1427986c685a3 0xb3c125885885af 0x2162125c2e7047a) (w 0x1a34125828900c6 0xb9c11e82cf076e 0x6f41e4864c8497 0x1f2c0ea8309026e)) (q (w 0xb9c11e82cf102a 0xedc266836700c6 0x13ce0de85648793 0x8f416787e90792) (w 0xf261db806305ce 0xf242d0c1bd0a8d 0xb3c1db80b500c6 0x16821dbc2e7047a))) (q (q (w 0x4dc0b5835502aa 0x7ee173868d03f6 0xf263e2870505a1 0x146c0aa84f30a49) (w 0x146e05282e70d1a 0x156c38881e70ee5 0x115c0ea81bd0c9a 0x5543ec852504a2)) (q (w 0x4dc218816b0792 0xb9c34684830f96 0x7ee28d81fb0612 0x7ee0fd83b703ed) (w 0xebc0fb81bb0495 0x6ec16743b783f6 0x7ec12582e7047a 0x12c21d84bc8497))))) (q (q (q (q (w 0xe641cd828301c2 0xb7c07082b28097 0x4ec023804b05ba 0xcec00880170146) (w 0x1422a80ab06ee 0x5543ec8245105a 0x94c34683ef06aa 0xedc0fd82e70906)) (q (w 0xb9c34682bb0496 0x18c11a4047876e 0xd440fb404b82aa 0x62c2e740a3808e) (w 0xb9c17282e081c3 0x4ee02383510692 0x8d411983e704f1 0xb741888009000a))) (q (q (w 0xd241a880a30276 0xfc1a14047808e 0x14ac27c86410ee2 0x18ec28e85230586) (w 0x121c1df872d0dc2 0x18a2051c5fb07f6 0x2942f8413b8712 0xc14118413b8276)) (q (w 0x17dc2fd84170d36 0x119418482110ba6 0x1a220fbc5f3007e 0x4cc07d851504c2) (w 0x10a40fb818307ce 0x29405041f7807e 0x182a0fdc30904da 0x17f430b858d07de)))) (q (q (q (w 0x15ec1f780a08497 0x6d2050c0a50b82 0xbf415484a708d2 0x1f9410d8353084e) (w 0x11d4173848303d2 0x17fc2e285850be2 0x96a050c24b0142 0x185c184880d09e6)) (q (w 0x2840fd858d0ba2 0xdf424184968143 0x185c2e8858d03f7 0x1912125c2f30702) (w 0xde40bd8225037a 0x17fc0f4848309c6 0x284125831f014a 0x5040c781b4844b))) (q (q (w 0x17141be81648497 0xbcc112857b0456 0x5640fe82030142 0x118c0d540a183f2) (w 0x75424c415988a6 0xfa4451876a83fb 0x10141f083b4844b 0x1384314423f847e)) (q (w 0x9b60d185c284a7 0xace1f081290505 0x6240fc83ed0f3d 0x1d1408481b70362) (w 0xfec20f8487042a 0x6060c0882485cb 0x1e82188c43907e1 0x30c11a433b80de)))))) (q (q (q (q (q (w 0x1fd40ef827b04ba 0x11340db40c38486 0x9ec1eb80c304d6 0x11bc23082430506) (w 0x30e3fa81df05ce 0xd021a1c2a306c9 0x192413f82a5056a 0x11ac121847907ca)) (q (w 0x30c3fa81df05d2 0x1b8c3b282e08187 0x163c12184c306a2 0xccc3fa8167005e) (w 0xd0a152c4790186 0xc5413d8387065e 0xad601782610716 0xb8c04980490261))) (q (q (w 0x9fc1e982a3004e 0xbc1f284090856 0x1fd40b382a5056a 0xcec2c784790666) (w 0x8d2024c2430186 0xa961418279005e 0x87a15ac1bb0a21 0x11e419982a505ba)) (q (w 0x9fc13080c30fea 0x90c017804907c2 0xa9601f827e843f 0x1241f0821f046a) (w 0x11e43fa80c30666 0x100c12440498486 0x27a061c365112a 0xb7402487470642)))) (q (q (q (w 0xb4c061832f062a 0x90c13c82a305ba 0x12041e7421f87c2 0xba419887a10766) (w 0x9ac44c83d506ca 0x11e4184803d07a6 0x1fa124c389043e 0x6404f832f099a)) (q (w 0x8fc3d0840306ca 0x117c230886d076a 0xf84024824308f2 0x1d340f840198712) (w 0x12412181bb0a9e 0x661248019037a 0x27e00c80490e8d 0x215c12184b90531))) (q (q (w 0x8d40de800b04ee 0x15b426183510072 0x87c0248243013e 0x27c0238746813f) (w 0xd9200cc0490032 0x11ac018823f0ada 0x64c18187a11006 0x12412184790032)) (q (w 0xbac222807e8033 0x6417e80ab08d6 0xf84024824308f2 0xc43f580088033) (w 0xba411b823f013f 0xbf437584af08d6 0x641f0824308f2 0x8dc16981ea8327))))) (q (q (q (q (w 0x21520f5c2eb0682 0x1240f587a100ce 0x64c1ae834f013e 0x7ae12183e10032) (w 0xd3c0f580390565 0x6612180190326 0xd0404f8591051d 0x1b243d082b908d6)) (q (w 0xe441f0847900f6 0x30a0c9c2430032 0x8dc13c82cf05ba 0xf8411a8289051e) (w 0x64c12180190722 0x27c16c80248187 0x164423584ec813f 0x90c04f80c28327))) (q (q (w 0x27e1f080190326 0x64c22f846d0cb5 0x90c00c839107c2 0x30c39b827e8187) (w 0x27c14a845f08da 0xf8400c83910326 0x3f412b409f8486 0x661f08019013e)) (q (w 0x27e17582e90681 0x6c2061c0690355 0x8408541938206 0xdc41ba82848043) (w 0x112c2ce817883d7 0x1642aa4179883e 0xbe4227405780ae 0x9bc388405980ea)))) (q (q (q (w 0x944383812683e3 0x154c2ae8753063e 0x4b408481110226 0x6ec07a817d099e) (w 0x216a0bec3e70ab6 0x16c26d855d083e 0xf6c37b405b8ac6 0xda41d480f50aa6)) (q (w 0x108c24f857908ee 0x135c0c485990faa 0x13c248421f8906 0x120c1d484710396) (w 0x9c438341cb85de 0x52c0998141080e 0x15e407e83e3038a 0x6d43ea84b70396))) (q (q (w 0x87c24184d70312 0x14020e5c54f0376 0x9441e282378982 0x15840e883470632) (w 0x6ec26d81090906 0x8dc0be423f85de 0x7340ee8547068e 0x7240a080f5034a)) (q (w 0x156c1d2823f0a3e 0x72c21c843f0aaa 0x16643ea855d05de 0x120c26b8189036a) (w 0x153c0dd821f0aca 0x52c079814082fb 0x201c2ac40f3838a 0x11ec00d832507ce)))))))))) (q (q (q (q (w 0x155407d80f3034a 0x135c0be855301d6 0x6242418599036a 0x1552079c54f0376) (w 0x72e075817d863e 0x444096814b0361 0xc7c2aa82f703bb 0x15e417880fd07c6)) (q (w 0xf9c09642378376 0x68408881b10296 0x6ec18f855505ee 0x6862a780f30aae) (w 0x152439e833d0099 0xf42b2814f0416 0x155421c818908fa 0x1362a781bb063e))) (q (q (w 0x5042a981c70a41 0x1340d886970222 0x68425b847d08c2 0x155421c81cb039a) (w 0x3cc2ab8189063e 0xb3a0d0c54f0376 0xcf429684f70e4a 0x82c2a4873d0df2)) (q (w 0x4442a381b103a2 0x3d417b807b0e12 0x11dc0d483eb01de 0xf421c85650342) (w 0x156c1d2831f0aaa 0x3cc2ab81cb046e 0x6ec0c487d50aba 0x16642a940f38a9e)))) (q (q (q (w 0xf40868127024a 0x6ec0758189093e 0xfe40b7850a8343 0xee409981090746) (w 0x6c00881f50776 0x157407e843f0ac6 0x54a008c18902da 0x71411f81410746)) (q (w 0x87c0da84d70aca 0x10fc03280110102 0x120c2ae80fd0af2 0x6240b6831f024e) (w 0x153c2aa80f30376 0x14ac02d401187ca 0x7441a3849b0a3a 0x49c10f856507f6))) (w 0x1584008855b063e 0x3cc2b1854f0376 0x118aaa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,954848893111279669),(2,119860593524869),(4,119860593524871),(5,119860593524883),(6,702641815212294172),(8,7822284261954189049880),(10,13221699717),(12,16175112405),(14,548888),(16,3911029531088892821543),(18,127557309071495),(20,5755942653981862035484),(29,10738671761),(30,16980287575),(33,386578382959305066761281567924922548912145),(34,130302598054029),(35,15101255893),(36,15369674905),(37,8117526768564508467334),(38,519992851986542082328126521368),(39,609140252142318315476731732115),(41,118207835963539),(43,954848893110493205),(44,990909028896022580),(48,84122639949876),(52,117107988783156),(54,86321931657268),(56,84122639835188),(58,117108257234996),(59,117661972496408),(60,1098995421160906885),(61,117108525670452),(62,117107988668468),(63,5756068780064155664437),(65,702640713217089569),(66,954848892909838389),(67,8560316187477793742984),(70,87971199090833),(74,959354692097482888),(77,945843343459516563),(78,120407060545683),(79,117112150016204),(80,68176163889199),(81,594275297570688800438010740820),(82,16980385985),(85,120960574849172),(90,117111746961555),(93,8264852992934283845665),(94,711654512695975969),(97,9002970472558433034292),(100,127558450077903),(101,87421443276945),(104,132506252222623),(106,9335178530961013309619),(107,1153027620096680081),(108,16980123760),(112,16107044928),(113,127006546477231),(114,8855477605101806321777),(115,1315079681447600132),(116,262470492037476332793191841836),(117,14295277620),(118,118208238657671),(121,132504037294104),(122,11611185204),(125,11074052148),(126,15369281588),(128,12952928308),(129,125907034955828),(130,139098422173749),(131,1026915284114505781),(133,3910970977696532979718),(135,1008923427472613428),(138,1031441424602669108),(139,1139516821281710215),(140,15385147569556372815908),(141,1892542),(142,876630),(143,14228324449),(144,91820295135380),(145,125908511531156),(146,14429765779),(147,14362001473),(148,132505782591621),(154,1751958533056086060),(155,15101075568),(156,127007888924804),(157,1139528367697567828),(158,16980598956),(159,14094924879185780260967),(160,12483674284),(162,13578406981846893895725),(165,12819341489),(166,16846086342),(167,623995531359238160629116338228),(168,126458200227942),(170,120960574496901),(172,135800693096500),(173,14094969864054763257903),(174,277330608654923736974124138512),(175,1612345298024652847),(177,9076807008792956420254),(178,14899929278),(179,131951194325124),(180,131957436039345),(181,80273342496881),(185,123160269267102),(188,115465624749957575640670291),(190,116558433804312),(192,4612194981816908103740),(194,123709488226502),(195,210021150670958),(196,1466420),(197,16107708528),(198,12013690932),(201,125907034751028),(206,13134568224772871069717),(207,309519165776233357734404456468),(208,9335011871931712938008),(209,963876433397809238),(210,103365100077108),(211,1098981675118133300),(212,1098981675118002228),(213,1098976176620339252),(214,129757741752484),(215,16510337076),(216,1556646),(220,210015110283326),(235,633901773896676373163666931885),(236,106115557081245),(237,139103657705574),(238,127556033740935),(239,116008745582729),(240,106115557072948),(241,1108017465232474286),(242,118210453455007),(243,3121511),(244,139101174472878),(245,15053020597939398524959),(246,9445818460808271995045),(247,139100905906228),(248,4501514517374651056198),(249,9076798001589674623108),(251,4624921767929663142085447440302132),(253,123709488111775),(254,14020088513048594522141),(261,12819202207),(262,1433759),(266,13245325257006199382081),(269,135254628819103),(271,1139528913425694744),(273,33551491928950896100589612),(274,596757224676839743213832044608),(276,16174817415),(277,117661972824128),(278,139103255052384),(279,14429528199),(280,2535581006945672002919285763260482),(281,108311694327940),(282,109411205955716),(284,1892505),(285,106115557081140),(288,1013422629388877957),(293,135252682326188),(294,8265100695865148883040),(295,1026937276964839556),(297,117661972832342),(301,1135024766794563636),(305,604168542015505107841442095156),(307,869299742584144005),(309,1035945575865442438),(310,963854439339966528),(313,134154848575540),(314,139103523487844),(318,10268770325),(325,1013430326977044532),(326,1108003720129036441),(329,117110941622324),(331,227056735281246),(335,1842030525603495980),(336,2150170653798176453410861072367660),(338,127556637982873),(339,4612194981816908087344),(342,1135037413527888044),(343,125904350126132),(346,689125516221259806),(349,118207298977924),(350,125908847075492),(351,5192920853160968408155732638793927),(352,16040779983),(354,14430150809),(356,70126184003809825900249221),(360,131956496613585),(362,138546787024920),(363,37782510954689810357551133),(365,8523422700980581638276),(370,9076361096347840716865),(374,9298113844446847803421),(376,15369142324),(379,959348643239198744),(380,116011362844724),(383,116558433886232),(386,954848891298914397),(387,3383679),(390,108203473050491128044511292),(392,959372835448791092),(394,14899929286),(397,15101255887),(412,7895895596213285339188),(415,123159530176599),(425,1139532216055480416),(426,123709353599109),(428,34155954888307702462160927),(432,9445872508950931685428),(436,1098981675117879348),(437,117658348167263),(438,1720442134777831503),(444,135252883652780),(445,1085495067840979080),(447,995412629462950021),(448,138552828133500),(449,1108003719927685279),(451,1139542661952872654),(453,968387732492722311),(456,117111142899764),(457,633898146602654646519524098222),(458,106389641527148872808505361),(459,135255031505111),(462,4612194981816908365884),(463,122609909473438),(464,76171182117838041323208837),(468,15436906723),(469,131949717749847),(471,120960574447668),(472,13134644792563807584292),(473,896314743211597958),(476,1062977070777794724),(478,1892567),(485,130857387704535),(488,15973802199),(492,131956899356846),(500,119861197504711),(501,117110606028852),(505,135256305991732),(506,25637642334),(507,114852565098909482709590053),(510,132506252222617),(511,111234309995293603084910637),(517,37783101291041914310008861),(519,1013427027905290292),(524,68176902283348),(525,1135037413527748780),(528,5756073283106241740816),(529,16980549684),(530,1720442134777806927),(534,783716505653289012),(535,131407076245678),(538,1135039062862471301),(539,15100780697),(540,16443416628),(543,16443547700),(548,210013029621791),(551,990909030103982132),(552,1878068121400131634),(571,134153036398644),(574,1098976177224319028),(578,1157564208629153856),(583,125907034644532),(590,3481969),(591,139100905914420),(593,5756068766864311230488),(594,1153060608667254972),(596,3416445),(597,1107991623152009382),(603,1108019661637845044),(607,138552693424252),(609,125909182669013),(610,1860053722890649650),(611,3547421),(612,3547423),(614,14899929235),(616,1044961019443609733),(617,869290396601188404),(618,1139531666433941652),(619,16510214196),(620,134698496589876),(621,14429765684),(622,1107994920008982580),(623,138548733771828),(624,1013427578131193942),(625,14429962292),(626,1157531218247622792),(627,132504104681649),(628,14363033625),(629,117661972529180),(631,12751806599),(635,3416421),(636,3449189),(637,9445872513898734166068),(638,1085493419378843801),(639,309521886228302928163606331430),(641,3449191),(642,3481959),(646,968358592548855860),(647,10738671749),(649,689132665597231156),(651,959364588171894836),(652,864771401797632064),(658,118211795263540),(660,4501514520123564343376),(661,3383655),(667,135802303709236),(669,87971199082548),(671,657604719426961424),(677,125359158239381),(678,139098758258740),(680,125907034505268),(681,684627416702812184),(688,5608481308422950846488),(692,1892404),(700,15369470004),(702,14899929301),(703,711649014467035166),(713,15503704116),(714,16175079617),(715,139098824826910),(716,14429864071),(717,4169428086951623770150),(719,117108257218696),(731,123705729687700),(734,127554490237063),(742,1153054010858799257),(746,1008886589873487968),(750,127558852821190),(753,1040455223410417817),(755,132505111412872),(757,12953534641),(764,623995533130310267332200071364),(788,15034138836),(790,3137917),(791,4612109403525766094877),(792,127006345150630),(798,123705729687688),(799,106113543643272),(800,1612349146651205702),(802,869283245211238424),(803,128105990357056),(805,14430027942),(808,15503909074),(809,210015110414430),(812,14899929223),(819,4612194981816908103728),(824,118210855846020),(829,1556615),(830,12953313415),(831,16510337171),(834,139102516387987),(838,14430126215),(839,9076807008793224528027),(847,725165861937872960),(849,1153060605445120093),(851,14899929254),(853,1157560357117903009),(857,140752589430941),(863,14429864102),(864,1085495066498482312),(867,1711436584387518493),(871,208915598770236),(880,1711436585461653596),(883,869283249036984348),(884,75566940623003356736667826),(886,117108659953811),(887,14020088513050473963612),(888,15503909077),(889,10268868641),(890,7084252354570109820981),(892,1720443782971269151),(897,1607853794636169276),(899,14430027923),(901,4612194981816907989030),(902,91819959591047),(904,1612350795918647366),(906,1657386792527913008),(908,8855301951524279926928),(909,14020088513050473963580),(911,1612398074918641702),(917,123708011389076),(918,1080990368634101844),(924,15503605895),(925,864796144500588702),(926,4612100397426224365599),(930,1612349146651205670),(933,1359935),(935,9482639885309171630216),(936,37782141889192951520952351),(937,1612345298226036774),(939,135254360342599),(940,1720443782971244575),(941,123705595469972),(950,1657454962584436816),(952,13134644792563942072388),(953,1711436585461653564),(954,711647912471830561),(957,1044961019443912840),(960,210014103388219),(961,1728702),(965,14899929298),(967,8301994206003068993669),(973,981897982155882520),(983,10738671751),(986,120960574529669),(987,4612122919272450531357),(988,12953264273),(989,1044962122311327879),(991,87421443252359),(992,1720437186975481918),(996,135254360367302),(997,125908847091925),(998,127555161342105),(1001,1603340847884836900),(1002,1892530),(1004,1098999269653364869),(1005,1153054010859307228),(1007,1253524),(1010,135254360342735),(1011,1724939137335443526),(1012,139102651064525),(1022,1004416529646256264),(1024,135254830178519),(1027,1085495068646211720),(1029,1008928926910234782),(1030,15100797081),(1032,1310873),(1033,15101075609),(1042,1720443784716410942),(1043,117108727029907),(1044,18777495598733614405249227525909217297),(1047,1724939137335214118),(1049,1720443784716410974),(1051,16174760113),(1056,12953575596),(1060,15503704242),(1074,8265145769249046364316),(1078,1112516666678870180),(1079,9445818463007429730480),(1083,9445872510600199495868),(1088,1860048775423967270),(1089,14093821435702678134815),(1095,1859774),(1102,139102919499972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691013,get4 s2691013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x157410f82e50ac9 0x44178855b0ad2 0xc7c09384830b32 0x3cc2b181890aaa) (w 0x12da008c54f0376 0x1404186401b8906 0x156c0d580ef0232 0x10e40d481cd05e2)) (q (w 0x4e4026405b8312 0x155c02d855d0b26 0x7340d085650036 0x3cc2b181890352) (w 0x6ec00880eb0872 0x18b437c401b8a9e 0x854186404d8ee6 0xf942de405b83a2))) (q (q (w 0x157402d855b01fa 0x155c01e85650ad2 0x1ec08885990a8e 0x158c008801b05ee) (w 0x153c0dd818901e6 0xf409185568023 0x16e08f85588037 0x6e00d8065814a)) (q (w 0xd7c01e87cb0aad 0x1ee0528559023e 0x1e6c08287e50aad 0x1174233848d06b6) (w 0x104423984a1094a 0x1f941c340818006 0x120c17387cb01d7 0x20425a803d0aae)))) (q (q (q (w 0x40c00d807b0006 0x6e10381e91082 0x155c173848301d5 0x4242cd407b807a) (w 0x8cc37881250aba 0xb9c34682fd0fb2 0x11d401e855700f6 0x364218856306de)) (q (w 0x1942ad80a50ab2 0x8242a481f90036 0x1960c483108037 0x1c6c03286b30945) (w 0x1d6429684a9026e 0x21040fc80470aae 0x156c24382090a92 0x99a03dc01b0aca))) (q (q (w 0x20609285530072 0x44c18c871f0ab9 0xb9c34680810212 0x156c19085570906) (w 0xdbc0dc852f0a06 0x8242a4807b0ab2 0x1ee00d856503f2 0x15741d1848103c5)) (q (w 0x1940cd87d3075a 0x12e409b83fb0e36 0x156c24383210ab2 0x14b427b84a90aca) (w 0xf12032c5650eb2 0x140c04081090eae 0x15641b781b90a5e 0xb9c24180470d1a))))) (q (q (q (q (w 0x81c42080650aae 0x6c2b2807b03f2 0x15741d282090a92 0x155c17386510ab6) (w 0x81c0fc807b00ca 0x6c10485491082 0x1ee00c83d880cb 0x139c20383e30725)) (q (w 0xcf424a40818972 0x3e40d682bd07f2 0x158c412852d0952 0x1ec2ae84870102) (w 0x210400d856500ca 0x2060fc8207040a 0x14d40d682cd0ed9 0x14c424e84bb01ae))) (q (q (w 0x15942ac836f0372 0x3e42ae8563083e 0x15641b787b70a8e 0x151c0ec80190aca) (w 0x2042ac836f0f6e 0x7e4032810300f6 0x8242a48841040e 0xbfc032c01b0aca)) (q (w 0x2061cb879a80f7 0x55c06483b90556 0x120c2f580f907ca 0x324209808081af) (w 0x151c0ec83e501ae 0x2062b284830c5e 0x133432c84350aa5 0x1dc2ca808106ce)))) (q (q (q (w 0x40c03d85590aaa 0x2104102820703f2 0xf4203dc0650036 0x2094256855d083a) (w 0x66c1d84081890e 0x12a4370871b05ea 0x121c040852d09ee 0x202064c31f0aae)) (q (w 0xd1c377851d060e 0x3d42cc84d30ac2 0x158c0648189090e 0x155418f85570b2a) (w 0x19403d805b0ab6 0x81c420801b0aca 0x16e008801b83f2 0x15da032c33d0e79))) (q (q (w 0xd8a03dc30505da 0x94a040c2870522 0x3260d18389021e 0x9ea06bc0710121) (w 0xdc06b40eb8252 0x59c25c85cc806f 0x175206bc0df0a76 0x3e601b80d70a76)) (q (w 0x1a3a082c21d09c5 0x334082853705de 0x1754030850d01f2 0xde064803701ae) (w 0x183406bc10309c5 0x20cc29684a90dc2 0xd1c130831506ce 0x39430740f98dce)))))) (q (q (q (q (q (w 0x4003843101f2 0xa041f0824e800f 0x58c15b802f0716 0xc540b986150002) (w 0x17c406680070906 0x1c01384da800f 0x5cc43284fa800f 0x138a013c315029a)) (q (w 0x137c13080270442 0x334108869f000e 0x3b414980c9006e 0x1eba003c0370192) (w 0xdc003802781be 0x1840c681aa800f 0xc940fb85f4805f 0xe24087855105b6))) (q (q (w 0x9ca01bc03f00e2 0xdc3ef40e58846 0x1c06480e509be 0x1c190833f000f) (w 0x144a01bc72b021e 0xdc003831f004e 0x32618f8006804f 0x1ec08084310145)) (q (w 0x17cc03680270be2 0x32409d84df091e 0xdc03a80070612 0x9e0c48738800f) (w 0x1d406485130bea 0x7f2003c007006e 0xdbc16b4037890e 0x28e037875a80f7)))) (q (q (q (w 0x120c2cf86710f91 0x3960e187808193 0x3e606080b70a71 0x40e2ea80c50019) (w 0x41606280bf0acd 0x18400680b70afd 0x3e4275400d80e2 0x1c3404984db0056)) (q (w 0x2cc3798075001a 0xae05987ae801b 0x144c15d831f0671 0xac2db807100c2) (w 0x114c23e400d801a 0x13bc011820b036e 0x1b404740238312 0x2ea006c0b3001a))) (q (q (w 0x3042b9402b8eea 0x135c21680830a8a 0x22c019801302b2 0xce00680b300e2) (w 0xbe4011809b0ba9 0x151205dc06d0116 0x2ec2b980c10196 0x3410880b30066)) (q (w 0x3e63df81028197 0x3042a280cb00c2 0x2cc2c280bb0ae6 0x2ee019800d0422) (w 0x18408280f90105 0x20e019800d00da 0x20c06380c50841 0x26c29f40c18176))))) (q (q (q (q (w 0x304046802b0046 0x31c041808b05f2 0x3410880b30176 0x1b404640238066) (w 0x2dc05f802b0ae6 0x2cc0068023015a 0x8e0df8010801b 0x21da006c00d0422)) (q (w 0x1062015c3851016 0xb741684033863e 0xa618f802880db 0x98a041c1890955) (w 0x144027408b839e 0x1460038058809f 0x6fc0de81010a31 0xf9c152855302d6))) (q (q (w 0x16611a81670466 0x2362e380490b81 0x46a04dc1110a31 0x49402c40b78412) (w 0x2ea009c0130177 0x6ec2e840bb806a 0x4bc07f82ba817f 0xfc09740c1824a)) (q (w 0x18c407b8840818b 0x44432540c7825e 0xb2207bc2610197 0xfc2f340018002) (w 0x40e01a878e81f3 0x4162b2803d0aa9 0x43e049802d00b1 0x16208cc0ff0259)))) (q (q (q (w 0x23c28780ed00be 0x6ec136412381a6 0x324117824c8253 0x1f941a987d90602) (w 0xb9c23a80a50906 0xb0423583ca8193 0x11fc056865102c6 0xe442ea413984be)) (q (w 0xbec029413b8a4a 0xfa419a833708e2 0x17543e483a90322 0x91411e86f1062e) (w 0x14e173868d0906 0x820a9c37f0f69 0xf0c412815b0402 0x1404284852d0782))) (q (q (w 0x67a010c487083e 0x11420abc197032a 0x20cc0f8852d0616 0x4ea0acc3a5090e) (w 0xb9c34680d700a6 0x17c42e283230bfe 0x131206bc1bd0652 0x4ee295830702f2)) (q (w 0xd9c30781d50739 0x15f432886170ae6 0x171400380c90246 0x12430682e70c2a) (w 0x4fa064c0d70ab2 0x4fe20f852b060e 0x183408483e50181 0xfc20f8711078e))))))) (q (q (q (q (q (q (w 0xde411081d68183 0x5cc22c87830102 0x53418c8163021a 0x48c241864b062a) (w 0xb2c4144081819a 0x116c25383f90866 0xcb40fc80a1036a 0xe1425883f50892)) (q (w 0x18442ed83671016 0x105425040a18c2e 0x119c22c822107d2 0x2843c581651002) (w 0x4341bc81e90286 0x3042828531030e 0x214040825104b2 0xdc30b803f0122))) (q (q (w 0x107c09f851d0a0e 0x19142a281390c1e 0x20442b987b9019a 0x3242f884830246) (w 0x35c2ac80070c2a 0x88422140378b8a 0x10bc0bf82d9081a 0x81c42083e90126)) (q (w 0x59440084cd03be 0x96412f84830f16 0x14c02580aa8103 0x10a025c2610092) (w 0x80c2638307084a 0xd1c31785270a3a 0x12c2f8805d03fa 0x176c06686451016)))) (q (q (q (w 0x121c3dc85450c22 0x10c406c861703aa 0x96400381230ae6 0x2041b3825f0c1e) (w 0x171406b8559006e 0x12e06b85591022 0x1e0c2f881f90c5d 0xc5418c87c906ce)) (q (w 0x1c06c86170096 0x15cc24180370862 0x35c2ac85c50246 0x35c01f8558806f) (w 0x5040c780c68097 0x4bc0bd8175020e 0x14e1ef81130262 0x5641ce819902ad))) (q (q (w 0x444126809080bb 0x17430a83e70d82 0x185c00380530c1e 0x16141b9860d045a) (w 0x18a4024804b0c7e 0x35c2ac80370bfe 0x63c41b40378b8a 0xda025c6bf0262)) (q (w 0x16642ea405d8376 0x1d403880610c52 0x17602e80910312 0x20603880fb0349) (w 0xde2ac81bf006d 0x1ff4189405d80ba 0x2ae08980ba8143 0xde02e803f006d))))) (q (q (q (q (w 0x17608983dd0261 0x2ee0d9814b0259 0x1904329815f0541 0x121c1d28223095a) (w 0x100407883ac8183 0x31e0e984010e06 0x78411d810d0105 0x3361f3886e8193)) (q (w 0x14004800b00b1 0x261ab834b000b 0x33421e8177085d 0x2942e0400b87ce) (w 0x209c081810e819b 0xd402c40d781be 0x3d423b402d805a 0x3c603084b6806b))) (q (q (w 0xd2081c1bd0021 0x159201ac42303de 0xc7c270410f814a 0x3a60b880e88247) (w 0x4e62e380070ab5 0x120a1c2e70519 0xf94268414b869a 0x1cc02c414d8072)) (q (w 0x12a41fb83ac80e7 0x19fc02c415989ee 0x5963f4856482bf 0x59e1f3803f06f5) (w 0xb20b5c1cf0de9 0xf74089804b024a 0x35623480d482db 0x1f2c00283a9009d)))) (q (q (q (w 0xb9c03f87e50fd2 0x1fe105824a809f 0x13a01dc0dd0075 0xb9c26a87d90de2) (w 0x462027c48308ea 0xf34132805902d2 0x44c2ee87bb024a 0x41a08cc483074e)) (q (w 0x572083c1310292 0xdb404c829d0086 0xc1c10180a70152 0x147416b87b7098e) (w 0x1b1c243836f0a4e 0x964075404383aa 0x54c01c82450522 0xc6c1cb800481d7))) (q (q (w 0xee416f80448263 0x91c07f801f0506 0xb200fc3e50072 0x2e403d404580c6) (w 0x5261f2877a80f7 0x9a404883b30255 0x6dc325802d0e32 0x178c01d81250362)) (q (w 0xaa01dc47f0226 0x1a9c12c821d08b6 0x120c32581b1036e 0x23c02f802c8057) (w 0x96407c402d8126 0x4ec28e412b85a6 0x4ee24383a50dc2 0x9441b387e71065)))))) (q (q (q (q (q (w 0x54e20f8319062e 0x242039c06300e5 0x114049406f80de 0x33e06785b7008b) (w 0x1620aec3e50741 0x1620b4c6ed0cfa 0x156a018c0390062 0x9413540198032)) (q (w 0x76c311402584f2 0x5d605285c282e7 0x182a066c0cd0bf9 0x11b439c417582ea) (w 0x1b0409680130f76 0x4e08983dd0306 0x52a063c3a5018d 0x29430e412d86b6))) (q (q (w 0x5d42ff414b8c1a 0x5e606c85c282eb 0x1e4346868500b1 0x33203cc47505ce) (w 0x8b40ba831f007a 0x1c1c04e83e882ff 0x17fc09b85c2813b 0x30606085c6830f)) (q (w 0xda0c7c4e10b85 0x4dc00841958656 0xdec1f44197837a 0x6443e4821b0062) (w 0x47c1f381e50906 0x153c0cb85590ac6 0x6720ccc1bd0376 0x11041d2804307f2)))) (q (q (q (w 0x194c009841d0aba 0x148c161830709f2 0xd1403d80b90a3a 0xf9c2af801d0d8e) (w 0xdbc0dd854f0306 0x65c2ac81990a92 0x4e0de85630032 0x16403380b50139)) (q (w 0x4c2a380eb0d1a 0x47c0de856305ce 0x155c0de81970ab2 0x3642a74013837a) (w 0x6f400985650376 0x140b2811e8027 0x86c1c181530ab2 0x5242ad83a503f6))) (q (q (w 0xc4086807f02f6 0x11bc0c881b10aba 0x794241801b016e 0x4c0de85570206) (w 0x15740ab813a8033 0xe400f80530ab6 0x6c1a3867b02be 0xc081810f0906)) (q (w 0x155c023855500ae 0xe0de85470026 0x227409683e90141 0x102c2b28165009e) (w 0xb9c12286f10aba 0x120c0af803906de 0x153c00d867b0026 0x151c00185590376))))) (q (q (q (q (w 0x6f42ab80190a92 0x6f4001855905fe 0xe940ac80208007 0x14c1fd855d018e) (w 0x2940ae84870ab6 0x642a4855f021e 0x10c4241815f0072 0x40c00d867b0026)) (q (w 0x14a00fc1bd0aae 0x14a2018c3df0232 0x121c1fd8231071a 0x159403c811e809f) (w 0x155c2af801d009e 0x1c544408506809f 0x4bc0b783f90212 0x91c07f814d0772))) (q (q (w 0x1574027855b07ca 0x7c2ac836f0062 0x120c33d815f0072 0x642a481030036) (w 0x155c00984310006 0xc7c0824003837a 0x6f402d811a8027 0x1b3c0f3830c8033)) (q (w 0x642ae801f87f6 0x4c0818559026e 0x1522018c1bd0006 0xd5427b81690042) (w 0x66c0e98547075a 0xc2403b855f03aa 0xfec00c855d074a 0xc0098103026e)))) (q (q (q (w 0x6f42ac8031037a 0xa1c44785f88043 0x130c23c806d004a 0x842ad83e50486) (w 0x1dc09b84310032 0x40c24983090ab2 0x6f4001801300b6 0x1722001c0030642)) (q (w 0x4a4001401987fa 0x960b680028043 0x37c07680ab0125 0x940dd85cf0063) (w 0x62012c0210006 0xc01286210376 0x183c0b686148033 0x6600180210032))) (q (q (w 0xa012c02d0005 0x10c400180310076 0x172200cc0210032 0xc0dd80191026) (w 0x641de860e8033 0x33c2bd40198042 0xa010c00301ae 0x114047402d8472)) (q (w 0x35c2e440318006 0xdc01681510376 0xe600180190612 0x8aa01dc0d30129) (w 0x34c01240458376 0x41c06240258006 0x404880630136 0xdcc1ce85cf07ce)))))))) (q (q (q (q (q (q (q (w 0x1241798021011a 0x10dc0b58039007e 0xc0168321006e 0xc8401b40018376) (w 0xc000802181ae 0xc010803d017e 0xd1413e80428003 0x2cc2c1836b0816)) (q (w 0xec018863f0ae2 0x6ec2e181a3007e 0x18140018089003a 0x8601680010c06) (w 0xe5421984e50d45 0x13c42838111022e 0xc4048829700e6 0x150c166841f0006))) (q (q (w 0x5e431f80db06d6 0x15c40dd85c302ea 0x182c01f806f0062 0xc00086030042) (w 0x860228001805a 0xc1908813006d 0x63c31440218042 0x601080010376)) (q (w 0xa0c11282a90015 0xfc16e83e70256 0x6ec19285c08017 0x400184830286) (w 0xaec33880ca8043 0xfc048805f00d6 0x1714242800a8063 0x42441787c08017)))) (q (q (q (w 0x1c1c09281f904a2 0x24404282bb02be 0x107c2418143007e 0xc01880210032) (w 0x3a201cc0010612 0x1c54244848b058e 0xfe40f881450866 0xa0c15882510c8e)) (q (w 0xe400a80170482 0x24408e8089003a 0xfc04980dd0a7a 0x4c414d839700da) (w 0x13d420f84830b8a 0x642e7813f0a0e 0x400183090042 0x1c540b8829e8073))) (q (q (w 0x70432383f9028a 0x6d410782830562 0x11bc0868015002e 0x1e2c35384cd03e6) (w 0x141c01c836703d6 0x1b414d813f09ea 0x173c18d80090a7a 0x3741cb81310016)) (q (w 0x740dd85d10b8a 0x24c08e802d0112 0x50c01f8091010a 0xc401080190906) (w 0x2b400083090006 0x10427e80c08017 0x2a42e78099012e 0x14ac183813f014e))))) (q (q (q (q (w 0x147429e829b098e 0x7f406e81310a4e 0x17042b585c5068e 0x2c243816b0376) (w 0x50c08e8089003a 0x15404980b30906 0x8400c803f0122 0x418480030062)) (q (w 0xc01f8021056a 0x6d411081ec8017 0x58c08683b306f2 0xf9c095804b0266) (w 0x24c31f84830306 0x15ba00ac03f0122 0x13940154017864a 0x35435584a48033))) (q (q (w 0xcf400c810d03d2 0x17f4219838f07f2 0x102c16684f10a0e 0x17d42a0872d027e) (w 0x24c1b78017064a 0x62c31f87b9017a 0xfc0488085002a 0x401284830286)) (q (w 0x560058003005a 0x18fc00a83250b01 0xc241803f0286 0x601b800b0002) (w 0x400588130005 0xf9443680ba8003 0x15e40c480fd0486 0x63406140038002)))) (q (q (q (w 0x444001400b8002 0x2c0c4811500b2 0xe000843f01fa 0x42ab80070b85) (w 0x5600081a68017 0x6ba00bc0010355 0x40d440198002 0x8600081e0803b)) (q (w 0x182012c0010349 0x4034402b8002 0xc60008070805b 0x39a01cc00100f9) (w 0x4211403b8002 0x10e00084388083 0x622022c001087d 0x422740498002))) (q (q (w 0x13e00084768097 0x53a029c0010475 0x424f40558002 0x16e00084d680af) (w 0xda202fc00109b1 0x428640618002 0x19e000851680c7 0x1532034c001055d)) (q (w 0x41f9406b8002 0x1be000836080db 0xfaa038c001075d 0x425b40738002) (w 0x1e6000808280ef 0x137203dc00109b5 0x416a407d8002 0x20e000825a80ff)))))) (q (q (q (q (q (w 0x103a042c0010201 0x414540898002 0x23e0008512811b 0x64a03ac00100e9) (w 0x407e40938002 0x1e0008006812b 0x3ea013c001004d 0x400640998002)) (q (w 0x1460008050801b 0xba04dc00101e9 0x42bc402f8002 0x2060008080813b) (w 0xd2050c00101e1 0x406440358002 0x60008138814f 0x162054c325006d))) (q (q (w 0x2540228069005e 0x1161088010805f 0x15a034c327006d 0xf940ee40ab80b6) (w 0x27404a8023005e 0xca42e040958422 0x3dc053802f0a9e 0x25404e80030906)) (q (w 0x14c0868092805f 0x25404e80030b82 0x2c18e80368127 0x1a4049802f012a) (w 0x48c11540698126 0xbc04a800300d2 0x98404740038126 0xfc1f38091010e)))) (q (q (q (w 0x18402c402f8006 0x8a034c04300e6 0xbc0114087858a 0x5a017c0870bf6) (w 0x10c01c80178132 0x1640168076810f 0x49a016c0f7010e 0x124016402f805e)) (q (w 0x170c016c4830086 0x17a017c02f0b82 0x1cb40368745042a 0x3dc1de808f0bea) (w 0x12421881b70212 0x8c00185f30906 0xbe017802d0b82 0xbe01781270b85))) (q (q (w 0x244015803100b1 0x502018c0f7007e 0x18c01281c90136 0xae04080590056) (w 0x92017c0a9005d 0x29c03440258132 0x18e024848301ee 0x92034c0070aaa)) (q (w 0x1a2012c0590072 0x9201cc02f032a 0x2a401c402580e6 0xe40ca800a8073) (w 0x162005c02f0422 0x12c038809f04ba 0xbe0b3815501f2 0x2a002c2bf0009))))) (q (q (q (q (w 0xf9c3e6400b8642 0x12e08681770073 0x1742034c03d00fd 0x9d430e4071807a) (w 0x2c01b40738006 0xca402385f28017 0x61400440378006 0x16c036806f00fa)) (q (w 0x120c00584b30082 0x52c01185c68013 0x1804004800b0712 0x26001861b0c3a) (w 0x26004830900e5 0xc30080310ab5 0x4dc2e34047837e 0xc005804700db))) (q (q (w 0xcf439e8586808f 0x1442db81d100ef 0x156c03a80a30aea 0xc7c2f980090002) (w 0x2600180470016 0x2c00481bf00d9 0x44c37440098006 0x1641778125027a)) (q (w 0x120c07b803500c2 0x10600180410092 0xaa016c02d0b81 0x120c00c805b0e76) (w 0x89a00cc00701ee 0x6c25c8183014e 0x2c241801901e6 0x11e194802c8057)))) (q (q (q (w 0x16e0058137037e 0xaa020c0ab0081 0x11c008402b80b6 0x2c068880d0046) (w 0x49c0c340118056 0x4600583890022 0x182200cc80d0031 0x382015c0110062)) (q (w 0x440158563037e 0x7433d808e8023 0x17c01a80570416 0xae10680490702) (w 0x3340bf808300e1 0xd618f83090712 0xab420d839f0fb5 0x2c16e83e7088e))) (q (q (w 0x8401240478006 0x34425c8229008e 0x3e2010c1830016 0x2340448005800a) (w 0xf9c16e82110046 0x1d3c01740478006 0xbe16e8075007e 0x1a4249804701e6)) (q (w 0x2c00881bf0422 0x15c2a5801c808f 0x17c03f84b300de 0x17d200ec003063e) (w 0xe402e81090ea6 0x1d44297816f0a06 0x2418f85810df2 0x3e4128800d0022))))))) (q (q (q (q (q (w 0x2c01f863d05ba 0x201c025801d03a2 0xf9c21b803f09d6 0x12400580110612) (w 0x6fc10880f3008e 0x22401780048013 0xc1f382dd011a 0xc2400580210a9e)) (q (w 0x4400480350926 0xc8c00840058016 0x1c0be4005800a 0x8aa00ec3090456) (w 0x441848005010a 0x1942c540058012 0x12440680510116 0xc7c2fd80430756))) (q (q (w 0x8c00280110016 0x1600280e10422 0x49c00580190089 0x199c10c81808013) (w 0x120c0204011800a 0x4410b82a68033 0x460088213000a 0xea004c1bf0011)) (q (w 0x1d12010c1350996 0x82017c005083e 0x642e8400f801e 0x29425f40198012) (w 0x2c00c800700c6 0xc4194854e8033 0x2010c009005a 0xb6001800b006e)))) (q (q (q (w 0x1f4c0ad80e5001d 0x13dc28385310ee2 0x14042958505028e 0x107c27f802f0e16) (w 0x3e00283fb090e 0x3c2ae83290be9 0x1ec0848113005a 0x840038063023a)) (q (w 0x209200cc0190012 0x181400781090e96 0x640ba8601000a 0xc00580090712) (w 0x3bc0e68014801f 0x13dc25487d30ee6 0x18041fd800f0a5a 0x10c1c48175000a))) (q (q (w 0x24024800b031e 0x13a007c0030032 0x120402980790136 0x3c30180e30226) (w 0x2c0c780430092 0x2600480190b86 0xffc0b080970215 0x13dc24e80b1015e)) (q (w 0x166c12a830f0992 0xd64299852d0a62 0x165c1b9888303fe 0xf403580290056) (w 0xcc18f807f0026 0x1cc1d28005083e 0x6fc0048309001a 0x36004800b006a))))) (q (q (q (w 0x3e00480350015 0x284047801700b1 0x3c1088023004e 0x340b980490902) (w 0x2418f830900be 0x22c03b8050801b 0xc7c2f98043019e 0x8c005800d0012)) (q (w 0x3e00180490422 0x15402688490b11 0x1d406780a30116 0x2418f80050086) (w 0x844011800b0926 0x3400780110092 0x4c3ea81508027 0xc24024800f0022))) (q (q (w 0x2007c00d0012 0xc00780090646 0x15409081b08003 0x153c03a80a300ce) (w 0x92001c0490086 0x1c00d81cd0cf6 0x2c00684930006 0x21242ae4011801e)) (q (w 0x1c00d8011003e 0x3424980090006 0x4024800f0016 0x60048323000a) (w 0x3c00084e90039 0x90612 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h60 h63 h64 h75 h81 h84 h91 h100 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u58 := (R u60 (R u44 (R u28 Z3068 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2691013 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z1569 63),Z2771,Z4125⟩,⟨Z507,(R (R u100 Z1869 100) u108 108),(R u121 (R u91 Z3040 91) 121),Z507⟩,⟨Z926,(R Z2166 u108 108),Z3786,Z926⟩,⟨(R u84 Z1225 84),Z2421,Z3970,(R u84 Z1225 84)⟩⟩,⟨⟨(R u1 Z104 1),Z1642,Z2812,Z4150⟩,⟨Z660,(R u101 Z1932 101),Z3206,Z660⟩,⟨(R u84 Z1018 84),(R u60 (R u44 Z2229 44) 60),Z3875,(R u84 Z1018 84)⟩,⟨Z1331,(R Z2487 u108 108),Z4009,Z1331⟩⟩,⟨⟨Z261,(R u100 Z1751 100),Z2908,Z261⟩,⟨Z791,(R u101 Z1998 101),Z3331,Z791⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2342,Z3907,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1447,(R (R Z2615 u52 52) u59 59),Z4068,Z1447⟩⟩,⟨⟨Z488,(R u100 Z1800 100),(R u121 Z2937 121),Z488⟩,⟨Z824,(R u100 Z2056 100),Z3645,Z824⟩,⟨(R u21 Z1141 21),Z2375,Z3935,(R u21 Z1141 21)⟩,⟨Z1537,(R u100 Z2685 100),Z4090,Z1537⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1585 91),Z2793,Z4129⟩,⟨Z565,(R u101 Z1890 101),(R u63 (R u57 Z3117 57) 63),Z565⟩,⟨Z936,Z2170,Z3827,Z936⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2435,Z3974,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R Z139 u75 75),(R Z1655 u92 92),Z2839,(R Z139 u75 75)⟩,⟨Z697,(R u101 Z1937 101),Z3210,Z697⟩,⟨(R u84 Z1031 84),(R u60 (R u44 Z2239 44) 60),Z3880,(R u84 Z1031 84)⟩,⟨(R Z1337 u92 92),(R Z2537 u81 81),Z4037,(R Z1337 u92 92)⟩⟩,⟨⟨Z399,Z1755,(R u57 Z2923 57),Z399⟩,⟨Z807,Z2025,Z3467,Z807⟩,⟨(R u85 Z1103 85),Z2356,Z3919,(R u85 Z1103 85)⟩,⟨(R u85 Z1487 85),Z2630,Z4072,(R u85 Z1487 85)⟩⟩,⟨⟨Z495,Z1811,(R u121 Z2941 121),Z495⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2096 121),Z3668,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1159 85),(R u63 Z2385 63),Z3944,(R u85 Z1159 85)⟩,⟨Z1541,(R u37 (R u21 Z2710 21) 37),Z4096,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1606,Z2797,Z4135⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u101 Z1895 101),(R Z3155 u127 127),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,⟨(R u91 (R u84 Z970 84) 91),Z2213,Z3833,(R u91 (R u84 Z970 84) 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2465,Z3987,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u37 (R u1 Z1672 1) 37),Z2859,(R u100 (R u84 Z177 84) 100)⟩,⟨Z749,Z1957,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z749⟩,⟨(R (R u84 Z1040 84) u92 92),(R u101 Z2310 101),Z3884,(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R Z2567 u52 52) u58 58),Z4042,(R (R u91 (R Z1388 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u65 Z441 65),Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z441 65)⟩,⟨Z813,(R u100 Z2042 100),Z3521,Z813⟩,⟨(R u85 Z1109 85),Z2366,Z3926,(R u85 Z1109 85)⟩,⟨Z1516,Z2645,Z4077,Z1516⟩⟩,⟨⟨Z499,(R u100 Z1848 100),(R u121 Z2945 121),Z499⟩,⟨Z901,(R u121 Z2109 121),Z3758,Z901⟩,⟨Z1192,(R u63 Z2398 63),Z3951,Z1192⟩,⟨Z1545,(R u101 (R u85 Z2736 85) 101),Z4115,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u28 Z1617 28),Z2803,Z4142⟩,⟨Z622,(R u101 (R Z1904 u69 69) 101),(R (R Z3181 u58 58) u64 64),Z622⟩,⟨(R u91 Z980 91),(R (R Z2220 u75 75) u108 108),Z3866,(R u91 Z980 91)⟩,⟨Z1294,(R Z2482 u108 108),Z3999,Z1294⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u101 (R u65 Z1704 65) 101),(R (R Z2885 u52 52) u64 64),(R u100 (R u84 Z183 84) 100)⟩,⟨Z781,(R u101 Z1987 101),Z3310,Z781⟩,⟨(R u85 Z1062 85),(R u101 Z2320 101),Z3897,(R u85 Z1062 85)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u92 92),Z2590,Z4046,(R (R u91 (R Z1392 u75 75) 91) u92 92)⟩⟩,⟨⟨Z472,(R u100 Z1796 100),(R u121 Z2933 121),Z472⟩,⟨Z819,(R u100 Z2049 100),Z3615,Z819⟩,⟨Z1129,Z2371,Z3931,Z1129⟩,⟨Z1529,(R u84 Z2677 84),Z4084,Z1529⟩⟩,⟨⟨Z503,(R (R u100 Z1865 100) u108 108),(R u121 Z2980 121),Z503⟩,⟨(R u84 Z922 84),Z2162,Z3778,(R u84 Z922 84)⟩,⟨Z1217,Z2412,Z3964,Z1217⟩,⟨Z1553,Z2753,Z4119,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z1573 63),Z2790,Z4126⟩,⟨Z508,(R (R u100 Z1870 100) u108 108),(R u121 (R u91 Z3041 91) 121),Z508⟩,⟨Z927,(R Z2167 u108 108),Z3787,Z927⟩,⟨(R u84 Z1226 84),Z2426,Z3971,(R u84 Z1226 84)⟩⟩,⟨⟨(R u65 Z117 65),Z1646,(R u63 Z2815 63),Z4152⟩,⟨(R Z665 u69 69),(R u101 Z1933 101),Z3207,(R Z665 u69 69)⟩,⟨(R u84 Z1019 84),(R u60 (R u44 Z2233 44) 60),Z3876,(R u84 Z1019 84)⟩,⟨Z1334,Z2488,Z4013,Z1334⟩⟩,⟨⟨Z262,(R u100 Z1752 100),Z2909,Z262⟩,⟨Z792,Z2011,Z3339,Z792⟩,⟨Z1076,Z2343,Z3908,Z1076⟩,⟨(R u21 Z1449 21),(R (R Z2616 u52 52) u59 59),Z4069,(R u21 Z1449 21)⟩⟩,⟨⟨Z489,(R u100 Z1801 100),(R u121 Z2938 121),Z489⟩,⟨Z825,Z2061,Z3661,Z825⟩,⟨(R u21 Z1144 21),Z2377,Z3936,(R u21 Z1144 21)⟩,⟨Z1538,(R u84 Z2686 84),Z4092,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1591 91),Z2794,Z4131⟩,⟨(R (R Z612 u75 75) u92 92),(R u101 Z1891 101),(R u63 (R u57 Z3118 57) 63),(R (R Z612 u75 75) u92 92)⟩,⟨(R (R Z957 u20 20) u27 27),(R u44 Z2172 44),Z3828,(R (R Z957 u20 20) u27 27)⟩,⟨(R u121 Z1268 121),Z2437,Z3977,(R u121 Z1268 121)⟩⟩,⟨⟨Z172,(R Z1657 u92 92),Z2851,Z172⟩,⟨Z698,(R u101 Z1938 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z698⟩,⟨(R (R u84 Z1036 84) u92 92),(R u60 (R u44 Z2242 44) 60),Z3881,(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1338 u92 92),(R (R Z2562 u52 52) u58 58),Z4039,(R Z1338 u92 92)⟩⟩,⟨⟨Z402,Z1756,(R u57 Z2924 57),Z402⟩,⟨Z808,Z2027,Z3488,Z808⟩,⟨(R u85 Z1104 85),Z2358,Z3920,(R u85 Z1104 85)⟩,⟨(R u85 Z1488 85),Z2641,Z4073,(R u85 Z1488 85)⟩⟩,⟨⟨Z496,Z1817,(R u121 Z2942 121),Z496⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 Z2100 121),Z3670,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1166 85),(R u63 Z2388 63),Z3946,(R u85 Z1166 85)⟩,⟨Z1542,(R u37 (R u21 Z2716 21) 37),Z4099,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u28 Z1607 28),Z2798,Z4136⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u101 Z1896 101),Z3158,(R (R (R Z616 u75 75) u92 92) u108 108)⟩,⟨(R u91 (R u84 Z971 84) 91),(R Z2217 u108 108),Z3835,(R u91 (R u84 Z971 84) 91)⟩,⟨Z1288,Z2471,Z3990,Z1288⟩⟩,⟨⟨Z178,(R u101 (R u65 Z1692 65) 101),(R (R Z2880 u52 52) u64 64),Z178⟩,⟨Z777,(R u37 Z1969 37),Z3304,Z777⟩,⟨(R (R u84 Z1041 84) u92 92),(R u101 Z2313 101),Z3886,(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R u91 Z1389 91) u92 92),Z2574,Z4043,(R (R u91 Z1389 91) u92 92)⟩⟩,⟨⟨(R Z455 u75 75),Z1782,(R u121 Z2930 121),(R Z455 u75 75)⟩,⟨Z815,(R u100 Z2043 100),Z3524,Z815⟩,⟨(R u85 Z1111 85),Z2367,Z3927,(R u85 Z1111 85)⟩,⟨Z1518,Z2646,Z4081,Z1518⟩⟩,⟨⟨Z500,(R u100 Z1850 100),(R u121 Z2977 121),Z500⟩,⟨(R Z904 u20 20),Z2117,Z3759,(R Z904 u20 20)⟩,⟨Z1202,(R u63 Z2401 63),Z3952,Z1202⟩,⟨Z1547,(R u101 (R u85 Z2742 85) 101),Z4116,Z1547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1630 u64 64),Z2804,Z4144⟩,⟨Z645,Z1905,(R Z3182 u64 64),Z645⟩,⟨Z981,(R (R Z2221 u75 75) u108 108),Z3868,Z981⟩,⟨(R u28 Z1299 28),(R Z2483 u108 108),Z4001,(R u28 Z1299 28)⟩⟩,⟨⟨(R u100 Z185 100),Z1712,Z2903,(R u100 Z185 100)⟩,⟨Z785,(R u101 Z1988 101),(R (R Z3311 u124 124) u127 127),Z785⟩,⟨(R u85 Z1066 85),Z2325,Z3901,(R u85 Z1066 85)⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2591,Z4048,(R u60 (R u28 Z1407 28) 60)⟩⟩,⟨⟨Z475,(R u100 Z1797 100),(R u121 Z2934 121),Z475⟩,⟨Z820,Z2051,Z3619,Z820⟩,⟨(R u21 Z1131 21),Z2372,Z3932,(R u21 Z1131 21)⟩,⟨Z1530,(R u100 Z2679 100),Z4085,Z1530⟩⟩,⟨⟨Z504,(R (R u100 Z1866 100) u108 108),(R u121 Z2981 121),Z504⟩,⟨(R u84 Z923 84),Z2163,Z3780,(R u84 Z923 84)⟩,⟨(R u84 Z1219 84),Z2413,Z3966,(R u84 Z1219 84)⟩,⟨(R u63 Z1557 63),Z2764,Z4120,(R u63 Z1557 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u91 Z1580 91),Z2791,Z4127⟩,⟨Z510,(R u37 (R Z1888 u5 5) 37),Z3105,Z510⟩,⟨Z929,Z2168,Z3789,Z929⟩,⟨(R u84 Z1227 84),(R Z2432 u127 127),Z3972,(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1653 u92 92),(R u63 Z2823 63),Z4158⟩,⟨(R Z668 u69 69),(R u101 Z1934 101),Z3208,(R Z668 u69 69)⟩,⟨(R u84 Z1027 84),(R u60 (R u44 Z2235 44) 60),Z3877,(R u84 Z1027 84)⟩,⟨(R Z1335 u92 92),(R u57 Z2490 57),Z4035,(R Z1335 u92 92)⟩⟩,⟨⟨(R Z297 u69 69),(R u100 Z1753 100),Z2910,(R Z297 u69 69)⟩,⟨Z793,Z2019,Z3341,Z793⟩,⟨(R u21 Z1077 21),Z2345,Z3909,(R u21 Z1077 21)⟩,⟨(R u85 Z1475 85),(R (R Z2618 u52 52) u59 59),Z4070,(R u85 Z1475 85)⟩⟩,⟨⟨Z491,Z1808,(R u121 Z2939 121),Z491⟩,⟨Z827,Z2064,Z3663,Z827⟩,⟨(R u85 Z1156 85),Z2379,Z3938,(R u85 Z1156 85)⟩,⟨Z1539,(R u100 (R u84 Z2689 84) 100),Z4093,Z1539⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u91 Z1596 91),Z2795,Z4133⟩,⟨(R (R Z613 u75 75) u108 108),(R u101 Z1892 101),(R u121 Z3137 121),(R (R Z613 u75 75) u108 108)⟩,⟨(R u91 (R u84 Z967 84) 91),(R u44 Z2175 44),Z3829,(R u91 (R u84 Z967 84) 91)⟩,⟨(R u121 Z1271 121),(R u44 Z2446 44),Z3979,(R u121 Z1271 121)⟩⟩,⟨⟨(R u84 Z175 84),(R Z1658 u92 92),(R Z2856 u127 127),(R u84 Z175 84)⟩,⟨Z724,(R u101 Z1939 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z724⟩,⟨(R (R u84 Z1037 84) u92 92),Z2276,Z3882,(R (R u84 Z1037 84) u92 92)⟩,⟨Z1339,(R (R Z2563 u52 52) u58 58),Z4040,Z1339⟩⟩,⟨⟨(R u65 Z437 65),Z1758,(R u57 Z2925 57),(R u65 Z437 65)⟩,⟨Z809,Z2031,Z3501,Z809⟩,⟨(R u85 Z1106 85),Z2361,Z3923,(R u85 Z1106 85)⟩,⟨Z1500,Z2642,Z4074,Z1500⟩⟩,⟨⟨Z497,(R u100 Z1845 100),(R u121 Z2943 121),Z497⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2102 121),Z3689,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1170 85),(R u63 Z2390 63),Z3948,(R u85 Z1170 85)⟩,⟨Z1543,(R u37 (R u21 Z2719 21) 37),Z4100,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1608,Z2799,Z4137⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 Z1898 101),(R (R Z3179 u58 58) u64 64),(R (R Z617 u92 92) u108 108)⟩,⟨(R u84 Z972 84),(R (R Z2218 u75 75) u108 108),Z3854,(R u84 Z972 84)⟩,⟨(R u28 Z1289 28),Z2476,Z3995,(R u28 Z1289 28)⟩⟩,⟨⟨(R u84 Z181 84),(R u101 (R u65 Z1698 65) 101),(R (R Z2881 u52 52) u64 64),(R u84 Z181 84)⟩,⟨Z779,(R u101 Z1985 101),Z3305,Z779⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2316 101),Z3895,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2588,Z4044,(R (R u91 (R Z1390 u75 75) 91) u92 92)⟩⟩,⟨⟨Z459,Z1785,(R u121 Z2931 121),Z459⟩,⟨Z816,Z2045,Z3525,Z816⟩,⟨(R u85 Z1112 85),Z2368,Z3929,(R u85 Z1112 85)⟩,⟨Z1519,Z2674,Z4082,Z1519⟩⟩,⟨⟨Z501,(R u100 Z1851 100),(R u121 Z2978 121),Z501⟩,⟨(R u84 Z920 84),(R u44 Z2128 44),Z3775,(R u84 Z920 84)⟩,⟨(R u84 Z1213 84),(R u63 Z2402 63),Z3953,(R u84 Z1213 84)⟩,⟨Z1550,(R u101 (R u85 Z2745 85) 101),Z4117,Z1550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1635,Z2806,Z4146⟩,⟨Z651,(R u37 Z1909 37),(R (R Z3184 u58 58) u64 64),Z651⟩,⟨(R u91 Z982 91),(R u44 Z2224 44),Z3873,(R u91 Z982 91)⟩,⟨(R u28 Z1302 28),(R Z2484 u108 108),Z4003,(R u28 Z1302 28)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u100 Z1749 100),Z2906,(R u100 (R u84 Z186 84) 100)⟩,⟨Z786,(R u101 Z1995 101),(R (R Z3312 u124 124) u127 127),Z786⟩,⟨(R u85 Z1068 85),Z2329,Z3903,(R u85 Z1068 85)⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2593,Z4065,(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨Z478,(R u100 Z1798 100),(R u121 Z2935 121),Z478⟩,⟨Z821,(R u100 Z2054 100),Z3620,Z821⟩,⟨(R u21 Z1133 21),Z2373,Z3933,(R u21 Z1133 21)⟩,⟨Z1532,(R u84 Z2680 84),Z4086,Z1532⟩⟩,⟨⟨Z505,(R u100 Z1867 100),(R u121 Z2982 121),Z505⟩,⟨(R u84 Z924 84),(R Z2164 u108 108),Z3783,(R u84 Z924 84)⟩,⟨(R u84 Z1221 84),Z2415,Z3967,(R u84 Z1221 84)⟩,⟨(R u63 Z1562 63),Z2765,Z4122,(R u63 Z1562 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z1584 91),Z2792,Z4128⟩,⟨Z511,(R u101 Z1889 101),(R u63 (R u57 Z3106 57) 63),Z511⟩,⟨(R Z934 u81 81),(R Z2169 u108 108),Z3826,(R Z934 u81 81)⟩,⟨Z1232,(R Z2434 u127 127),Z3973,Z1232⟩⟩,⟨⟨(R u65 Z130 65),(R Z1654 u92 92),(R u63 Z2824 63),Z4163⟩,⟨Z694,(R u101 Z1936 101),Z3209,Z694⟩,⟨(R u84 Z1028 84),(R u44 Z2236 44),Z3879,(R u84 Z1028 84)⟩,⟨(R Z1336 u92 92),(R u121 Z2516 121),Z4036,(R Z1336 u92 92)⟩⟩,⟨⟨(R Z352 u69 69),(R u100 Z1754 100),Z2911,(R Z352 u69 69)⟩,⟨Z797,Z2021,Z3458,Z797⟩,⟨(R u21 Z1078 21),Z2348,Z3918,(R u21 Z1078 21)⟩,⟨(R u85 Z1481 85),(R (R Z2619 u52 52) u59 59),Z4071,(R u85 Z1481 85)⟩⟩,⟨⟨Z492,Z1810,(R u121 Z2940 121),Z492⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2093 121),Z3665,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1157 85),Z2382,Z3940,(R u85 Z1157 85)⟩,⟨Z1540,(R u100 (R u84 Z2692 84) 100),Z4094,Z1540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1603 u127 127),Z2796,Z4134⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u101 Z1894 101),(R u121 Z3138 121),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,⟨(R u84 Z968 84),(R u44 Z2179 44),Z3830,(R u84 Z968 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2459 u64 64),Z3983,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u100 Z176 100),Z1659,(R Z2858 u127 127),(R u100 Z176 100)⟩,⟨Z747,(R u101 Z1941 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z747⟩,⟨(R (R u84 Z1039 84) u92 92),(R u101 Z2304 101),Z3883,(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1340 u92 92),(R (R Z2565 u52 52) u58 58),Z4041,(R Z1340 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),Z1763,(R u57 Z2926 57),(R u65 Z440 65)⟩,⟨Z810,(R Z2034 u36 36),Z3517,Z810⟩,⟨(R u85 Z1107 85),Z2362,Z3925,(R u85 Z1107 85)⟩,⟨Z1513,Z2644,Z4075,Z1513⟩⟩,⟨⟨Z498,(R u100 Z1847 100),(R u121 Z2944 121),Z498⟩,⟨Z883,(R u121 Z2106 121),Z3756,Z883⟩,⟨Z1182,(R u63 Z2392 63),Z3950,Z1182⟩,⟨Z1544,(R u37 (R u21 Z2720 21) 37),Z4114,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u28 Z1611 28),Z2802,Z4139⟩,⟨Z621,(R u101 Z1901 101),(R (R Z3180 u58 58) u64 64),Z621⟩,⟨(R u91 Z979 91),(R (R Z2219 u75 75) u108 108),Z3861,(R u91 Z979 91)⟩,⟨(R u28 Z1290 28),Z2477,Z3997,(R u28 Z1290 28)⟩⟩,⟨⟨(R u100 Z182 100),(R u101 (R u65 Z1703 65) 101),(R (R Z2884 u52 52) u64 64),(R u100 Z182 100)⟩,⟨Z780,(R u101 Z1986 101),Z3306,Z780⟩,⟨(R u85 Z1060 85),(R u101 Z2317 101),Z3896,(R u85 Z1060 85)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2589,Z4045,(R (R u91 (R Z1391 u75 75) 91) u92 92)⟩⟩,⟨⟨Z471,(R Z1787 u36 36),(R u121 Z2932 121),Z471⟩,⟨Z817,(R u100 Z2048 100),Z3570,Z817⟩,⟨Z1128,Z2369,Z3930,Z1128⟩,⟨Z1527,(R u100 Z2676 100),Z4083,Z1527⟩⟩,⟨⟨Z502,(R u100 Z1854 100),(R u121 Z2979 121),Z502⟩,⟨(R u84 Z921 84),Z2161,Z3776,(R u84 Z921 84)⟩,⟨(R u84 Z1215 84),Z2409,Z3959,(R u84 Z1215 84)⟩,⟨Z1551,(R u101 (R u85 Z2746 85) 101),Z4118,Z1551⟩⟩⟩,⟨⟨⟨Z87,Z1640,(R u63 Z2811 63),Z4148⟩,⟨Z657,(R u37 Z1911 37),Z3205,Z657⟩,⟨(R u84 Z1016 84),(R u60 (R u44 Z2226 44) 60),Z3874,(R u84 Z1016 84)⟩,⟨(R Z1313 u58 58),(R Z2486 u108 108),Z4006,(R Z1313 u58 58)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u100 Z1750 100),Z2907,(R u100 (R u84 Z187 84) 100)⟩,⟨Z787,(R u101 Z1996 101),Z3328,Z787⟩,⟨(R u85 Z1073 85),Z2341,Z3905,(R u85 Z1073 85)⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2594,Z4066,(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨Z486,(R u100 Z1799 100),(R u121 Z2936 121),Z486⟩,⟨Z822,(R u100 Z2055 100),Z3644,Z822⟩,⟨(R u21 Z1140 21),Z2374,Z3934,(R u21 Z1140 21)⟩,⟨Z1533,(R u100 (R u84 Z2683 84) 100),Z4088,Z1533⟩⟩,⟨⟨Z506,(R (R u100 Z1868 100) u108 108),(R u121 Z3039 121),Z506⟩,⟨(R u84 Z925 84),(R Z2165 u108 108),Z3784,(R u84 Z925 84)⟩,⟨Z1223,Z2417,Z3968,Z1223⟩,⟨(R u63 Z1563 63),Z2766,Z4124,(R u63 Z1563 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
