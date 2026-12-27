import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767363) (lf 57349) (lf 57349)) (lf 12684992677) (lf 15101206673) (lf 1024121)) (node (lf 113810124972175) (lf 12685058197) (lf 51133398294557) (lf 3359031)) (node (lf 87421711769747) (lf 4362592315) (lf 13208337187768711561254) (lf 3408249)) (node (lf 864779649745649808) (lf 127008023109831) (lf 130857723101360) (lf 1597603))) (node (node (node (lf 4630585349) (lf 123159530176596) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 12544308438262509879364) (lf 3293443)) (node (lf 5570256915) (lf 16711606453) (lf 6510338079) (lf 3244363)) (node (lf 10478164998020239958042) (lf 105015911309471) (lf 8121032805) (lf 105562780467216)) (node (lf 125906229469349) (lf 647235) (lf 2056403) (lf 16912769148))) (node (node (node (lf 4764917767) (lf 15033262176) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 12617996332616565440534) (lf 3490073)) (node (lf 954862087519248516) (lf 12685107355) (lf 1843297) (lf 3539287)) (node (lf 88521357615255) (lf 565315) (lf 1941739) (lf 10469531676)) (node (lf 127004935774343) (lf 7315496973) (lf 16712130743) (lf 105565196386356))) (node (node (lf 1155085) (lf 12148170899) (lf 123159866687700) (lf 3309863)) (node (lf 118208171532435) (lf 68723570810925) (lf 55531981545509) (lf 3457383)) (node (lf 6509830173) (lf 125908377247941) (lf 1957999) (lf 123155906297886)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 2072701) (lf 125356540198966)))) (node (node (node (node (lf 1204357) (lf 15033172035) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 6107603027) (lf 991297)) (node (lf 113811198828687) (lf 34638307581975) (lf 53332555702301) (lf 3522871)) (node (lf 120409073901723) (lf 4362592303) (lf 127008828350631) (lf 3539321)) (node (lf 417827) (lf 1035941177349128326) (lf 958515) (lf 14362632278))) (node (node (node (lf 10000375941) (lf 15772319828) (lf 10000375941) (lf 10000375941)) (lf 11745419407) (lf 12544308438262509879364) (lf 3514795)) (node (lf 12013707411) (lf 12953493673) (lf 52232641437727) (lf 3293521)) (node (lf 103914386186389) (lf 1581121) (lf 16712016103) (lf 123154966773776)) (node (lf 6641602578041397330052) (lf 1794253) (lf 1126035161941164210) (lf 1376323))) (node (node (node (lf 10134610055) (lf 126459138850916) (lf 10134610055) (lf 10134610055)) (lf 12953460909) (lf 119311441649815) (lf 3391773)) (node (lf 5838659603) (lf 16845889723) (lf 123709958062288) (lf 3408225)) (node (lf 8191210140627843104918) (lf 1614019) (lf 1941613) (lf 125354795368476)) (node (lf 6715398561535624495238) (lf 13758931085) (lf 1117028512710705334) (lf 117659824472116))) (node (node (lf 95118293082253) (lf 6863008549520194945170) (lf 6376104027) (lf 3244331)) (node (lf 118209782210711) (lf 139101174472891) (lf 130307497681093) (lf 3244397)) (node (lf 6510092321) (lf 1026937276964839618) (lf 16040911055) (lf 136350046027806)) (node (lf 1925295) (lf 1712209) (lf 8389369917) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 3288719375) (lf 102157552558725185994768402) (lf 8389402689)) (node (lf 82209907356971112272592904) (lf 1396149973036613654) (lf 105181121531399715726917660) (lf 3506497)) (node (lf 981886983952629915) (lf 34638307647519) (lf 8781695141208057757862) (lf 3539325)) (node (lf 1466531) (lf 5436383241) (lf 811059) (lf 15302156388))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 117112082825364) (lf 3244301)) (node (lf 7748434236364146507923) (lf 105565331554472) (lf 123710025195679) (lf 3424597)) (node (lf 846764701413228684) (lf 12953575613) (lf 15638241449) (lf 136349106503696)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 8121131061) (lf 15033761888))) (node (node (node (lf 13356032135) (lf 138553766936676) (lf 13356032135) (lf 13356032135)) (lf 11879653521) (lf 9076798002144061571222) (lf 3408159)) (node (lf 3691175943) (lf 1548349) (lf 1013431976446263456) (lf 3375461)) (node (lf 1318945) (lf 1613893) (lf 15906676909) (lf 11275583518)) (node (lf 15637749927) (lf 5436465223) (lf 136905708339416) (lf 136351522422836))) (node (node (lf 918828892453707908) (lf 1387172460931489842) (lf 14967070931) (lf 3457327)) (node (lf 153933775552520) (lf 106115557073053) (lf 1044961022799544484) (lf 3482023)) (node (lf 123705863954589) (lf 1630279) (lf 1076488969238724782) (lf 12080021539)) (node (lf 7315267629) (lf 6510223377) (lf 139105000063164) (lf 117660629778496)))) (node (node (node (node (lf 873787397950718084) (lf 16644595832) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 14698602707) (lf 3195139)) (node (lf 7674638256168252850316) (lf 12282290327) (lf 53332690001999) (lf 3408201)) (node (lf 51129505521691) (lf 106115691405471) (lf 1908841) (lf 3539327)) (node (lf 55528894275589) (lf 1477237857080344584) (lf 2023651) (lf 1925283))) (node (node (node (lf 2617319431) (lf 136353804124246) (lf 2617319431) (lf 2617319431)) (lf 106114751783081) (lf 1540282755446358086) (lf 3277079)) (node (lf 117110136348821) (lf 1531963) (lf 122610245099679) (lf 3359063)) (node (lf 86441664369572614550798358) (lf 12953559201) (lf 893035) (lf 11275567132)) (node (lf 100617059377319) (lf 7315529805) (lf 7852564533) (lf 1925288))) (node (node (node (lf 73733) (lf 16644923512) (lf 73733) (lf 73733)) (lf 3959857203) (lf 123709622509781) (lf 3178789)) (node (lf 47830836371463) (lf 35738221977645) (lf 106993846205060452603936802) (lf 3539301)) (node (lf 6509830175) (lf 5704818693) (lf 139104127590605) (lf 10603749406)) (node (lf 15637749897) (lf 16040730831) (lf 16980599003) (lf 13087719478))) (node (node (lf 87420906365063) (lf 12685058227) (lf 1126021967331868826) (lf 3424565)) (node (lf 50029859676187) (lf 139100905971869) (lf 57731273482279) (lf 3506547)) (node (lf 106113677893777) (lf 5839052807) (lf 15906513073) (lf 12885426211)) (node (lf 7315234829) (lf 14027448465) (lf 909407) (lf 12885778496))))) (node (node (node (node (node (lf 548869) (lf 14228676692) (lf 548869) (lf 548869)) (lf 15906218149) (lf 1008921229322190992) (lf 1024097)) (node (lf 113811198713999) (lf 12148056213) (lf 53332555767885) (lf 3408183)) (node (lf 102815008792731) (lf 35738356211759) (lf 13208364209916567142438) (lf 3449251)) (node (lf 1335331) (lf 118211393151111) (lf 130857454665904) (lf 14227767331))) (node (node (node (lf 4630814725) (lf 125358553464916) (lf 4630814725) (lf 4630814725)) (lf 11879702671) (lf 1531274456545771588) (lf 3326211)) (node (lf 10109185075051814371347) (lf 12953510057) (lf 6376087639) (lf 3260747)) (node (lf 10478164998020239958028) (lf 105015642808479) (lf 15638257893) (lf 9664225296)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 2056371) (lf 12080971828))) (node (node (node (lf 4765048839) (lf 15772418144) (lf 4765048839) (lf 4765048839)) (lf 106114751766697) (lf 119311441748167) (lf 3522841)) (node (lf 1237015) (lf 16845873339) (lf 12986944728738600452128) (lf 3178845)) (node (lf 88521357615247) (lf 581699) (lf 1958123) (lf 116558702215196)) (node (lf 127005875364007) (lf 14027432133) (lf 16577781975) (lf 12080144436))) (node (node (lf 15944059559941) (lf 12550856883) (lf 136354006221012) (lf 3326247)) (node (lf 118209782145171) (lf 68723570810909) (lf 107598678076773038304280644) (lf 3506535)) (node (lf 53330676293661) (lf 117111747289221) (lf 7449927759) (lf 125354929586206)) (node (lf 1433773) (lf 14966972559) (lf 8389615725) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 5704933395) (lf 794689)) (node (lf 927837190414786694) (lf 1396149973036711974) (lf 68725718556749) (lf 3277117)) (node (lf 120409073868947) (lf 4362592287) (lf 131407143297191) (lf 3187075)) (node (lf 811043) (lf 1035945575395639430) (lf 1007699) (lf 15033172003))) (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 1531287651155091524) (lf 3547567)) (node (lf 10403111059) (lf 16711688373) (lf 6376054815) (lf 3277139)) (node (lf 103914654638229) (lf 35738356260897) (lf 15638257833) (lf 125353990062096)) (node (lf 8412526040113757855906) (lf 1695939) (lf 8389599349) (lf 1597608))) (node (node (node (lf 11208351879) (lf 15301697636) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 118211661586583) (lf 3440925)) (node (lf 2080563207) (lf 12550824091) (lf 1013431976446263456) (lf 3514795)) (node (lf 8191210140627843104910) (lf 1630403) (lf 13429788191944845393964) (lf 136349911810076)) (node (lf 11342766245) (lf 15906480269) (lf 2039929) (lf 123157382692916))) (node (node (lf 112710479126669) (lf 1482805) (lf 6241869851) (lf 3260715)) (node (lf 819742003734659206) (lf 139100906021045) (lf 130307497435301) (lf 3342701)) (node (lf 87046201075363972919820304) (lf 954875284410613892) (lf 16040911023) (lf 138549069316126)) (node (lf 1532067) (lf 53331750412305) (lf 68726792364093) (lf 12885450816)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 14430150867) (lf 8120967233)) (node (lf 88520417992845) (lf 11437260579116744491030) (lf 1826911) (lf 3522881)) (node (lf 981886983818403986) (lf 4228309039) (lf 9076843046387410583718) (lf 3359103)) (node (lf 1859747) (lf 7046995977) (lf 679987) (lf 15435874339))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715618958) (lf 118761551593620) (lf 3293455)) (node (lf 117108525670547) (lf 136352328237236) (lf 123710025162959) (lf 3473749)) (node (lf 846764701413179532) (lf 106115691421857) (lf 136904835899561) (lf 138548129792016)) (node (lf 56628540137479) (lf 1679437) (lf 8389566549) (lf 15302197348))) (node (node (node (lf 1122313) (lf 136354877866086) (lf 1122313) (lf 1122313)) (lf 12953460881) (lf 9076770979996205891734) (lf 3490079)) (node (lf 5838659591) (lf 35738222026805) (lf 123709555343520) (lf 3391845)) (node (lf 2214846493) (lf 5704884293) (lf 16980484301) (lf 98966650126366)) (node (lf 11879653541) (lf 7449747535) (lf 2056315) (lf 138550545711156))) (node (node (lf 1171471) (lf 1387172460461703204) (lf 14967070875) (lf 3211569)) (node (lf 18790744072) (lf 139101174472877) (lf 1062975421309026468) (lf 3359091)) (node (lf 106113677910161) (lf 5839118407) (lf 16040960209) (lf 12080930868)) (node (lf 4094009381) (lf 12396644407632502292496) (lf 16980590780) (lf 123158187999296)))) (node (node (node (node (lf 1089541) (lf 16912449603) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 14430134419) (lf 3227907)) (node (lf 7674638256168252850312) (lf 9076653868811560468630) (lf 6510338135) (lf 3457353)) (node (lf 51131384569883) (lf 106115691372719) (lf 66527500755045) (lf 11275468816)) (node (lf 10773132750418740527108) (lf 1477237857751449608) (lf 2023635) (lf 16643981347))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (lf 11879702697) (lf 1540282755446358038) (lf 3375385)) (node (lf 117110136283269) (lf 4228358203) (lf 122609976598687) (lf 3408215)) (node (lf 86441664369572614550798350) (lf 106115557105825) (lf 909419) (lf 98966515908636)) (node (lf 96218610196615) (lf 6241755205) (lf 7852433461) (lf 16644374648))) (node (node (node (lf 139273) (lf 16913358972) (lf 139273) (lf 139273)) (lf 3557187603) (lf 136903762043093) (lf 3309861)) (node (lf 47832447049751) (lf 35738221977629) (lf 15504023779) (lf 3359079)) (node (lf 53330676293663) (lf 6778560517) (lf 139104127590573) (lf 13087522846)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 16980598971) (lf 116560447045686))) (node (node (lf 96216999387271) (lf 12148170917) (lf 53332555817045) (lf 3473717)) (node (lf 10404369013426501156891) (lf 139100905906333) (lf 57731273252903) (lf 3539315)) (node (lf 123705863938193) (lf 6912794631) (lf 130857723298000) (lf 12886237248)) (node (lf 11879686309) (lf 15101206733) (lf 909375) (lf 15772155968))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 1728595) (lf 1024065)) (node (lf 96217938911367) (lf 846776247694688404) (lf 68725987057749) (lf 3473719)) (node (lf 120407194837147) (lf 35738356211743) (lf 131407277777095) (lf 3473785)) (node (lf 303139) (lf 127008023044231) (lf 129757943038128) (lf 14228414548))) (node (node (node (lf 9463472261) (lf 126458065109076) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 1531287651155091538) (lf 3350935)) (node (lf 10134659219) (lf 16711688375) (lf 52232909938719) (lf 3293515)) (node (lf 88521223397525) (lf 864796144299327662) (lf 136904835916005) (lf 116557896908816)) (node (lf 125906229502117) (lf 1695949) (lf 1859795) (lf 12215189558))) (node (node (node (lf 10134560903) (lf 136354475212896) (lf 10134560903) (lf 10134560903)) (lf 11879686313) (lf 122610110881991) (lf 3244315)) (node (lf 2080563219) (lf 12819325107) (lf 123710025179345) (lf 3277149)) (node (lf 105014166282395) (lf 680003) (lf 1925347) (lf 117658213859356)) (node (lf 127005338427527) (lf 15906513101) (lf 16577781943) (lf 13087703092))) (node (node (lf 42333143965709) (lf 12282388627) (lf 136354476007638) (lf 3162411)) (node (lf 100615985488007) (lf 95509714830349899919622172) (lf 107598678058756990325784612) (lf 3539303)) (node (lf 4362346513) (lf 125907840311429) (lf 7449927727) (lf 126454441230366)) (node (lf 1532077) (lf 16040714383) (lf 8389615677) (lf 12214689846)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 6107619411) (lf 8389599329)) (node (lf 927837191354310790) (lf 1396149973036711958) (lf 51132995575837) (lf 3350935)) (node (lf 837756402579759250) (lf 34638576148511) (lf 9076870068535266394310) (lf 3219847)) (node (lf 1351843) (lf 4765294601) (lf 1007667) (lf 15033720928))) (node (node (node (lf 11074183301) (lf 138552693194836) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 118761551708356) (lf 3383707)) (node (lf 12013756563) (lf 16711590057) (lf 6375989279) (lf 3375445)) (node (lf 103914654638221) (lf 4362575905) (lf 136904835915945) (lf 126453501706256)) (node (lf 8412526040113556504708) (lf 1794255) (lf 8121131109) (lf 14228455508))) (node (node (node (lf 13355835527) (lf 15772450916) (lf 13355835527) (lf 13355835527)) (lf 106114751733905) (lf 9076798002144061571270) (lf 3490077)) (node (lf 3691241495) (lf 16845856923) (lf 123709958062240) (lf 3539297)) (node (lf 8191210140627843072142) (lf 1728707) (lf 16980484325) (lf 138548935098396)) (node (lf 11879653543) (lf 1062963875027648652) (lf 206716307144808) (lf 125356405981236))) (node (node (lf 774704907479523460) (lf 1387141674136125476) (lf 6376087635) (lf 3309867)) (node (lf 18790744086) (lf 139100906021021) (lf 1062977070778040516) (lf 3244399)) (node (lf 88521357631633) (lf 1026932878448541828) (lf 16040714415) (lf 1376291)) (node (lf 1053944579064430754) (lf 6510223437) (lf 114852565098911132447113276) (lf 13087801408)))) (node (node (node (node (lf 1335443) (lf 1925187) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 14698586323) (lf 3162371)) (node (lf 7674566190327676371080) (lf 12282388647) (lf 53332690034775) (lf 3547567)) (node (lf 981886983952621714) (lf 4228309023) (lf 9076870068535266164902) (lf 3383707)) (node (lf 1351717) (lf 1477237857751449668) (lf 13651140117477859147826) (lf 15436374118))) (node (node (node (lf 1006706695) (lf 14362173526) (lf 1006706695) (lf 1006706695)) (lf 35737416622097) (lf 1761367) (lf 3457297)) (node (lf 117110136283283) (lf 136351657132200) (lf 123710025162911) (lf 3490133)) (node (lf 1302559) (lf 12953575601) (lf 16712016041) (lf 86871887822876)) (node (lf 10846928735012479320070) (lf 5436448837) (lf 8389566517) (lf 15436415078))) (node (node (node (lf 73735) (lf 138553901154406) (lf 73735) (lf 73735)) (lf 1466419) (lf 9076798002144061472918) (lf 3522847)) (node (lf 5838921751) (lf 33539064504349) (lf 1859683) (lf 3457381)) (node (lf 2214846481) (lf 6778626117) (lf 16980484269) (lf 100066161770526)) (node (lf 11879653513) (lf 14027448519) (lf 1024123) (lf 105565330604086))) (node (node (lf 9961593105863934074886) (lf 11363716799950764785700) (lf 14698569883) (lf 3375413)) (node (lf 1269787) (lf 139101174472861) (lf 1062977070777794724) (lf 3391859)) (node (lf 123705863954577) (lf 6912860231) (lf 15906709713) (lf 12214255651)) (node (lf 7315234853) (lf 15101206735) (lf 16980476092) (lf 125357211287616)))) (node (node (node (node (lf 872488965) (lf 16913031292) (lf 872488965) (lf 872488965)) (lf 7449468943) (lf 8043744303020015894674) (lf 3252619)) (node (lf 7674638256168252833928) (lf 12953510069) (lf 53332690001951) (lf 3490121)) (node (lf 51131384602653) (lf 106115691372703) (lf 7047274597) (lf 98965710602256)) (node (lf 10773348923200854310916) (lf 1477237857751433224) (lf 2023603) (lf 16644333688))) (node (node (node (lf 2617368583) (lf 125359358771296) (lf 2617368583) (lf 2617368583)) (lf 106114751783057) (lf 1540278906820018198) (lf 3408153)) (node (lf 810733704834072708) (lf 4094124083) (lf 1008928926708908190) (lf 3473751)) (node (lf 86441664369572614550765582) (lf 869299194305052832) (lf 876643) (lf 100066027552796)) (node (lf 127005338443943) (lf 5167947789) (lf 16712130791) (lf 16912810108))) (node (node (node (lf 92918464454791) (lf 138555109113976) (lf 92918464454791) (lf 92918464454791)) (lf 3691405331) (lf 136904298930391) (lf 3211559)) (node (lf 47832446984199) (lf 68723839311925) (lf 8634112179769926238370) (lf 3408231)) (node (lf 2214830097) (lf 55531042086981) (lf 139104127393965) (lf 116558836432926)) (node (lf 483373) (lf 16040714439) (lf 16846119099) (lf 117659958689846))) (node (node (lf 113809185431687) (lf 12148170901) (lf 53332555816989) (lf 3506485)) (node (lf 10404369013426366930962) (lf 7084401006900703232156) (lf 13208364209916567371846) (lf 3252619)) (node (lf 123708011454621) (lf 56630687948871) (lf 130857723297968) (lf 1597475)) (node (lf 12685025453) (lf 123709085556881) (lf 778303) (lf 136352327729216))))) (node (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 5839167571) (lf 991329)) (node (lf 113810124955783) (lf 1499191) (lf 53332555767837) (lf 3506487)) (node (lf 102815008776339) (lf 4362592311) (lf 128108608413863) (lf 3506553)) (node (lf 319523) (lf 963883583311200390) (lf 958547) (lf 14362001443))) (node (node (node (lf 13221568645) (lf 14227955796) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 1531287650685304900) (lf 3416479)) (node (lf 10403094675) (lf 16711606441) (lf 6376054863) (lf 3342667)) (node (lf 103914654638235) (lf 864796144299262110) (lf 128108608659625) (lf 117657408552976)) (node (lf 125906229436549) (lf 1679555) (lf 1859763) (lf 12886278208))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 122610110881943) (lf 3277083)) (node (lf 3691175955) (lf 12819325083) (lf 123710025179297) (lf 3318163)) (node (lf 8191075032088930599054) (lf 811075) (lf 2056427) (lf 123155772080156)) (node (lf 127005875298439) (lf 15906480325) (lf 16577650871) (lf 116560312827956))) (node (node (lf 9887797121270329483268) (lf 12550824083) (lf 136354476007636) (lf 3195179)) (node (lf 118208171532423) (lf 106115557187741) (lf 107598678076773038304034852) (lf 3178861)) (node (lf 6509830161) (lf 125908377182341) (lf 13503516619794991923246) (lf 10604077086)) (node (lf 1532079) (lf 8781650092566125265038) (lf 8389500989) (lf 136351656640566)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 5839151123) (lf 8389599297)) (node (lf 1187857) (lf 1396146124410372118) (lf 68725718556701) (lf 3408193)) (node (lf 981871590655615122) (lf 4228341815) (lf 9076870068535266394278) (lf 3416479)) (node (lf 1368227) (lf 7047012361) (lf 811091) (lf 15301640227))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 118761551708308) (lf 3178765)) (node (lf 14161240211) (lf 16711688361) (lf 123710025195735) (lf 3391829)) (node (lf 846764701413228692) (lf 11806208975238779502624) (lf 16712016101) (lf 9664552976)) (node (lf 1368103) (lf 1794243) (lf 8121131093) (lf 14362673238))) (node (node (node (lf 13355901063) (lf 136354743648356) (lf 13355901063) (lf 13355901063)) (lf 12953460905) (lf 8191327264458147414166) (lf 3522845)) (node (lf 5838725143) (lf 9224227824150620029082) (lf 123709957996704) (lf 3228003)) (node (lf 8191210140077751713934) (lf 1859779) (lf 15906676941) (lf 10940039198)) (node (lf 11342766217) (lf 1695823) (lf 16712130777) (lf 126455917625396))) (node (node (lf 918828892453732493) (lf 11363716799950764785700) (lf 6376087579) (lf 3326251)) (node (lf 18790662152) (lf 139101174472885) (lf 1062977070778040484) (lf 3285391)) (node (lf 106113677910173) (lf 1026937276495052932) (lf 131407143362735) (lf 1376419)) (node (lf 3288702989) (lf 53331750395921) (lf 16980590828) (lf 116561118134336)))) (node (node (node (node (lf 1597587) (lf 16643981379) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 14295916691) (lf 3187075)) (node (lf 7674638247921714299016) (lf 12819292327) (lf 6510338139) (lf 3375433)) (node (lf 1286173) (lf 106115691405495) (lf 9076870067985174806694) (lf 3441023)) (node (lf 55528894341157) (lf 1477224662940811272) (lf 2056439) (lf 1925155))) (node (node (node (lf 1543577607) (lf 15772336214) (lf 1543577607) (lf 1543577607)) (lf 1369121227842879504) (lf 52232641372183) (lf 3391763)) (node (lf 117108525670533) (lf 136352328220840) (lf 123710025097375) (lf 3539285)) (node (lf 52231030448159) (lf 12953559217) (lf 1117020816129425576) (lf 10940022812)) (node (lf 10847144907794593103878) (lf 6241787981) (lf 7852564565) (lf 1376363))) (node (node (node (lf 1140924421) (lf 16643981419) (lf 1140924421) (lf 1140924421)) (lf 3691421747) (lf 9076798001593970114710) (lf 3211553)) (node (lf 47830836371475) (lf 68723570860085) (lf 6913040483) (lf 3506533)) (node (lf 4362346527) (lf 6778691653) (lf 15906480301) (lf 105563719991326)) (node (lf 15637815465) (lf 14966989007) (lf 1007675) (lf 12214362166))) (node (node (lf 9961593105864873598982) (lf 1387172460931489828) (lf 16846119067) (lf 3391797)) (node (lf 17044376608787) (lf 139100905971885) (lf 1892455) (lf 3473779)) (node (lf 123708011454623) (lf 6912925767) (lf 15906709681) (lf 12215148598)) (node (lf 7315365933) (lf 123709085573265) (lf 1007679) (lf 126456722931776)))) (node (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (lf 91277957943850287122137102) (lf 1744981) (lf 3260675)) (node (lf 1812127763) (lf 12282405033) (lf 6510338127) (lf 3162443)) (node (lf 10478020867438799962124) (lf 106115691307167) (lf 8121032807) (lf 100065222246416)) (node (lf 125905692598437) (lf 630851) (lf 2056419) (lf 16912449571))) (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 12953460911) (lf 1540282755446259734) (lf 3473689)) (node (lf 954862087519248530) (lf 12819341499) (lf 1004422578034032798) (lf 3490135)) (node (lf 86441664369572064459407374) (lf 1597507) (lf 1007723) (lf 105563585773596)) (node (lf 127005875314855) (lf 7315628109) (lf 16712130775) (lf 100067638165556))) (node (node (lf 79174032212100) (lf 12282405043) (lf 136904298930389) (lf 3227943)) (node (lf 84023517546408279781031942) (lf 33538661785629) (lf 1876069) (lf 3424615)) (node (lf 4362346525) (lf 55531042021381) (lf 9298226494919463764140) (lf 117658348077086)) (node (lf 483375) (lf 13893165199) (lf 1135045110511911098) (lf 123157516910646))) (node (node (lf 96217938927759) (lf 12685058213) (lf 68725718605909) (lf 3522869)) (node (lf 10404369013426501148690) (lf 1564735) (lf 13208364209916567371814) (lf 3375481)) (node (lf 123708011454609) (lf 56630687883271) (lf 1071986469257216176) (lf 1335363)) (node (lf 15906250925) (lf 14027432081) (lf 1720442135247568958) (lf 138551351017536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ea42fc3770871 0x1c3c3694861880e 0x18b435c843e90c7 0x219e07888658c76) (w 0x21a612b85bb04e1 0x1a5c435c7150d71 0x21be38a868090db 0x21ce14688718c76)) (q (w 0x22a43ac25701da 0x169c28748778462 0x354076459d8b3a 0x1c403e809690f3) (w 0xbc1b6407d8762 0x17bc216842f0a9a 0x43243dc4150bb2 0x18ea092c125014e))) (q (q (w 0x21fe21d887d90d6 0x10ea440c05b01e2 0x168421748838b26 0x95c14648858bde) (w 0x1092444c0db110f 0x1c54389488b880e 0x113c2cd84548e27 0x115616d8270889f)) (q (w 0x1f32446c5930b0e 0x208a447c7d30a9a 0x17ba448c82d0a9a 0x5dc3b548938b2e) (w 0x7b244ac8470ffe 0x13f218cc319063e 0x1c3c324489789ae 0x1ae438a86ac8c93)))) (q (q (q (w 0x1da40bb87fc8d73 0x1c0c3254899908a 0x1c3c347489b8cf2 0x227e35c8426913b) (w 0x228620385af0872 0x1bce31686f30b29 0x1af233cc7030cf1 0x19d2451c6e10de2)) (q (w 0x1c3c35748a590de 0x1ff429987f4914f 0x226c13a48a98f4e 0x227433b42758246) (w 0x1c0c358489d865e 0x48c214864b0d63 0x22b625a84509157 0x130a457c51b1079))) (q (q (w 0x7b2237c46f08d6 0x85c14548b18486 0x95c13942178436 0x9dc2c4826c9167) (w 0x9de2a685f484db 0x1a92314c6290c99 0x7841d1866d0d8e 0x22d6301885c8c9b)) (q (w 0x10aa45bc2ef0be5 0x17ca211c4230b0e 0x1894337442b85a2 0x1c3c380466f83c2) (w 0x104c21748b98cee 0x22f62c884e49177 0x7b245fc2f90be5 0x1c3c33b48c18bb6))))) (q (q (q (q (w 0x1e7440c80189187 0x23162a985f49033 0x231e35a86cb0cf9 0x1aca464c42704e6) (w 0x109c465c6d50de2 0x171428a48cd89ca 0x1b2c35a48cf837e 0x23262dd88c88d6b)) (q (w 0x1c02468c5490be9 0x1c5436d48d3914e 0x1c562ec84788db7 0x235633e8629023d) (w 0x78246bc593084d 0x18243f9466d8cda 0x236e082814691b3 0x161246ec24f0b05))) (q (q (w 0x6246fc555048a 0x9a23adc74f0eb6 0xabc15581c903ce 0x16f42e848e1831e) (w 0x2396183828a91c7 0x1a24220862b0d81 0x23a62ee85a891cf 0x186a475c59304e1)) (q (w 0x1433488ed8dfa 0xbac17b81ec91df 0x1447686a085d7 0x41423c48ed8746) (w 0x23ce2ac84ee91e3 0x25247ac2570515 0xbec0f648f780d6 0xb1c19248f985da)))) (q (q (q (w 0x188a163c14d028e 0x98405843258c4a 0x9862c784e28163 0x189c35786d30842) (w 0x188e13185a88843 0x23842d484770bbd 0x52c0a680ab0896 0x1b2c35f444b80a2)) (q (w 0xac2313c6870c4b 0x23d2357c27b052a 0x17642d446bf860e 0x16ec24384248da7) (w 0xec42ae81ec91f7 0x17d42f985d90bb6 0xd5c3fa48fd91f2 0x2406168833c91ff))) (q (q (w 0x15f41ea85570761 0x15ea2abc34b0b06 0x1742481c58303fe 0x189c21f490588b6) (w 0x8840e681c8920f 0x242e313828e9213 0x126c06a8257087e 0x1a76365869c921b)) (q (w 0x12321c62b0c85 0x3ca30dc61d0c36 0x88419e461d8c7a 0xfa42bd490f844e) (w 0x160c1e2855e9223 0x12843af49138afa 0x106447449158936 0x245e1ab87cc91d3)))))) (q (q (q (q (q (w 0x1a2248cc3570fc1 0x6f40f646898c56 0x18ae315867e9237 0x78233fc24d0139) (w 0x19a40f048ef91de 0x24762c8828a8cd3 0x188a350c6a10745 0x7340f681c90bb6)) (q (w 0x63c2c189030442 0x247e02980f29207 0x19de33b870f0c79 0x17d413f82010351) (w 0x1aba490c4ed0062 0x218c34c46af8396 0x9fc10081aa9247 0x6ac0f181c8924b))) (q (q (w 0x72c0c782ab054a 0x248449285f48357 0x1e9a490c1cb031e 0x23820d5c1cb0356) (w 0x9ec35781a90012 0xec42ec85a9052a 0x150410181ab0ab2 0x63c1a5860b1242)) (q (w 0x174422181cb00a2 0xe0428485070b7a 0x80e2dd82728357 0x9ee066831510e9) (w 0x53c0a480930065 0x99c1628019017e 0x1d5c2ec81090b52 0x9ec1b483b103da)))) (q (q (q (w 0xf1420185550a9a 0x1cfc481857d02c2 0x112422181cd039e 0x1f542e888fd088a) (w 0x63c260834b0ff6 0x6ac305841f00a2 0x14241c081bf037a 0x24e2de85070a16)) (q (w 0x24c0d5c60b0f81 0x1a6a049c2af055a 0x99e31f81cf8de2 0x3ca162c0ad04d1) (w 0x56413d444984ce 0x1abe02d871a8d37 0x109a470c55b09dd 0x17d247ec4f106a2))) (q (q (w 0x7b42a9855703fa 0x155e2ec85db0762 0x151c2ab49038b52 0x63c1a582950b52) (w 0x142428585070b7a 0x17422abc1c30702 0x16f42ab89218886 0xb1423c45578a0e)) (q (w 0x63c0e481e70556 0x1e9a492c5d900a2 0x58439f49278c16 0x9e42f9492982d2) (w 0x17642d489250562 0x11142be85530762 0xe0428585bd0696 0x63c0e4822103d2))))) (q (q (q (q (w 0x1424049855700a2 0x141c2de85d10a0e 0x24e28385bd1242 0x120f4c8a70c79) (w 0x1ffa13cc6170c2a 0x112a2abc60b054a 0x1a6c3b5444b82e6 0x244c2a784030896)) (q (w 0x89c110857d0b06 0x1f4c0f181e70452 0x111415782ab0392 0x16f42ab87e90ba2) (w 0x141c028818f0982 0x216c1c085090a16 0x180c049860b0ffe 0x89e43586748127))) (q (q (w 0x1742222c90d0fd1 0x13042de844b88c2 0x24e049841f0a0e 0x35443c887d0879) (w 0x242c21e4557880e 0x10940f480ec8c2b 0x6140c482028c2f 0x24260c789089217)) (q (w 0x24361c383d50b05 0x1441a587ef08b6 0x24961a583869243 0x142c110860b1241) (w 0x141c2de85d10126 0x24ae02c80f29243 0x10d4486c34b1219 0x142c0288927039a)))) (q (q (q (w 0x182c3f7492d8a0e 0x7344868905125f 0x16f4049850b00a2 0x110c48149318a0e) (w 0xd2c41484610702 0x142428585070982 0x1440c781c9052a 0xa5422d87ae852b)) (q (w 0x24c490892d1262 0xa5628385bd0ba2 0x2432221c257051d 0x24243d685d108b6) (w 0x16f414a82af054a 0x24c285850700a2 0x14261b384f0852b 0x240e28385bd1209))) (q (q (w 0x14428585071219 0x722481c9030442 0x63c15689030542 0x180c416490380a2) (w 0xa5404989031213 0x18b4340828e9207 0xa5404989088c5b 0x1116222883a8127)) (q (w 0x10ca133c26701e1 0x126c3d7468186ce 0x11160d784449213 0x1f4c22282a70f79) (w 0xa541b883810c06 0x24141c342959206 0x24c14a83878696 0x24e28380510b7a))))))) (q (q (q (q (q (q (w 0x16a214ac41308a1 0x22a222c2cd0596 0x30c21e45078452 0xa4c313843c9207) (w 0x189e0a884ce8527 0x13ba486c8a504e1 0x155a490c4f1078e 0x36c149492d82be)) (q (w 0xf142be4293862a 0xe0423049318b06 0xddc255843e9267 0x10f42c784fc926b) (w 0x24e603f809a926f 0x1c5a49dc48f0849 0x79419347038e06 0x136c28941e583c6))) (q (q (w 0xe72193c5bd0a4a 0x12cc22647178d32 0x1064257844c927b 0x218435c8424927f) (w 0xb9c17881ec9283 0x250e2db842685cf 0xe624a2c7f511fe 0x21b41cc49479246)) (q (w 0x252626d850e90db 0xddc44586b90879 0x1b2c36b46b9880e 0x232e46584e29117) (w 0x1b8236fc7030dbd 0x12cc26846e18de2 0x12bc266470387ea 0x10a646384289297)))) (q (q (q (w 0x1bfa36ac6f10da9 0x116414a494d90d6 0x234e4698424852b 0x20ea4a7c54d0be1) (w 0x180441649518c02 0x255630087e892a7 0x13c24abc0850299 0xf142694959804e)) (q (w 0xc96192800492b7 0x1ff24aec60110b5 0xfd42c1495f8c0a 0x258e30087fe92c3) (w 0x1a4a4b2c2c30b51 0x135c28046938d2a 0x222c320496786ee 0x25a630087d29117))) (q (q (w 0x25ae17982e903d9 0x143249dc5bb1275 0x101c4a0496d89b6 0x195634a86549283) (w 0x25be2f7859f09e5 0x141a43bc3e510ed 0x64413445078096 0x177e2a385de84d3)) (q (w 0xe222b8c5430ae1 0xd3c26e43898696 0xda61a4836889bb 0xdaa20ec34d0839) (w 0xd241b6436b8692 0xdbe1a4836e86db 0xe2a0e4c18f0391 0x15042af438b8696))))) (q (q (q (q (w 0x6a60c681a88abf 0x24120d6c18d0359 0xb2c16249058b7e 0xb2e29c854a858b) (w 0x6da0dac1870369 0xd1420841b7830e 0x66e0c2819a8823 0x136229dc53b0acd)) (q (w 0x6140ce44d98a7a 0x152e2d888b2833b 0x259a2b3c5bb1165 0x33c49a48b38a3a) (w 0x21ee1d7887a926b 0x1203ec01300f9 0x186400246218c42 0x1630f80048c33))) (q (q (w 0x782051c6370145 0x199c0f0461f8cca 0x78633581e08c6f 0xe8a10fc671043d) (w 0x1a8c1d146658d3e 0x19ae35283a28ccf 0x10421d1c6a70745 0x1b3c26c44118d56)) (q (w 0x19c637a859489b3 0x165234fc6fb0b29 0x1bdc2ca46a38df2 0x28e38780a28b2b) (w 0x18d2338c70f0ce1 0x1bc410f46358de2 0x19063658640843f 0x193a329c6cb0ca5)))) (q (q (q (w 0x1c2c30f464f8d2a 0x199638586648c3f 0x18da30cc70d0c31 0x1bf432f46378e1a) (w 0x136637e84d88cbf 0x782002c6ef0009 0x1bbc33341e18dde 0x18ce36386328ccf)) (q (w 0x188234ac6c70d51 0x1b1c33546218d8e 0x198e34686628cd7 0x621d5c3ab0031) (w 0xd2400c434d869a 0x1a363be80188693 0x6219fc33f0031 0xd3c00c434b8696))) (q (q (w 0xe9e1d38018869f 0x621d7c3af0031 0x203c00c46a58f56 0x1aa640180188d4f) (w 0x62355c7ed0031 0x201c00c46c7903a 0x1b3e3ec80188d97 0x62377c8130031)) (q (w 0x1f1400c46f19016 0x5e00b83b08033 0xec237ac7810761 0x4c1d8400d801a) (w 0xec63cc86f48027 0xb1226ec19309b9 0x60c34642c58322 0xcfe3bf833e8d1b)))))) (q (q (q (q (q (w 0x13621a7c193069d 0x1dbc352418b8316 0x1a963c886a689b3 0x1aaa353c7850d51) (w 0x1e8436346a98ef6 0x1b1e3c486ca8d57 0x1bba365c7770d9d 0x1e3437846cf8f2a)) (q (w 0x663b980188ddf 0x1f2378c3a910f5 0x964477407d800e 0x5c40c46f584b6) (w 0x1bde42c800d0026 0x6fc37cc5c50a25 0x1bf6344828c8df7 0x16142ed824505f9))) (q (q (w 0x14c42a685f50bde 0x153c1fd857a8e17 0x1c3e18a88888e1b 0x208a3bec8b904e1) (w 0x1f3a3c0c5af0b5a 0xde430d479586ee 0x1e6621d843f081e 0x12a625484a50cd5)) (q (w 0x1f823d5c5210ec5 0x148441147c58a42 0x16ac2d688508fb3 0x200e1fa84c88fdb) (w 0x201e2d685b10f99 0x2142405c5210f99 0x1024476480f8a42 0x11241ce48138816)))) (q (q (q (w 0x20760f484228893 0x23b6243887b81e6 0x230c45388d704e1 0x17cc0ff88c091df) (w 0x8f40f641ff8bea 0x31c30d423d848e 0x23062d08452848f 0x176425c841911e1)) (q (w 0x37c002863892cf 0x31c12e828c81bf 0x18e606280ec84bb 0x17ca4b8c5930519) (w 0xf2403849738bb6 0x25de18387ea92eb 0x25e625d84b90ded 0x3400980170d51))) (q (q (w 0x91e068824692f7 0x4e24bec0cd0519 0x39c40c497f8caa 0x1b9c165498181c2) (w 0x7c41dc86e78cca 0x14e437341f18a72 0xe0e1c180128dcf 0xfe01f80410a01)) (q (w 0x3c4020c6430e11 0x135c27149838b9a 0x261e1df86e6930b 0x262614285a30be5) (w 0x17ba4c5c3bf09c5 0xc41a4498d8a92 0x26460e1829a931f 0x3400b80130d49))))) (q (q (q (q (w 0x264e34e87068d4b 0x25ea4c7c18d131d 0xee4210497b8ff6 0x14f427143b5876a) (w 0x1b8438243b98a72 0xe041f344218b9a 0x12ec04083f90ad2 0x1a42aa82088e0b)) (q (w 0x15ac0e1850e80d3 0x3400986c6932b 0x1ff241bc837002e 0x1bda4cbc6070c16) (w 0x5cc19e49998bb2 0x8ac0f6499b84a6 0x167c2ed85130a1a 0x26762fa85f30aaa))) (q (q (w 0x1bda4cfc5610bfd 0x2d421749a1918a 0x26962ed85f09347 0x263a4d3c56b0a29) (w 0x341b649a98026 0x26b630587d49357 0xa424d7c6890dc9 0x1a82438c0f110e2)) (q (w 0x115a24bc49f092e 0x116c217449f8b4a 0xbe446249b18826 0x12e425d897a9367) (w 0x92411f81ec936b 0x115c2d28512936f 0x13762a284dc9373 0xd322a2c6030ffd)))) (q (q (q (w 0x193c09049bb8836 0x90403f8098937b 0x270630587f0937f 0x270e06683050519) (w 0xe5a4e2c3c706d9 0x6c414549c786e2 0x6cc14743038606 0x19a431082471393)) (q (w 0xf4427e49cb8cda 0xd041ca43d387a6 0xf741c449cd8686 0x9403845058a0a) (w 0x22a012c0990136 0x1c60a48147045a 0x1e9a045c6090f75 0x124c21c40998c0a))) (q (q (w 0x273e2a685ee845b 0xe624e8c6050f79 0x181c3d849d386ae 0x275e30587b093ab) (w 0x276622883db0711 0x276e2df841b08a6 0x13ba4eec51f0f69 0x143a4efc551034a)) (q (w 0x13ba4f0c50d0126 0x136c27649e389b6 0x104c22949e58a4a 0x27a61ab842293cf) (w 0x27824f5c377087d 0x27b62de852509b6 0xc92373c1f50dcd 0xe8c3cc80c901a6)))))))) (q (q (q (q (q (q (q (w 0x228c27e49ef8d42 0x168c2f749f1887e 0x27d61ab88cc93e7 0x24da4fbc4591175) (w 0x109a49bc86b0db6 0x98421348cb9196 0x11a4236842493f3 0x11b606a843c88d3)) (q (w 0xe5c4fdc05b0e45 0xd041a183e90802 0x27ee4fd80f0872f 0x16a24fec86f0dfd) (w 0xc1c14649ff89b6 0x19f432080ec9403 0x20342dc8a0384e2 0xb6c0af838913fe))) (q (q (w 0xeb407581050e82 0xb143eb825708ee 0x1144061844d04d6 0x27fe2df847508e6) (w 0x206a502c5d50ce1 0xb4416e8a078be6 0x109c35b862b10d2 0xd1422d88010b76)) (q (w 0x2ac4ff4a098682 0x11dc3eb8a0908a2 0x27fe2df847308ea 0x2826216802f085d) (w 0x1fac505c2af0f51 0x1ea24ffc9ff141b 0x28463e18a0f855a 0x58447649ff93fe)))) (q (q (q (w 0x121c40e80ec91db 0x18143f54a1382c2 0x285e3018808942b 0x3b250cc60b0fd5) (w 0xab43e14a1b8c86 0x3540b480ec943b 0xd1423686c10c86 0x5840764a1f8686)) (q (w 0x1fac2f982f50e82 0x190c06a8477143e 0xd0c1a2846d0d82 0x95c2da8a04943f) (w 0xd1423686bb068e 0x287c40d8a110686 0x22dc40d4a05900a 0x288622f842e943f))) (q (q (w 0x2004511c5bb084d 0x3b40a884cd08be 0x28144048a0f0f86 0x1b0435d8643114e) (w 0xd041a2834308da 0x281640280d508e6 0x1ea2507c4870845 0x27fc5024a258a6a)) (q (w 0xd0c23649ff8fae 0x57c43c4a05868a 0x289e50286c10c86 0x206a463c8c704e1) (w 0x180450f4a298c02 0x1bfc2e64a1f88ee 0x180440b4a2b90d6 0x10ac4344a2d93fe))))) (q (q (q (q (w 0xd1421386b70c56 0x2f2517c5b10682 0x10bc21680a7005e 0x11b44024a3188ea) (w 0x21ac51884591467 0xb4417a82710cea 0x206c51788010be6 0x11dc1a28343145a)) (q (w 0x287c3e185b104ae 0x287e4ff88170fae 0x17cc516c2d104e1 0x2022518c81b145f) (w 0x205c50f8a358c0e 0x14842714a1f93fe 0x153440685ad146f 0x28e61a383410a92))) (q (q (w 0x1faa51dc401099d 0x182440b4a3d8c12 0x287c3f589ff147f 0x287e044814c93ff) (w 0x26aa4bfc97f0d81 0x12d42664a4186ce 0xd0c4bf84409487 0x3419f497f868a)) (q (w 0x291e1fa8a45802e 0x17d2524c5c308a5 0x4043a04a4b85ea 0x293e17a85f2949b) (w 0x10c2523c3fb148d 0x28ac23644eb89d6 0x294638085cc9457 0x1ea250fc4b7143d)))) (q (q (q (w 0x17945034a538552 0x18ac37982710ba6 0x200421386b70d5a 0xd041a28129016e) (w 0x281a094c5b1068e 0x44c16082cd0c02 0x29c3e182570252 0x27fc053833f0fae)) (q (w 0xbd4514412994a6 0x20142908a2a8bcb 0x1b4451c4a0788b2 0x17cc2fa85d30de6) (w 0xd142f286011036 0xd0c50345e5868e 0x18ac5184a07868a 0x10bc51c85a10db2))) (q (q (w 0x16c412b8a07110a 0x281e4068a350bc2 0x1bcc36a85e3146d 0xb8c13886750cf6) (w 0x17943a08a071036 0x95c1a38341068a 0x294c3e185b10fae 0x1732094c129101a)) (q (w 0x109c45387010a42 0xd1440681291002 0x294c3e185b10682 0x14c438680168253) (w 0x53415a80890462 0x2ac18c84b502ee 0xbcc4b581130222 0x206c13b82c105ea)))))) (q (q (q (q (q (w 0x172c40a877f0c02 0x4a4303880914a6 0x17dc146412993fe 0x1b0435d86890ce2) (w 0x4a4402846d01aa 0x95c1a383450686 0x294c3e185b10fae 0x29c05b833e8253)) (q (w 0x179637e86c08bc7 0x1d62094c1291479 0x18ac13845f7949a 0x12dc1e28a408dfb) (w 0x178c26684d30866 0xb0408a811302e2 0x28242d085f30bde 0x1c3619f881508be))) (q (q (w 0x127606d849d12fd 0x1c34503c60b1011 0xd142e986f28e1b 0xb442f98a2b868e) (w 0x1adc356862b10d2 0x95c1a08345084e 0xf140064a318b76 0x109a51bc4d3096e)) (q (w 0xd14434867d0d6a 0xbe43e185bb0682 0x290616882c10226 0x109a51bca370999) (w 0x229c526c28d0b12 0x281436086bb0d12 0x28dc22e880501aa 0x176c183811502e2)))) (q (q (q (w 0xd1440a85f50be6 0x17ca51bca410682 0x28dc08982cd859a 0x200450c88091482) (w 0x205c4ff87d70e1a 0x1c363f5833f0252 0x16ec51586ad084d 0x28de12b8341068a)) (q (w 0x178c099802b0861 0x178e51b88008267 0x176c08a816f0266 0xbd419f85f30b42) (w 0x27fc3eb82ab0f86 0x4ce09488170e1a 0x1b6219fc3f709a1 0x21f407644d18c56))) (q (q (w 0x44c16082cc8e1b 0x4ce4ff8133059b 0x290622883db08a5 0x294e1a283430879) (w 0x29562df845b08a1 0x56e0ad81630bed 0xd0c22f892d1001 0x12ac0ab897e82c7)) (q (w 0x1d04080875901b6 0x17de18380f5144e 0x114425988c5002d 0x20542fb880508ba) (w 0x17de50380ab015e 0x3540b0870d0881 0x1c3624d83450686 0x178a513c45f0bc5))))) (q (q (q (q (w 0x1c344048a27085e 0x22b22f1c2ab0f86 0x26c440048ad88ba 0x178c4028a37144f) (w 0xaac3e180af0e82 0x29c2cb85f70fd6 0x28de12b897c8bc7 0x1a0c33885bb144d)) (q (w 0x95c1a38345146e 0x2966344888894af 0x36c25584410d82 0x1d6418a8a57100a) (w 0xaac3e185e30202 0x165c2e985f70fd6 0x29c1a283430be6 0x16ec21482708bc7))) (q (q (w 0x281a214c341068a 0x17de2df8111115a 0x21a409c86530cf9 0x1f0c18280cd02ae) (w 0x17dc08082f90eb2 0x114424989b11002 0x2ac05780a701ea 0x17de2df82c105a2)) (q (w 0x28c617c8a310f85 0x283c24389bd0d6d 0x20040ad8a310e82 0x17dc22e845b1012) (w 0x56e16880f50682 0x1f0c17c892d0e81 0x2814360862b10d2 0x10ba2fbc2d10686)))) (q (q (q (w 0x20043a08a0702c6 0x127440441638bee 0x10bc182815708be 0x20040b181010eb2) (w 0x3d40ad88050bee 0x1aea0adc0af014e 0x200450285bb11de 0xd0438688091442)) (q (w 0x289c243842882c7 0x20142df88ad1012 0x4443e1825702c6 0x1fac17a82ef0e82) (w 0x178c16882c102b6 0x4cc05380af0156 0x4a440b89ff0fae 0x44450b881a8223))) (q (q (w 0x56e40a8a468267 0x58e2de85290ba1 0x1f0c214c2ab1429 0x110606a8440893b) (w 0xd141a1845d1465 0xd141a184408bc7 0x17de18a8a368883 0x110440284b50eb2)) (q (w 0x1a8c34f86250d12 0xd1c1a282570b6a 0x1c3624e84930baa 0x1a8a3a0c17d099d) (w 0xd1c1a282570b6a 0x1276312849d0baa 0x12742f1815b0991 0x205c4ff87d70e1a))))))) (q (q (q (q (q (q (w 0x4cc088881b0252 0x113402784508223 0xd041a284268253 0xabc50c88088267) (w 0x12762df85d108ba 0x16fc209845b0251 0x1c362df85d08bc7 0x1ea2496c6530d0d)) (q (w 0xdaa24eca25093a 0x39c22b49bd918a 0x16fc22e85d093ff 0x28564538132940f) (w 0x13c250bc54d09dd 0xc143f54a2586d6 0x36c0a8817d12fe 0x289e0b884cc92ff))) (q (q (w 0x28565028a150d75 0x1f0c15589770519 0x1a2450a85890b76 0x200406a8a050d82) (w 0xd041a28a2292ef 0x202422f89769447 0x28c613f84ee92ef 0x165c1b683c70bdd)) (q (w 0x15342a9836c9467 0xf5c1fd8012948f 0x295e26684d308e6 0x27ea52dc05b01e1) (w 0x190c52b815102ea 0xd0c06a846d0d82 0x12fa4fdc345102a 0x1334269847307ae)))) (q (q (q (w 0x11cc4bf810e94af 0x25fe3ac80f50926 0x73c4bf83970991 0x27ec52b846d0d7a) (w 0x202400783450686 0x44424e880512ee 0x282c50c449d8fae 0x16d4138449d893a)) (q (w 0x255c0f6497784ae 0x255e40a877f0632 0x25fe2ed84770225 0x27ee24e8607102d) (w 0x1b02505c49d147d 0x30c52986fd8dfa 0x2142398177029a 0x16c4089810d063e))) (q (q (w 0xb44160896b04ae 0x1fac45b85f30f86 0x1f5c40a877f1416 0x27ec404849d102e) (w 0x216088800f12fe 0x14641f088dd0f51 0x11cc2d684e30026 0x9dc46284cf101a)) (q (w 0xd1c1a08815072e 0xbd42fa854902fa 0x218c0e786090fd6 0x21423686bb0d7a) (w 0x205c08883450686 0x27ec40487d7093a 0x115c1e28382810b 0x45425a80e7099e))))) (q (q (q (q (w 0x165c2d085db08ee 0xbd42fa85f3001e 0x43a08ac81502fa 0x17ca087c473096a) (w 0xbcc2f943838582 0x5dc084895708e7 0xe0c086447781ce 0x25fc16684770707)) (q (w 0x28f408a800f021e 0x127440b8085100a 0x2164fd88090222 0x43e09c892d0519) (w 0x19c2088c95b0be9 0x95c138411584ae 0x205c0428a28859b 0x4cc4004085893a))) (q (q (w 0x11de12785848267 0x173428c87a91472 0x1b54380849d872e 0x237635988a7039e) (w 0x218c0e786ff0939 0x11b435d86bd10d6 0x23740998459100a 0x1fac3eb83450686)) (q (w 0x9da099ca290c12 0x206c40687c305de 0x4cc2d585ad0b62 0x1faa099c6090fd6) (w 0x1faa24ec1770c1e 0x153440d860f0552 0x23763d481a109de 0x17640adc01302b5)))) (q (q (q (w 0x180440d854d0bde 0x205426983fb07ea 0x255e4538426925b 0xd1428f85cd0e02) (w 0x136c40885af0682 0x33450d495b91ba 0x12742e687590e12 0x147c2f7881b0b56)) (q (w 0x256c400842d09d2 0x136c408892d02a2 0x1f5c46e859f0b4a 0x14c43d4449d8266) (w 0x105c217449d893a 0x1a5402d83f289d3 0x13041cf83a10cb6 0x27341cc81f50336))) (q (q (w 0x218c34e84e509c6 0x14842e687010e0e 0xd0c24e880d0b5a 0x9ac1a383410006) (w 0x66e0098a448007 0x56a1cfc54d1349 0x66a0adc3f5102a 0x16bc2e6419b902a)) (q (w 0xfce26d84f08743 0x1c5224ec4b70995 0x253c40644cb895e 0x1c042e68a2b0a42) (w 0xd1421386ad114e 0x1f0c2d882570682 0x1a563eb80031002 0xd1438ac8c7084d)))))) (q (q (q (q (q (w 0x95c34a82d10682 0xc3e185b10fae 0x281234aca291002 0x17cc40282d10dfa) (w 0x180440d85d90996 0x1f5c12b8085082a 0x1a5400187c30b62 0x204652385ee8dfb)) (q (w 0x66c26483e10b05 0x14642fa83c702b6 0x1bfc13885cd05a2 0x176c51589b70cea) (w 0x1dfc504842d1022 0x20462d88257102a 0x1d6411981af0525 0x132425b83e30666))) (q (q (w 0x66c11f856d09a6 0x20142a9896b02b6 0x168420985ef0be6 0x182440d87eb1022) (w 0x20543bf83430c02 0x4cc37e8257068a 0x1a543eb80030f86 0x4ce094834a8007)) (q (w 0xa4e06d88e70e1d 0xcce21685a10bdd 0x174234ac3c3078a 0x1c3e2df86fd8a6a) (w 0x95c22080d50bc9 0x201438782b08883 0x9ac19483070882 0x124c3eb8003102e)))) (q (q (q (w 0xc40b84c9141a 0x110600188171422 0x354408c2571401 0xabc3e187eb118f) (w 0xa4c3ac48dd855a 0x124c1a283430962 0x21423c815a8527 0xab414987c2810b)) (q (w 0xc37e881682b7 0x21422042938f52 0x216149859b0b2e 0x2141eb815b0335) (w 0x1ea414985bf100a 0x110400188170fae 0x206a042c44107f6 0x229c51187c30852))) (q (q (w 0xd0c1a2846d0d76 0x20043eb845d100a 0xc40b808508be 0x167c0fd88e082b7) (w 0xbac1cf85f103da 0x14bc2bd8585044a 0x20543bf83970a9a 0x56c50a85b7101a)) (q (w 0x229c0e78a230f86 0x200423686bb0d7a 0x21422e845f100a 0xd141a18003102e) (w 0x288c50e40038fae 0x1ae035809c810b 0x1a2446e415b87fe 0x1ea43eb8a050d82))))) (q (q (q (q (w 0x7ee0f480ee8337 0x14d40cd89051009 0xabc3f5419b8f52 0x1adc32180f302d2) (w 0x20240cd8801010a 0x1faa149c7a90006 0x76c15781af11ca 0x1f0c12b8567032a)) (q (w 0x16c3918251055a 0x1a24315829300a6 0x66c40080850d6e 0x2163eb87a90a6a) (w 0x21440b80031469 0x16141ec857c8007 0x66e2b6857c810b 0x1142149c3890899))) (q (q (w 0x171c14d43978832 0x11061d484bc8853 0xa3a25ec0d50fa9 0x5c35346fd9106) (w 0x1c8e4148013001a 0x113c22883851375 0x8e445847598b86 0x15ac11d857c8eff)) (q (w 0x24923e1c5f511f2 0x1f5e28785110b86 0x1742311c5c50c45 0xc40d4480188be) (w 0x13bc2768201100b 0x153413b85ef0b3e 0x205617c873e901b 0x13f428082190369)))) (q (q (q (w 0x8662c4828c836b 0x1732265c4190995 0x220c14645018b62 0x21ac43780d51053) (w 0x2a413e82689163 0x9f60a980ec8153 0x173237ac6f504e1 0x10fa46ec0ed0082)) (q (w 0x239e1bb88b31146 0x1e6a496c60b0f15 0xd5c272495b8c02 0x2696303879a92ff) (w 0x1de24ddc6090f35 0x10407949cd8c12 0x25260e189488083 0x3400980170d19))) (q (q (w 0x1de4154876c8d1b 0x35414749fb8c12 0x1e6c156876c9403 0x69447049fb93f6) (w 0x282e2c3843a940b 0x269a506c3c706d5 0xf543eb49a7837a 0x57407947d78a22)) (q (w 0x28561ee89249423 0x286e37d8a198a1e 0x9ca50ec2a30ed9 0x16d4511c1850312) (w 0x28a646189fb0ee2 0x1e6c515c2a70ed9 0x183e50e87790c1e 0x61c3078a010ee9))))))))) (q (q (q (q (q (q (q (q (w 0x183e51486830312 0x28060c481871401 0x6142b388a5914a 0x242a514c9fb0ee2) (w 0xa8c4e64a358cea 0x1db44378a010eea 0x28e616888d0939b 0x1dc451a89cd0f35)) (q (w 0x21bc35f49cd93f6 0x28ac3ba46bf8cea 0x9b24e6c9cd1452 0x17cc3ba82d1114a) (w 0x61440085970b82 0x27343c189fb0ee2 0x1db2307c60f0f3e 0x183c49648a5855e))) (q (q (w 0x9ca307c8a50ef2 0x16e445986e50c56 0x14cc296878f0f26 0x1dc40c28189030e) (w 0x17d2307c60f13f6 0x183c3b6479385a2 0xf5e1eb84d28c1f 0x1dd2452c60f1375)) (q (w 0x19d44378a01143a 0x16c40c2818904e6 0x27ec3b8860f0f36 0x2522307c8a50ef2) (w 0x1afc3ba48a58b8a 0x1dc40c382a71216 0x24120c3c76d13f6 0x1e0c3b686bf8a6a)))) (q (q (q (w 0x61e3078787030e 0x1db40c382af0ef1 0x183e3cb868c830f 0x15c2346c1871349) (w 0x1db62be858507b2 0x16123bac03106d5 0x7b23c1c55307f6 0x16142c185550ada)) (q (w 0x26dc3c1860f07ea 0x1e5c0c186090ef2 0x17642ed81870f36 0x273c290878e8307) (w 0x1404346878b0306 0x62413988c30e02 0x27ec3b885b1030a 0x288a0c1c1870f36))) (q (q (w 0x1dc40c3879b0b62 0x230c528418593f6 0x61c3cd85b1030a 0x60c28c89fb0ee2) (w 0x61617a88c48307 0x256a0c1c1830f3d 0x62a0c1c183030e 0x104c52a4187868e)) (q (w 0x62e2de89e08313 0x269a1a3c5bf1159 0x3c4ed460f8a56 0x1dc62dd88ee8d1b) (w 0x1f0a1dac5b70769 0x2406047798a56 0x166428a40bf817e 0x105c4d140c18a22))))) (q (q (q (q (w 0xed61db83b48a23 0x13aa1dbc52f1019 0x17cc2fa89890b42 0x26a2275c0b905f2) (w 0xc44e24515802e 0x26242fa85a10862 0x166605c82f9117e 0x1e1e28087710e01)) (q (w 0x1df62d8877d0a01 0x16123c5c19904e5 0x22fa3c7c5550496 0xab43d347978bb2) (w 0x1e7e1e385f48f37 0x1bf6437886b0df9 0x16e413984d109c9 0x1f0e23184cc89a3))) (q (q (w 0x2036076887d10c1 0x13fa35cc0d50d71 0x83e109820f123a 0x135c27fc37709f9) (w 0x1a9642686a490fb 0xbde2aa82f70be9 0x10f2426c0c90875 0x26bc14748ad86ee)) (q (w 0x25341d048ef9166 0xdb4218490b90c2 0x24b63008846923b 0x133a1ebc3d70999) (w 0x1164216494987f6 0x33c252843a929b 0x128c253864c894b 0x964138495b8306)))) (q (q (q (w 0xff41fb800c9313 0x16962d284309347 0x2696067815701e1 0x1213cc18304f1) (w 0x60c30c40058306 0x204e0c188128c33 0x186a192c1830649 0x60c310461b8306)) (q (w 0x19b60c1866c8c43 0x19a2337c1830cdd 0x60c30f46698306 0x18de0c186368c3f) (w 0x1e620f0c18303c1 0x60c06f47998306 0x19360c1864c81bf 0x272a123c183048d))) (q (q (w 0x60c4f749a78306 0x60e0c186f49353 0x1bd63108661036d 0x143a467c52b119d) (w 0x26be26d81bf0a4e 0x20324ddc4d713e9 0x4c37749cb81aa 0x210e4218017001a)) (q (w 0x11424e6c3250745 0x276e20d85c701c6 0x1cd24f0c54d0b09 0x246a39ac15502ba) (w 0x27be060891b831e 0x113a4a3c94709c5 0x20324fac7590712 0xbf24fdc157019e)))))) (q (q (q (q (q (w 0x144a500c1e303ce 0x7062e181c1070a 0x125624c84950d41 0x273222ac5bb08a9) (w 0x2ec218449986a6 0x95c06a828c943b 0x12ac067843a9447 0x28ae0d7850e9453)) (q (w 0x24924d7c5c5135d 0xe144ff4a35808e 0x28f632180ee93ff 0x16fc2f184130525) (w 0x28fe2c884fe8527 0x1ee2522c64104f9 0x5fc2694a51849e 0x295606a843e94a7))) (q (q (w 0x17ba52bc19509dd 0x13b22a3c5410a8e 0xb1a52ec4ef100a 0x11b2163c04f009a) (w 0x1a2406a897192e2 0x297e37f886b0e12 0x28224a6c4131299 0x7cc31b4a618826)) (q (w 0xa40974a638cba 0x151c42d40298262 0x4be52887fb0c0a 0x15f2098c0510711) (w 0x4be2a08543025e 0xe522a0c19504d9 0xe222a1c4e31246 0x14d43dc47fb809a)))) (q (q (q (w 0x1c1c2e6412f825e 0xb601681a88f73 0x3b20d4c49b14a9 0x264c1cd485b818e) (w 0x264e1ab87709247 0x19ca528c4a70745 0x8dc02c80550c32 0x3240698324846f)) (q (w 0x295631b865c8ce7 0xc043364a65836e 0x2dc34043018612 0x21642a3895c8613) (w 0x10042c0412f825e 0x7c60f884e28a8f 0x1242340c1ad03b5 0x109a333c6670d8a))) (q (q (w 0x1c0445385af06ae 0x2052362c3a1080e 0xd5c1dc481585de 0x257614e87a490b3) (w 0x3ba533c17d0f85 0x2572534c43d071a 0x29a4213495d81aa 0x2574535c40714d3)) (q (w 0x190c2d786090f4e 0x21ac38088a70e12 0x1a2a4aec3a10dfe 0x9b2172c2e503c2) (w 0x18243e0468b823a 0x172c4ae82b694db 0x19cc1b983a294df 0x65c1364a718686))))) (q (q (q (q (w 0x15345254a7385b2 0x11fc39c87bd14eb 0xeec3db8a710902 0x243c14d4a718f66) (w 0x17cc19e859703fe 0x17a43de4a77825e 0x9b412a82d114ee 0x1b1453880230406)) (q (w 0x1d445378177063a 0x30c06a80cf0f4a 0x1c24315890b0872 0x109c3b786ff10d6) (w 0x101c2d787a3084a 0x25741d08701114e 0xb7424846c58f62 0x8c079826d02be))) (q (q (w 0x199433986c30042 0x1e9c53584a70746 0x21ac384862b0c86 0xeec3db87a90dfe) (w 0x11a42038425084e 0x1c0445387a30d8a 0x29be2d7895d0742 0x171426c804b0535)) (q (w 0x6d439c87b50202 0x9b412a8591023a 0x8401180f30406 0x1ea433186730036) (w 0x3543d280d30186 0x53452880cf0ea2 0x1d440bb831d0292 0x35406784370f4a)))) (q (q (q (w 0x11a45378a6b0186 0x190c3d886c50926 0x1b6c43587090c56 0xeec3db87a90dfe) (w 0x16bc3d18425084e 0xe8438088a7080e 0x273200dc60712ba 0x144a025c35906e6)) (q (w 0x14f43794101838e 0x18244b142558a7e 0x198e30487f888d3 0x1992362c2d104ed) (w 0xeec24886c306e6 0x1cf417a87d48923 0x122c23f86a08ccb 0x1b0e17a833c88ff))) (q (q (w 0x25ba03bc21b00ed 0x9dc168821b8a82 0xde402545418a9a 0x167c276404b86a6) (w 0x136c29184ec86a7 0x1f343e7888f12bb 0x7b609781ec92c7 0xc6203ec12f00f9)) (q (w 0x4bc4894319825e 0x23e609788f89227 0x25aa173c12f05cd 0x4bc175496b825e) (w 0x36097800c85d7 0x8f20ffc12f03fd 0x4bc009423d825e 0x5e09780168027))))))) (q (q (q (q (q (q (w 0x26aa4b7c12f1339 0x4bc4db499d825e 0x1dfe097877e9357 0x268a3bcc12f0ef1) (w 0x4bc28a49a3825e 0x26de09789ee8a2b 0x62097c12f1235 0x5c365491b801a)) (q (w 0x28ec38f49ef801a 0x29be00b86aa94a3 0x3400b80130d9d 0x234e46985008d9f) (w 0x246a481c3711205 0x13ba48dc0170026 0x14c40cf8a718aa2 0x3400b84d894ef))) (q (q (w 0x29e601f81b489b3 0x6a01dc03b0879 0x149c1f94a7b853e 0x340098a6e87e7) (w 0xb4c16c866c94df 0x29f62a684f485b3 0xde421e4a7f8a62 0x139626b84e49503)) (q (w 0xfca540c0dd1501 0x9140f64a838342 0x3545354a858476 0x33c13e4a878b5e) (w 0x5c40be87569513 0x2a360bb87549517 0x2a3e067815311b9 0xc86191832103d9)))) (q (q (q (w 0xc8e53d82a90fa9 0xc8c3df82a30f81 0x234e2d788d28647 0x17d2485c0d51215) (w 0x4c26c42018402 0x27be00989ee89b3 0x1f7a18bc31703d9 0x21ac5434a7b951a)) (q (w 0x1c0437f8643114e 0x6c19183a10e12 0xc5e18d83168647 0x15f2546c6070f95) (w 0x2a463e6888f0a62 0x246a24cc3590931 0xc8a549c4b1096e 0x1c0428043238c12))) (q (q (w 0x101c2138a95914e 0x30254bc3230b5e 0xfd42674a998ae6 0x63453f87a09537) (w 0x8c34580f294ff 0x16bc53586730042 0x128c1dd83a30646 0x18ac3218341094e)) (q (w 0x21ac38088a70e12 0x199c19185010dfe 0x129c251849b0776 0x234c3008a970682) (w 0xd4a011c323080e 0xd4e4e785310a9a 0x2a543048469128a 0xd4419184070546))))) (q (q (q (q (w 0xd4c48c43bb952e 0x18043f48a9706a2 0x7cc0ce43bb8776 0x6e1dd801a833b) (w 0x242a1ddc9ab0679 0x1bfa00dc01b0046 0x8e12b85cd04aa 0x8c3f282a30cc5)) (q (w 0x16bc00d87b70646 0x2864289401b880e 0x22b212ac52d0047 0x1f3c3ca88971146) (w 0x198e302885c8647 0x12341ae80651155 0xd760cf88e080cb 0x109a333c56b0a1d))) (q (q (w 0x7a443c41fb83f6 0x1cc20f4c407084e 0x12dc4d0424d849a 0x12dc37b468b8bb2) (w 0x22fc34587c29147 0x1a2e0b8885d05f2 0x1602469c4b71535 0x1894535490b8ada)) (q (w 0x1a1c45386411343 0x14c42774a198d06 0x3544564a958a9a 0xddc1ca869710d6) (w 0x28342774697880e 0x2a76479836a952f 0x2442465c5b71195 0xddc43e83950ac2)))) (q (q (q (w 0x2a7e51e86c09223 0x2832550c15f03d1 0x283627884ef005e 0x22b2551c0070359) (w 0x2a963e7879510da 0x2a9e39d82f50f81 0x26a554c1651101 0x21b20ebc1d903ae)) (q (w 0x12620ecca8106f2 0x68c1b5486d894e 0xdc419387949557 0x21ac148846d035e) (w 0x35435b86ad0d12 0x1e5614f87e68523 0x2a82556c2ad0036 0x2abe3a585b706ae))) (q (q (w 0x257e00d82a912bd 0x5ec25588810e61 0x1a2c1eb876902a2 0xbe43cb88c50dee) (w 0x220621a846310ba 0x68442984db1529 0x57c2ab884f06ee 0x107c440874b155e)) (q (w 0x217406a8845080e 0x2ab415487fd12be 0x1ff2440c60b0036 0xab400d88810552) (w 0x257e15787c09103 0x1f4c00d87d10c0a 0x94438e4aad9102 0x158402d83e90b06)))))) (q (q (q (q (q (w 0x1f3c1918aa50d2e 0x6c3e88535080e 0x13542a1432381aa 0x160c333837107d2) (w 0x2a14097856b0c1e 0x16f429a82ed11f2 0x7b409786668d2f 0x2a962cf85db025f)) (q (w 0x15242aa86970be6 0x1cec19185bd0ef2 0x1f3448b85b71542 0xa9c3df85350ee6) (w 0x1c72191c01b0fa2 0x17e454882511552 0x28fc14646978ac2 0x1b0435e86890dc2))) (q (q (w 0x1e0c1b54a3f915a 0x136c54a81d30346 0x1a5c51f87cf12c6 0x1784203832309be) (w 0xc1c06a841f0a6a 0x6c3e882a70f7e 0x1f2a191c881155a 0x257c44083230c16)) (q (w 0xc8e00d88810fa2 0x1a5e203889f1159 0x255a440c3570b76 0x154077489f8b76) (w 0x29aa4b1c0d312af 0x19f443586410d6a 0x29ae4348a3f8cea 0x6bc0df88b310a5)))) (q (q (q (w 0x76401c86149167 0x1a24511403986f2 0x1386270842683b3 0x1c52548c01b0cc5) (w 0x2a443fe47158b76 0x180c4224a918036 0x2ab61fd84d29553 0x133425884b70dee)) (q (w 0x1cc2558c177155f 0x134c200880d02aa 0x2504247874b02fa 0x2ac43b480cf0956) (w 0x10d423185bb0036 0x6c1918aa9083e 0x2ac615187e69553 0x2a4400d8aa910b9))) (q (q (w 0x1adc09b8a589523 0x101c21289410c2e 0x2a4209bc0cf0b76 0xdc41164a59854e) (w 0x199c12a8513058e 0x8b62de8535086a 0x5ac360805b1479 0x256c32b880d10c2)) (q (w 0xb5c17083130c6e 0x28fc50c88691446 0x5ae2dd848b091e 0xa3c26a81af0459) (w 0x1ab4344886b0de6 0x1ae421287f70d6e 0x1f5425e825702d6 0x13042dd84070c0a))))) (q (q (q (q (w 0x2a442ea8003026a 0x21820b5ca590646 0x222425586870c4a 0x1d5c116c0d5062a) (w 0xb1e52c86050faa 0x29aa0b5c32302d6 0x3b2245c0d50b76 0x29643ea463782ae)) (q (w 0x24ec35b864310f2 0x101c0b886050e7e 0xb1c0b581510646 0x19dc434416b8646) (w 0x195e50c8a22858f 0x1fa406a893b860e 0xc8c54885bb054e 0x7620b5c16b0ffe))) (q (q (w 0x109c0f486b70656 0x16ec20383570916 0x55c182887492b7 0x181430187f2860b) (w 0x244252cc16b147b 0x182c42349118a6a 0x29643ff816b14d7 0x125632f849482d7)) (q (w 0x5aa12ac5bd04a9 0x10f20b5ca91055e 0x115421384250922 0x1a1c46188a70c4a) (w 0x16ec203828d0d06 0x1794430449184ae 0x1aec01d80ee8bcb 0x185201dc0d30c7a)))) (q (q (q (w 0x12421bfc1b306fe 0x2a52248c4a3060e 0x7fa32fc9cf0b3e 0x2a140cd41ff8472) (w 0x21211cc2ed11f2 0x153411c839f150a 0x93c4f040858a62 0xbb62318aae8473)) (q (w 0x10d420f89e182e2 0x27ea52cc01b108a 0x2a463b489fb8956 0xcba52cc01b14b2) (w 0x2624180866f046a 0x1904461869114e6 0x57c16d85bb0c7a 0x3cc02b8672846b))) (q (q (w 0xe8c335823501da 0xb6c2dd840700ca 0x19625184a702be 0x19439881750f85) (w 0x205c21a841f0926 0x107c17640658e96 0x16c30e4235886a 0x57c16d83570ee2)) (q (w 0x8d40ba873105db 0x29643a58323108a 0x8d600d8a910036 0x98c337c66703d9) (w 0x1714190829b0b4e 0x8d630582348b4f 0x17641fa83fb0a29 0x273c32f870b06a6)))))))) (q (q (q (q (q (q (q (w 0x213c194826b0a2b 0x8d452c884502d6 0x8d6305801b0646 0xcac360862b10d1) (w 0x95c4e588610bca 0xa8c3fe432b81aa 0x21a2339c01b046a 0x107c3e14a5985be)) (q (w 0x21140bb8493086a 0x240617f89008f87 0x211421a841f14cd 0x29643364a678926) (w 0x12a418683111186 0x9f424688750c7a 0x4dc533874b02a6 0x35440b87c30ed2))) (q (q (w 0xb960f982e4826f 0x159c10a811d0576 0x1a24315828f10d2 0x21844a085e50d82) (w 0x95c06a81371396 0x17842dd86730fce 0x8d43fe832302d6 0x58430b411d8036)) (q (w 0x93419e430d890e 0x17940a8816705fe 0x1d2c17a849b1396 0x1f9c12b80d5061a) (w 0x8d43fe811d0546 0xc8c2dd801b080e 0x354248411d82d6 0xc361f8839a849b)))) (q (q (q (w 0x25ba07ec0fd027d 0xc46307813f91f2 0x2942254c2a70fc5 0x3bc076805b02a2) (w 0xd442a089188c2f 0x16ec46188a7084e 0x1f0e0ba8a3a8ce7 0xe6402d89418e3e)) (q (w 0x185c06484370932 0x19cc31e86990076 0xa9c00187df0eaa 0x124c0b5811d080e) (w 0xc8c25184a70956 0x185e1538002886f 0x1784191824d086d 0x9360b5811d0c2e))) (q (q (w 0x1ddc38a82d112dd 0x123407f8120886f 0x193c21b82591352 0x16ec02584270d6e) (w 0xb6c21c837306e2 0x3cc02c80050c8e 0x32401d863d02be 0xcac33986bb10c2)) (q (w 0x1844554259880e 0x27412c8481071a 0x1c7c0ba82510802 0x57c079805300b6) (w 0x183c09f873d05b6 0x18f435d843906e2 0x1f7c3bb87550ce6 0x14d425482a70b7a))))) (q (q (q (q (w 0xcac30b85bb080e 0x1aec1538672827f 0x27ec09f83770872 0xc8c203824d0656) (w 0x476305811d02d6 0x188436e866114f1 0x66444f80c901a6 0x26ec1ab84d71102)) (q (w 0x5ae1bb85bb080e 0x2442126c0cf0c6d 0x96634c86dd0a92 0x12521c6c357113d) (w 0xe5442f8a7907da 0xe3434c86bb0dba 0x12560c68a94886f 0xd5c1c682591195))) (q (q (w 0x23f212cc40709ae 0x159c453859f032a 0x22a451f86bb0be6 0x101c12c88ad0fea) (w 0x12f424582d10b76 0xabc15387d50b96 0x298c0db42598646 0xa3c2b3830f0626)) (q (w 0x1adc344862b1446 0x137c1ab89450072 0xe362458257080e 0x23cc12a800706d5) (w 0xa3c0ca81af07e6 0x28fc50c84db0ace 0x1fdc296838d0fea 0x16ec21a841f04b2)))) (q (q (q (w 0xa9c3ea8257097a 0xdfa12ac323055e 0x16ec517425981ba 0xf6c1ea84ce86ff) (w 0xfce11e833c871b 0x2952254c2ab0f45 0xc3c18981b7032e 0x18ac511828f0ace)) (q (w 0x109c01c86b70d12 0x3542dd840706ae 0x295c2b3403984ae 0x185e51f84db0a9a) (w 0x1e9406a80390f66 0xe627b85bb0a52 0xe231bca9f10c1 0x2a7c4564039854a))) (q (q (w 0x176c17f83f28e7b 0x17cc0a88a230e36 0x155c1688a1900b6 0x3541bb848b0e7a) (w 0x101c3da876f0f4a 0x126201cc0390b76 0xa9401c43418682 0xfce48786668073)) (q (w 0xe612a80390951 0x126625583150bc9 0xe601c82550f4d 0x232a12ac79b0f81) (w 0x1eda254c84b06ae 0xe601c87f9055e 0x1f5208ac5bb0229 0x11b244fc7a7054e)))))) (q (q (q (q (q (w 0x190c43580ef071e 0x109c454c6b70d5a 0x101c3d280d506ae 0x35430b48cb8b6e) (w 0x232c3da87a50f66 0xabc15587a30b76 0x185e01c8519054a 0x1aec2e984f90229)) (q (w 0x28fc456837f051e 0x16ec12b80d51432 0x101c30b87a30f4a 0xe415282af0556) (w 0x13e633b80ee86ff 0x1f5425e88a91289 0x101c26f87a7054e 0x1f54362848a8c2f))) (q (q (w 0x1e9c15682a70f82 0xe41bf86170fea 0xdfe2aa83188073 0x13bc17982ef1009) (w 0x5dc3a8461789da 0x126606d84988d8b 0x20141b582f30f3d 0x148c27684ef0062)) (q (w 0x26f2018c4db0a9a 0x25ac19e4805834e 0x7fe0ff833c9153 0x13bc27682ef1009) (w 0x1ecc26d854d0062 0x13b2018c51913ba 0x2a542a681a3137a 0x126c09b480589b6)))) (q (q (q (w 0xbfc0ff413790ae 0x4dc4e585e502a2 0xa8c3f380d504ae 0x122c3f341378f3a) (w 0xbbc3e882d10546 0xc641dd41ff8072 0x159c0ce88688917 0x2a1a2f2c659033b)) (q (w 0x19f443586410d6a 0x4da32cc8690cea 0x1f443dd803903fe 0xe3c45041378072) (w 0x35400d86370726 0x7fc2fe865683ff 0x25aa0ffc0d50b5e 0x201431bc57d0ad6))) (q (q (w 0x1f3c447824f0caf 0x14642f087731016 0x1f8c2a68656900b 0x107c151824f0fc2) (w 0x29fa32bc01b0a32 0x6340c98791153a 0x195a450c5e10016 0x146401888a10a3e)) (q (w 0x7fc20f801b0a42 0x148428f8031100a 0x4de20f81370036 0x4da0ffc39f1355) (w 0xe7e01c87bb0552 0x148420f82a90061 0x4de09b839f0036 0x53a1cfc2510b09))))) (q (q (q (q (w 0x1de438546578186 0x13b40d1836b0786 0x1fdc2a684db152a 0x1dec290851f0fea) (w 0x6c20f87a70a32 0x1c2e01c81370ffa 0x1f52402c5530b09 0x148400d48a1853e)) (q (w 0x232e09b80390ffa 0x13bc26d851f0fed 0x1fd42a687a70342 0x1ff400d85191196) (w 0xe63858039026e 0xec40f641378c16 0x176c0c5856b0ad2 0x154c2aa859f0bb2))) (q (q (w 0x232e2aa81ec8e17 0x167c2ed89950bea 0x90449c48f38be6 0x169c072892491fb) (w 0x5c40e188d30182 0x57c3a340e591f2 0x112e2e0844a9223 0xfa42a483710a85)) (q (w 0x26a64ca81ec9273 0x3924ddc59f0bb6 0x39647c82fb0ad6 0x10f421c80d310d9) (w 0x1dd2025c04b080e 0x167c27684ef0f3e 0x34e297854d129e 0xddc44084d7086d)))) (q (q (q (w 0x112c28c85290f6a 0x101c21a841f0982 0xa1c1ab87a90f6e 0xcbc10985fe85f7) (w 0x5d451d83010926 0x66438d86210306 0xbb40af858d04b6 0xb4439c871504da)) (q (w 0x1edc21a88f301ca 0x1c4c34987a90ede 0x1d443158a730d5a 0x1adc321824d0076) (w 0x16ec21388a70072 0x5aa01dc40706ae 0x14a401d40e58a3a 0xbec3d880e50f6a))) (q (q (w 0xee3d482870b82 0xe401d895b0f49 0xedc3d9403b8f46 0x4dc422403b8076) (w 0x5ae29189e281cb 0x132201dc03b0f75 0x15642f74213896e 0x17bc2cf8a5c85db)) (q (w 0xafe15f82fc85f7 0x8062ad820111c1 0x1072180c25708a9 0xb3c057c0af08ea) (w 0x25d2131c2630c46 0x116453042cf8056 0x112e0c98494886f 0x2652166c5b10599))))))) (q (q (q (q (q (q (w 0xd1440944758b8a 0x129620684a4892b 0x26222adc5b90f15 0x116c14946938b76) (w 0x1c562e189b88527 0xc12385c5290e15 0x6c41074305819a 0x1e2e2db88cc841f)) (q (w 0x1662188c52b0621 0x147443e44eb89d6 0x204e1ab89428b33 0x1534069827f02d5) (w 0x21f615087a490db 0x1362440c9d70071 0x1ce44d9879711a6 0x16dc0f48aa102a2))) (q (q (w 0x1eca466c03906ae 0x27ec3a888cd10da 0x220443e8039083e 0x17d42a687b290db) (w 0x1ce445382f91026 0x155c236815f0d76 0xddc01c887d080e 0x21b601d886d0f6a)) (q (w 0x17cc2fa85db1195 0x27ba440c8f910fb 0x232e2f988c50bb2 0x1a2429f853d0d3d) (w 0x16ec1958a230922 0xc183840704ae 0xcae06a860b050e 0x47429c853d0951)))) (q (q (q (w 0xe3c1dc811c8923 0x1acc43586d508da 0x16dc40981fb0d5a 0x7ee06a840706ae) (w 0x594254c05b01e5 0x4fc24989410a73 0x16f42e884610982 0x27ec3df87e30eaa)) (q (w 0x147421a841f054e 0x1adc3218039023a 0xe7a08ec4071026 0x14e438f813f8802) (w 0x1f7c339854d0c7a 0xa9c3df87e1026e 0x47608e8039080e 0x47608e82a70fc9))) (q (q (w 0x101c28c85330921 0x1dcc3bc8514826f 0xe4c3448a4c873f 0x101c456873d0d82) (w 0x223c1cf449181aa 0x12443e787cd0bc2 0xc8c3e687cb0522 0xcac0fd83070356)) (q (w 0xca420385e1023a 0xab44368039026e 0x396072811d90da 0x4de2cb85a30535) (w 0x21120fdc4b11145 0x30c2d342918c16 0x10043c7815f101a 0x2784398874b00ca))))) (q (q (q (q (w 0x214c32181bf0a72 0x107c409851d0d6e 0x14643ce8407086a 0x47442b8039046a) (w 0x213c4f0851480cb 0x10d420f80e500ca 0xe401d87d10652 0x1784195403b823a)) (q (w 0xec54840658072 0x1f4403287e70072 0x1784345403b823a 0x8d614f803a80cb) (w 0x57c3b480650e95 0x8d43dd406582ae 0x272a11ac11d0fce 0xec20f843500ca))) (q (q (w 0x8d401c860b108a 0x12c0f44323823a 0x21bc435821904ba 0x35425188790c76) (w 0x107c21a832300ca 0xc1c01d881710ae 0x39408e8039046a 0x12e0af80ec8077)) (q (w 0x133a032c62d0c75 0x190c52d40e587ee 0x7a62a98778823b 0xe601d86090071) (w 0xdaa01dc5210f65 0x12c426642358786 0xcae19680ec8647 0x7b2196c8af107d)))) (q (q (q (w 0x21221cfc2eb12e6 0x17ca248c5210a3e 0x33c43f44a38b3e 0x21fc076424d849a) (w 0x3b2064c40f0192 0x6640c1451590ca 0x14ce2dc8a7304da 0x13a229fc5d90bdd)) (q (w 0x128c1f944e98166 0x168e319866087e7 0xcf2316c56b0b05 0x198617a8881047e) (w 0x19ce25b80810299 0x17ca345c0bd085d 0xfd44cc470b8e16 0x91446f85ef0f06))) (q (q (w 0x171447985a7040a 0x169e153879d037e 0x1cf60df85c51435 0x1e3e26d81a30a11) (w 0x1bee1a7834b0df5 0x220412884010c59 0xb6616c85328c5b 0x14ce16a82df0cd9)) (q (w 0x6642ad835b1179 0x20361e1836c8f9b 0x62432c40f0de9 0xc4c432486d8166) (w 0x21ac45886fd0876 0x219606a82870006 0x35431d886f1021 0x76c51a80c090ff)))))) (q (q (q (q (q (w 0x133c54d85790ae6 0x2a2c39f488f8a56 0x223c55189249147 0x14ac2678a991536) (w 0x22f60bd8a3a915f 0x16764f985750b39 0xec400980170691 0x10c21b0c36706c2)) (q (w 0x344ce8017069a 0x219a1b3c3b10026 0x23c2466c05506f2 0x10ba470c5d9082a) (w 0x10c0d4446588ca 0x35443586fd10ca 0x10c21f48f38936 0x21ac06a86fd10ca))) (q (q (w 0xdb400383868087 0x15342c185a507aa 0x6f411d86670aa6 0x14a42de87790622) (w 0x292a1c3c8810ad6 0x296a2d2c2f50e16 0x1c94320816582ca 0xac4408862d0d0e)) (q (w 0x18b63c282870fde 0x18b417a817d07e5 0x1d0c3c288211102 0x220418f866087e7) (w 0x186c06c87988c5b 0x176c2aa848a81b3 0x10b2245c5f30bea 0x122c3b4470b86da)))) (q (q (q (w 0x18f4461888c9283 0xb324a1ca89049a 0x3b24adc0ed0cee 0x36c0ac88b10c76) (w 0x126c3b48973862a 0x21ac505827092eb 0x3b431e863b1186 0x262612b80d502c2)) (q (w 0x126c16882f50e96 0xfbc03b8090932b 0x1934319805700c6 0xdf42068533134e) (w 0x10fc21d83130366 0x21ac45886fd0c6a 0x3b431d863f10de 0x262416f82d50192))) (q (q (w 0x5bc0b9874b0e62 0x126c42b881702a2 0x122c06a813504ae 0x9ac15a40578f3a) (w 0x25d44ca805680c7 0x161c138405790a6 0x230c435843b1106 0x9f403bc63d0c76)) (q (w 0x28244e24091819e 0xfbe2d0837d885a 0x1eea03bc07701d9 0x18ce3f3840d8546) (w 0x26243f3405780ae 0x1d2c3dd86358546 0x193624d82d105ea 0x1da4558849b12e5))))) (q (q (q (q (w 0xc4c53249738f76 0x23cc45886fd0002 0xb7c16a80ed0c76 0x126c42b863502c2) (w 0xa8c3f380d509ee 0x18d60b7848a8003 0x18d43a580010f75 0x1e7402b864d12e6)) (q (w 0x1a1a000c9970c0e 0x36c5118057948a 0x36c48388888c9b 0x16b446e4889862a) (w 0x1a244358828920f 0x20a62e687090dfe 0x1f24b9c05b0e61 0xaa43dd407d808e))) (q (q (w 0x430387d1132e 0x10c400489c48003 0x1602054c0a904d2 0x1ce2134c55503fa) (w 0x2f421849759312 0x5c0068013069a 0x26262ac83610762 0x22221bec37d0bdd)) (q (w 0x19324cac75106ee 0x1d4439c864d862a 0x16944ca87b49333 0x169621a89151332) (w 0x169448ac2a50f49 0x8544d388f28b4b 0x21bc37e88b10ab6 0x3b431e863b1186)))) (q (q (w 0xb7c16a80d50192 0x1ce43d9897502c2 0x95c21a89090f6e 0x122a064c2870006) (w 0x3240b782f50ede 0x1e8c1db85a5122a 0x182c3fa40c98002 0xb7e30587f685ab)) (q (w 0xdf2064c0c9124d 0xdf62cb859b0b9e 0x762133c2670735 0x6a44f886c10bf6) (w 0x126c26b851d06ee 0xabc4d682d501aa 0x76600080c9054e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139104864706647),(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(13,66527433515093),(17,74357498236005668575559814),(18,515044718053547161499015979150),(20,846764701413228677),(22,810742502202318997),(24,76472380379399643330322532),(28,16979255381),(29,125355600846953),(31,13208337187768711176199),(32,25300303880),(33,15237470023728966852612),(37,153935990202390),(43,170976138731542),(49,136351657033781),(50,1265541735216627734),(52,76471494859125663271723153),(53,62871706577752443885592712),(56,549707643026093256057979797638),(59,3468379732013882802198),(62,4422080338314966267830386014953607),(66,9335083939422497161373),(69,16644374593),(72,3468379732013882794013),(73,1121523314164293729),(76,12886278269),(81,15384953880132746133523),(84,586852495252247117753956597939),(87,117661972979867),(88,7748447747163028619411),(95,116560313417877),(96,1071984270166769830),(100,1139509673046319191),(105,1139547610292060348),(108,983027757818548724375283187716),(111,212945636025492529259076435972),(114,1013431975841890449),(126,389329884951174371177438964367626783047694),(128,74357498236005667501957255),(135,232751467765222564116929134614),(136,9335065929974206136480),(138,126035018141778574823579701),(142,238046415077393),(146,837758051981418645),(148,9076798002144061571207),(151,609136625549358421578226147490),(152,126457663250599),(153,4990022473165680938140083596443780),(155,1130507972356915350),(159,1062977070509138065),(173,7563957791726800871560),(177,16711999704),(178,153935990145041),(181,129757876101284),(193,51177630859696522518938014279056539652),(194,139101979811997),(195,218259904036963),(196,1121518367436087446),(197,9187550532977523703905),(205,1062977069301235887),(206,93098061459272188503171076),(212,1540284404713701431),(213,105565196656692),(214,1026919682631049348),(218,886453928013460644046087569414),(219,1324114368627269638),(224,8560329705974398263431),(228,819750800968704134),(231,3481929),(235,8597119579990615269518),(236,76472970616627471141494837),(240,1806001728584532012),(242,105565935476894),(244,9335092945522240274589),(246,102266259734690),(248,3969701444668359264244805556172129060753260593),(253,9150598493085333971064),(255,9335083931727190958242),(256,1139538264443338925),(257,1387155418031472676),(263,108210298305266000844955695),(265,1013428677374501023),(267,1396146124410445839),(268,1396180210076278806),(269,93096623225803162780139573),(271,128452426897000134244352014),(275,2810165),(278,391859900516835359),(282,116562259910788),(283,19949084011750378241654793),(284,9335097462318624678057),(286,869296994543485073),(291,1787965339640979460),(294,423386199232094239),(298,136902083084340),(300,3800421137435417001991),(302,170428463505427),(304,107598678076773038304157764),(305,5071174397523272421231499501068471),(307,3837283093786831011848),(308,1139541561568633005),(310,169328817643556),(314,2352987313126665153439488146645004),(315,16980418748),(316,1751936540138848260),(317,30240126795807),(318,153933708501014),(328,136354475212865),(329,9187514498681872752846),(330,9076811516241478590614),(351,7084410015749225414812),(354,100067639189659),(355,1265558228562272309),(357,1639378441399271468),(358,1387175209710575669),(359,108313439338637),(362,125357211287649),(364,8194856082979735404887902930714630),(367,126456722931809),(370,307041168638452088749129244700),(371,869298643609600157),(373,1139514621721690274),(374,139105000005837),(379,16980025517),(381,76473265998789105920868520),(384,11363577191111229612061),(385,11437445232199360462895),(386,35737819324447),(388,1031443076219117701),(390,12101532540045724098568),(392,76473634929149937316020381),(395,869299743725289634),(396,869299742987010207),(400,860288145685758111),(401,1013430327178428575),(402,1842008532686258180),(403,1121523316177813670),(405,153935990464534),(406,8486529217774857560160),(409,1139540462594072772),(415,8302034751047723122833),(416,32039855016569794759639046),(419,9187491976835109216406),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(425,139103590449321),(430,9335097462319832473769),(432,1031444175731146949),(435,8412697199442136760468),(436,125358554316997),(437,116561924366468),(438,125358017388676),(439,125358554259588),(446,1139547611500150997),(447,9335119960524411125919),(449,9335178488075764588690),(451,626472924034028551459130548372),(452,126457663250566),(453,126458200121478),(454,123708951290016),(459,9076798003793396162710),(463,1139510223205400738),(464,206716307046485),(465,15053020595190753755202),(467,923326993851793540),(469,932334193106534532),(471,986377388634980484),(472,119860593524899),(474,15385052987366054699085),(475,1139547610291798184),(476,13134604256868827963460),(477,7121298999747663904928),(489,13208337187768711651407),(491,123709555335328),(503,1130533813900476629),(505,2821379144015471670174302033219156784753901590),(518,136352395354232),(520,14757800630218742456338),(526,981902380739747986),(528,197370458308712),(529,186923151433796),(532,7932955736241568268438),(533,16980590653),(539,123709488275589),(544,1008928925903593630),(545,1396146124611698710),(546,1108009767241474203),(548,468418346275307528),(549,139103590228131),(551,999917878962077846),(554,11363577191111095369757),(562,9150593984538508673172),(564,16913006713),(566,1540278906820018231),(567,12986944727088527310875),(569,139104999710893),(570,1044962122311065775),(571,1062977069368484009),(575,119688268305299409180672066),(581,9334921799390081581215),(584,126459139006569),(586,32039670540121858879045636),(587,14610298741271156064322),(588,391859900516810783),(590,8302007725051912388767),(591,9076820523440733208726),(593,16980402364),(594,188022595969055),(596,18790744081),(606,864791189852258327),(613,1139534415481462938),(616,31435797993673398306619428),(620,119860593524904),(622,15436906723),(624,102762974766786574360920101),(626,107598678058758090038738980),(628,118761551274131),(629,139102516584605),(636,20736819208),(639,13208364209916567371863),(640,206716307046453),(642,131407277514886),(643,113260906021007),(644,8560320698775009263749),(648,118761551470739),(650,423386198426517526),(665,14905446626656480772125),(668,18791014417),(669,1648378493358686254),(671,16980476123),(672,1387247788820561973),(673,287234733948715503539704086596),(674,138551350796352),(675,1071986468787191953),(677,1387175209375014948),(683,391859901523484704),(685,1387164214124494853),(687,1135037413527748780),(691,1387155418165714980),(696,131407076245678),(714,15643388477438490722354),(716,1612349146651205719),(718,9335124485015967522982),(721,2416911),(723,5132024103725868975535863119396984),(751,138555311210682),(753,1121518367436087431),(754,117277168147375130702946308),(763,170427993727007),(775,1108012515215138985),(778,26297162157928486757777430),(779,626468995062080380993931813032),(780,1769950938648330244),(781,1787965337157812228),(782,27917549576),(783,1751958533056086060),(784,1823994134176776196),(785,9224412492627606724791),(786,3514711),(787,123709957996577),(788,3514653),(789,3547445),(790,9334921785096296194205),(793,136352394838070),(794,9334921799390081573021),(795,626468995062089370050976153762),(796,153933775626259),(800,3514649),(801,3547417),(804,3416349),(806,391843407708020765),(807,3547421),(809,3514655),(810,3547423),(811,8191210140077751648279),(812,4464503925738563887157),(815,139103590228132),(816,9334921800489593208989),(817,138555109081153),(818,9334903781686459678748),(819,9076843046387410395302),(820,1783483730447679532),(821,14942340130748496445506),(822,1819512527466643500),(823,609136625549358421578226122914),(824,15385134060406556999730),(825,68009715161141307633746065),(827,2531609),(828,3449141),(831,62871263824369476659413128),(832,4706083583113257583045430704406660),(836,3547447),(837,65289853518020263967604868),(838,9187514495383337353363),(841,1387155418501308469),(842,1139529467276435661),(843,4280108543696695754774),(845,53330005368863),(846,3514697),(847,15938536382617843548210),(848,14610298737421724516418),(849,15790962430028167135282),(850,1026940575633997924),(851,954843394345042004),(852,864771401797632064),(853,1134987379439861884),(855,11275468809),(856,3449173),(858,3514709),(860,4280108546445609181239),(863,136903627808937),(865,9334921800490532733085),(866,1013416030306050078),(867,963850593599782998),(869,819735405523927094),(871,1035947774888738918),(873,9335160511064878760114),(874,3481957),(877,3383655),(879,3137895),(880,3481959),(883,37480722203628425615786021),(887,1008886589873487968),(888,139102919524565),(889,15237560107816880586802),(890,30830043577577798159613956),(891,1117012568181407864),(892,8560329705973257527462),(893,574474000446768720772995268740),(894,15237433991081509568534),(897,1013428677844263072),(898,1040449725315408017),(901,8412688192243150454916),(902,136904768684247),(903,136903694934185),(905,3383679),(906,70126220933327874010955926),(907,1873554624960036872),(913,981901280825409620),(922,86871887847441),(926,70126220951341721758015622),(928,1013431975909269661),(940,69823657410009289765077124),(941,711649014467035166),(950,1062977070844739758),(952,1878047778421571637),(954,116561924366501),(956,9335115477814028288157),(958,544992733543440434),(959,869296994543542434),(960,125358553636981),(961,1139538264174731440),(963,4464580486932766097461),(965,31435797993682746101760036),(967,8560329707623531487365),(969,16980475965),(970,1116992224732577846),(971,139102919237789),(972,119998505593084561080893444),(973,136902084042816),(975,139101979844796),(981,1026907584580100126),(988,235303609466984),(993,123709957595281),(994,1026920778719633462),(998,107605761662526139790696453),(1003,71939646596776409890603142),(1004,1026937271394050132),(1014,138553766912117),(1021,126457663250575),(1024,1121531562716569813),(1025,123709958062287),(1026,1139538263033880752),(1027,125356406153333),(1029,1026919679208005684),(1030,125358352932996),(1031,1135032458745421929),(1032,1396151622304178198),(1033,186923755413586),(1034,1139514621720789020),(1036,1116972980930379896),(1038,154487558414404),(1044,299616552193177004301131112470),(1051,981902380337037398),(1057,1008926177124515936),(1062,1540282755446358035),(1068,13134604256868827963477),(1069,153935319138323),(1071,1540287703718486098),(1072,1540282755446382614),(1073,3416421),(1074,124825354434387696456613892),(1075,3468379737510031573000),(1076,1387155418501275701),(1077,3383639),(1078,64381941429492603098791988),(1079,3383607),(1080,2287643984012358369288),(1081,1265545583842967574),(1082,279253417023766550),(1083,131401304367238),(1084,153937466810400),(1085,414377899525931016),(1086,139100838805666),(1087,1265559328409444405),(1088,139099899183261),(1089,1540282755446104086),(1090,1139540462594072724),(1091,1396149973036736534),(1092,3468379737511575330847),(1093,2924825),(1094,1387154319325175837),(1095,4807503072373864407717360199565472),(1096,1067469668241670228),(1097,16980566252),(1098,9297884160865784561694),(1099,13208364209916567396422),(1100,9150310206077084893214),(1101,2531613),(1102,11400380605617169367072),(1103,136902083084342),(1104,864790645599371318),(1105,8301899612812734611484),(1106,8781695141208258961583),(1107,3416405),(1108,76471679389618445088997536),(1109,2352987320683521518265183074754572),(1110,1540287703248683030),(1111,322626069924374482562647508875828912242848),(1112,1860038328989499447),(1113,886440028281417914968601043031),(1114,138555109081185),(1115,139104999710901),(1116,3088693),(1117,118761685950612),(1118,123709957578897),(1119,139104999612573),(1120,9261373529272213880982),(1121,3416373),(1122,16980222140),(1123,1396163717603188789),(1124,3136315825087020679204),(1125,1139523968040353846),(1126,423386195876298759),(1127,1071983718196240553),(1128,16980082797),(1129,123708950970527),(1130,11400358071124277542924),(1131,1531287650685190195),(1132,123158188204128),(1133,67103463383179566070808718),(1134,544999333565825046),(1135,1139538263033618601),(1136,9335052420825128099997),(1137,136904768807128),(1138,1396151622304153638),(1139,3800484194429417340950),(1140,9076816018191838306482),(1141,1387172462475051061),(1142,436895897662758920),(1143,31133566489222998084861974),(1144,9224371956382669463709),(1146,1396149973036736550),(1147,62871706505693199774892168),(1148,1139514621251829917),(1149,12544222866021097578525),(1150,7674633752569565028488),(1151,1026926273861558336),(1152,869291495843684413),(1153,1540340484101824594),(1154,136904768676053),(1155,544992736294731798),(1157,1062963875161702575),(1158,1400683259813601330),(1159,869298093920936096),(1160,1008892084880941089),(1161,9298230997419579277484),(1163,1026919676791791668),(1164,1026920776303419446),(1165,981897982156111924),(1166,8412674679794597789828),(1167,18791604256),(1168,1044961022799618212),(1169,1697914239492603912),(1170,117661570228358),(1171,12886278241),(1172,105563586043937),(1173,18790744069),(1174,138553498476640),(1175,116561118240852),(1176,130857454641328),(1177,8523404687681584226503),(1178,188023401275423),(1179,124825649627337670324174870),(1180,586846752337671730751123243076),(1181,35062058885134777674276886),(1182,74357239914028594649227462),(1183,9076811514592278274246),(1184,626472620400508504360801468446),(1185,3468379734762661863453),(1186,12544812896396356763712),(1187,287234733948715503539032981512),(1188,123709957972128),(1189,1013430327178879136),(1190,123709488275652),(1191,139105000005820),(1192,138552827387990),(1193,138552693170260),(1194,138550679904310),(1195,18790662151),(1196,8560320698771720708229),(1197,4464382312055480516630),(1198,129757876101316),(1199,1121495274603675700),(1200,1071984269764190384),(1201,18791194631),(1202,9076816013242291151026),(1203,1139531116677685405),(1204,138550545686580),(1205,1139516821281816738),(1206,9076870068535266418886),(1207,76473634933671680831619234),(1208,103374594950228149008785430),(1209,136349106503689),(1211,1387177408733831221),(1212,9150589481488032718968),(1213,981897982156210240),(1214,1396149973036711967),(1215,107598678058756990325923876),(1216,9150553421901131186296),(1217,4464634540571238776840),(1218,107598678076773038438522948),(1219,37480722217145821701881900),(1220,626469297182805273467113865372),(1221,881448370657337264750505599044),(1222,16980590701),(1223,108312969494662),(1224,74357461157846294518423702),(1225,1878056575655444533),(1227,16644571233),(1229,869299194304913553),(1230,1026940575633998021),(1231,1720506457483100222),(1232,129669839200710774659653654),(1233,1013429776952729733),(1234,1261055728781877256),(1235,421967749342159459622661963987299036446724),(1236,609136625549358421578964369570),(1237,106115355779234),(1238,105565330874422),(1239,1071983720276615337),(1240,136903627808916),(1241,139101979713693),(1242,8228216242957416915008),(1243,71939646596761015184359593),(1245,626473529050426283464194359458),(1247,7674633752569565028492),(1248,117660629868630),(1249,1396151622304153631),(1250,130307430326404),(1251,1477290084553752584),(1252,11437445226701466550279),(1254,262470492037476332790507159556),(1255,16980590821),(1256,16912810049),(1257,12101532542245754421256),(1258,15033761913),(1260,609136020532996765652402487430),(1261,999917878961954963),(1262,126455112474729),(1263,1044961022799421613),(1266,1121526065091354820),(1267,9076770979996407218326),(1268,186923755470933),(1269,1540287703718486038),(1270,1121527164602982497),(1271,981897982156128310),(1272,272378244514564324466885181462),(1273,16980476083),(1274,549710667369995814319500083332),(1275,123709488275604),(1276,881516070945989070249781796932),(1278,3088695),(1279,74357461301979076927676551),(1280,864795044384989340),(1281,4279914870218672046102),(1282,9335097462319832539309),(1283,136904768757975),(1284,118761551708293),(1286,8560320698774942154901),(1287,1531277205324726301),(1288,153933574184968),(1289,436895897662758934),(1290,131406002446470),(1291,1139538264443338916),(1292,1400683261625802774),(1294,959382182505652357),(1295,68009715161149554038136982),(1296,1121520016569286804),(1297,1396163717401862197),(1298,70126147164364328817426564),(1299,1013431976445862045),(1300,188022327492639),(1301,9076870068535266394151),(1302,1387212596864000050),(1303,11364333897557547065394),(1304,8707908163813707849909),(1305,1139546510713200772),(1306,117661570228361),(1307,1396149973036736543),(1308,16979435581),(1309,123709957603473),(1310,15033958525),(1312,9076770979996205965462),(1313,1013428677843878047),(1315,139104127328388),(1316,8523368657784919343254),(1317,139104060186781),(1319,139104999710877),(1321,1013428677374386321),(1325,153933775552529),(1326,71335183677961894102401192),(1327,1697904892972613687),(1330,32040297616812779986280454),(1332,846853755896566498179435610134),(1333,138553498501185),(1334,105565196853300),(1335,1135026966690889852),(1336,1044961022799356068),(1338,139103590424733),(1339,125909249401001),(1341,7121262956101197283358),(1342,1139538264443093156),(1344,1540278906819895303),(1345,1040457421158785193),(1346,102266461036706),(1350,123157382897716),(1351,4464634540574929838109),(1353,8302039248048468779060),(1355,70126147164364328347664516),(1357,123709957988512),(1362,626473529050426283463456137378),(1363,9334903780586948034588),(1365,8449563661043385049253),(1366,123709555318944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd822cdc92901d9 0x16964e783530bb2 0x1b04321859b010a 0x112c06a83770352) (w 0xa9c15789ad03b2 0x76a0d4c0010192 0x6f41a581ad008e 0x2dc05981e30476)) (q (w 0x6b61c388810622 0xd840ecc5d9139d 0x15344f689e50ad2 0x2194461855a870f) (w 0x166c466863d0c76 0x6b424d82571252 0xb54305877b097a 0x6a416f85bd070e))) (q (q (w 0xa9c15789ad0a6a 0xabc0d580010192 0x1e6a064c0010192 0x430581a98556) (w 0x182c3cd40018192 0x6ae00b80bc8193 0x60a0d6c0010f61 0x82c0cb818392c6)) (q (w 0x122c168896b04da 0x2a3c3a887cd02ee 0x14843db876f0f52 0x220418d866085bf) (w 0x218c16f873902fa 0x1c2438086430c56 0x1eec15a85210b9a 0xfec26c42b58ede)))) (q (q (q (w 0xb7e26983d70de2 0x1eec3d988070569 0x340d542b5835a 0xf5c37883fb06ce) (w 0x6ae17a833909a6 0xc6e2fa83ef0be5 0xad43d141ab8356 0xfbe2d0842c856b)) (q (w 0x1732048c4ab0121 0xf842c0449b9246 0x10c22cdc3f51536 0x1d3a016c4f3005a) (w 0x25ac218c737151e 0x166c2c081770ada 0x10c22cdc5b107ea 0x166c19d89ab11a6))) (q (q (w 0x242a19dc2e90b62 0x10c6174896b1356 0x10c43ce833b0ee5 0x1464016836107ea) (w 0x167c2d085d914ba 0x1ec42fa85ef05e6 0x415a854d1496 0xc644cd402d856e)) (q (w 0x54c0ae87610e52 0xc5441442b58f1a 0x5dc46942b78956 0x160c28c82b70ea2) (w 0x3542d683f50ada 0x13643d2839f1356 0x176c17b876f0f66 0xada19dc8b70bb2))))) (q (q (q (q (w 0x5dc24540db81b6 0x3400b83b10eb6 0xa7419d42b78026 0xb417785f50aa6) (w 0x22644a0433b835a 0x1eea2cdc79d0652 0x12dc0a7433b8676 0x18243d3414f8112)) (q (w 0xcee3dd833b0b9f 0xcec13b82ef0b9d 0x21f2016c7bb005a 0x95c3ef433b92d6) (w 0x6f40dc832d0efa 0x1d8418c80890466 0x154c421856d0122 0x17cc2f7874705a2))) (q (q (w 0x11942d08415149e 0xcec0f1824f086a 0x119642287cb0f1a 0x173e12b85210ef9) (w 0xb4415a852111b9 0x78c2d680d50b9e 0x1f7a15ac78d0676 0x1f2c41e82b50546)) (q (w 0x1464333832c856b 0x1bbc3ef80db0376 0x128c15187610b2e 0x18d452780b70166) (w 0x119415a874705ea 0xcec422883d0b5a 0x401682a90f1a 0x2ce000884511b2)))) (q (q (q (w 0xd74542819b03d9 0x14c42a6859f0bb6 0x93c0cd896a856b 0xad44a788d90337) (w 0x2cc2a685310b4a 0xb4000878d108a 0xcb62ec8a2e8167 0x5c15b82f50179)) (q (w 0x160215bc367001a 0xcb415b855307f6 0x2a42d4432d849e 0x2a62ec84150bde) (w 0xadc2a98a2d0be9 0x15ac26e85c90152 0x1404384862b065a 0x79c21a80db04ae))) (q (q (w 0xade14388070676 0x2a4a196c15d14b5 0x28ec03f81d70f06 0x1cec196871d0802) (w 0x190c0bb831f0cc2 0x173406d87090ea6 0x75e19d824f01aa 0x75a232c2d10599)) (q (w 0x232a15bc807056e 0x1f340c145cf8cca 0x122c168826d032e 0x173c547875514f6) (w 0x1c04321862b10c6 0xc3f285010e12 0x1f8419d820b0652 0xa8c40382b70f7e)))))) (q (q (q (q (q (w 0x12c451d872a8307 0x256c3b1815102ba 0x17cc3a482d10122 0x1a9406a85d9149e) (w 0x93c28c87830a42 0xa8c0c1880b0f8a 0xaa401680b30002 0x13fc3b24183805a)) (q (w 0x8cc21d80890b1e 0xbfc2fe85fb035e 0x21ac36d8a23051e 0x1c2437f80d50d12) (w 0x75c06d850104ae 0xfd42c1852b0a32 0x75e19d856d049e 0x24d43aa8a7b11a5))) (q (q (w 0x1f8c28086ff10d6 0x201c15181d70f7e 0x160c29585190002 0x93c19d856d07ea) (w 0x2cc01681830552 0xcf4168877c8307 0x288c3a782ff02ee 0x1c2434480db04ae)) (q (w 0xa8c3bb85210a02 0x1e442d6824f0ee6 0x2cc01681830552 0x75e25588888307) (w 0x1cc433e86410659 0x1d2c119807f04e2 0x166c316831f05a2 0x6bc0eb88990ed2)))) (q (q (q (w 0xcec19488ef06ee 0x95c06a85b90f3a 0x28d40038680856f 0x14ac0de80c1124a) (w 0x93c21a82b710a6 0x1e7419d81e3109e 0x226426741e38fa2 0x1bdc0eb849307f6)) (q (w 0x2a426b837713e2 0x15ac26e88530b92 0x213c19481e30ac2 0xa8c3f380d503ce) (w 0x1f4421a879d0676 0x78c2b984ce8153 0x193444c876903f6 0x176452785ef0e96))) (q (q (w 0x2a428c87830dee 0xa8c3f3824f0652 0xadc42940a98fa2 0xfd42b685830a56) (w 0xa8c3e887e70152 0x1e7419d884f049e 0xb400081830552 0x154c1b340a98166)) (q (w 0x13220c1c6f1110a 0x2d448e41e387f6 0x237215bc10d0012 0xb321b3c5ad01aa) (w 0x122e28087090c56 0x22042cdc5c50c1d 0x10fc39f87f706e2 0x33c04889350b93))))) (q (q (q (q (w 0x1dec24984b10eae 0x173e2ec85f305a2 0x22bc3ab89350fed 0xbf40dc8105024e) (w 0x173c23c82c103da 0x1554168848b0faa 0x176420a85ef0be6 0x1bfc435877b086a)) (q (w 0x1fd429087c10a02 0x15842cc87f68917 0x2a143c185810a56 0x154c1fd85ef0bb6) (w 0x1bfc36d848b12f6 0x1fd43bd85210a02 0x36c450448b8f82 0x173e3fa85210b5a))) (q (q (w 0x5440ae8a3b0e41 0x18b41b388a08c5b 0x1cfc2e787570962 0xd9e3fa852109d6) (w 0x15843fb84210b31 0xfec3c185810a56 0x14841b3897b0aa6 0xe7c11d87f50b5a)) (q (w 0x182424582f70ef6 0xf9c03e838a86cf 0x10861c583e680fb 0x1fda245ca090e15) (w 0x36c49a87d5119e 0x12dc1f083db0eae 0x173e28086ff10d6 0x2a3c06785c90fa9)))) (q (q (q (w 0x1dec25580db126a 0x36e28086ff10d6 0x1d5c0ba84a90e41 0x173c54d815101b6) (w 0x1f0428087090c86 0x36e3fa85210b5a 0xf407c80f71399 0x4f409c835b06aa)) (q (w 0x195443185fb09c6 0x1b0435d88e713e2 0x12ac49a80cf02a6 0x173207bc37709ae) (w 0xbfc19087d514be 0xf9c1c581bb0466 0x3dc3ab84b70112 0x152429587f706ee))) (q (q (w 0x8ec2b685810b06 0x13ac17b839f0e7e 0xf3c21a852101b6 0x1fac3fc877b07ea) (w 0xd9c30487f50b5a 0x1764215807681b7 0x1da425f8157019e 0x1f9a03bc493086a)) (q (w 0x27c406180d5026e 0x135c1bb822f0456 0x146429588530ae2 0x2a142c085850ac2) (w 0x154c1fd85ef0bb6 0x1e74249807703f6 0x166c3f34077909e 0xdc41bb88b110a6))))))) (q (q (q (q (q (q (w 0x16c4d288670c76 0x1d2c44088bd0e62 0x12ac18580cf1286 0xbf207cc79d02ae) (w 0x17bc2f982c10aaa 0x4de2ec841508f2 0x237c134852b0ae1 0x17bc50085db03da)) (q (w 0x1bdc2a983fb0bea 0x1bda09bc79d026e 0x4dc47081711292 0x1f4403b80f90ed2) (w 0x296c39840778ffa 0x195409e8073004a 0x214c49a86c10c86 0xc2c3a5815f0a56))) (q (q (w 0xddc4f84025819e 0x214c26b851d026f 0x942c185610ad6 0xea437884c7098a) (w 0x213c3b484bf019e 0x8ec27584350ffa 0x1dc17b879d073e 0xb405980a901b6)) (q (w 0x3543ca41398926 0x214c26b837713e2 0x160428c852b0ac2 0x7ec2a983fb0f06) (w 0x8ec42784930272 0x1dc17b879d073e 0xb405980a901b6 0x105415b84788273)))) (q (q (q (w 0x4da0ddc6f70bb2 0x14ac2b0885309ae 0xfec3c185810a32 0x12ac06781bb0aa6) (w 0x79c275884f0ed2 0xbdc3ce839f0476 0x1f9c06a8266826f 0x1004398829f00b6)) (q (w 0xc1c43841bb87d2 0x6bc0dc87e701aa 0x514398823300b6 0x214a115c1750286) (w 0x99e1b88377136e 0x6bc429827f111d 0xc1c0dd88710a3a 0x16c3f3826701aa))) (q (q (w 0x28ec2ba8731053e 0x79c21a822b099e 0xbdc3ce839f0476 0x35408e86e48377) (w 0x135c28e84ff0e62 0xa7c42981750fce 0x15842b9856b099e 0x11e42f785f30376)) (q (w 0x1e741cf85d9082a 0x13ac3a5815f05ee 0xf3450e806c823b 0x1b8c34e839906a2) (w 0x135c1bb84ff00b6 0x15840ba88530e62 0x133c28c852b0b42 0xfec3c185ef0b02))))) (q (q (q (q (w 0x4dc08e86f70aa6 0xbdc1cf823b0272 0x213c3ce807709d6 0xb405980db0ffa) (w 0xddc28a406d8152 0x8ec2c1852b10a6 0x55c4a1874b1102 0x12dc1f08769019e)) (q (w 0x1f441fa87fd0926 0x17e444b40778f3a 0x47628e837710be 0x15a42d389030181) (w 0x22cc08e88530a56 0x223413882570fce 0x18ec461886b0db6 0x1cc416d85390c7a))) (q (q (w 0x1da40b881750e96 0x16e403b8a9b01f2 0x1b43fe884f0fa2 0xb405980a901b6) (w 0x1d42d181b480ef 0x23c4e1813d007a 0x60434486550dc2 0x239c2c486c10d7a)) (q (w 0x33c07b8935004a 0x124c25b87690616 0xf3c1d28857102e 0x1ff43a5815f07ea) (w 0x214c1bb84d70a32 0x20c03e40258a56 0x24da01ec3ad074a 0x3c4433863b0bf2)))) (q (q (q (w 0x53c19087e701aa 0x8ac1f3838b009e 0x1cc40c0805b0112 0xddc0128a9b007a) (w 0x1464295854910a6 0x15b40af85830b02 0xe7c3a5820b0476 0x10d403b84eb05ee)) (q (w 0x36c3fe884f0f3a 0x1b41fa80a9005a 0xad42d240258166 0x9401ec44b139e) (w 0x29405e4025805a 0x1b64868a22805b 0x9403ac2af0f61 0x17e421f40778002))) (q (q (w 0x1a1437083770b32 0x9c203ec6870c4a 0x1a1c46186410656 0x16e412b8a230d06) (w 0xc1c00080d50f96 0x6b43f9883d055a 0x1de000802500ee 0x20e3ef82a70f61)) (q (w 0x1de000802500ee 0x3540af887f01d9 0xaac15783b6811f 0x167c51840a98fe6) (w 0x15344e78277076e 0xab43e540b38a5e 0x1f7c0428747011e 0x2a40d682a70b4a)))))) (q (q (q (q (q (w 0x1dc000878d004a 0x117c0d587a68003 0xfba03bc0250002 0x2ec2fa85f3138a) (w 0x6a403b40858502 0x25c38d4077804a 0x9c01583e300b6 0xd444e284c9128e)) (q (w 0x10cc1fa85490aee 0x1d42047c183110a 0x101424984b7049a 0x15d424584d90992) (w 0x1602054c6f10aa6 0xe9434a81fd0ae2 0x176c500848b05fa 0x17d42f7812b0b42))) (q (q (w 0xb7c1bb808f0152 0xdf42e884d70652 0x1ed42dc845f02c6 0x1dc3d1845f02c6) (w 0x84a047c0250002 0xf8c04b40a987ea 0xb3c2648181004e 0xf5c0548577138a)) (q (w 0x60c442843307ea 0x23c275808505ee 0xdf42e880770652 0x1ecc012800108be) (w 0x117c1be85d10a6a 0x2002013c0250002 0x1de29789cf0b2e 0x2161b089890665)))) (q (q (q (w 0xbb400983b10699 0x10b427483090b42 0x9a042c361010a 0x9e012800100ee) (w 0x20042cb89cf06f9 0x9400080270a32 0x401c87ac8003 0x181c41582af004b)) (q (w 0x24bc00080391042 0x9e01c80011042 0x1fba03bc3f50939 0x17ec49b408f8c12) (w 0x1bfc06a837714be 0x17f43e680428153 0x1a2431588631446 0x1c2438086ff0152))) (q (q (w 0x1fbc15487c70a02 0x148401c80010c12 0x182415187ee8153 0xe400080a90fb6) (w 0x208c4158781004a 0xe7a054c0390002 0x1f440840db85ee 0x1f6c41182af0fde)) (q (w 0x1f60008039054e 0x1fbc16d890d1021 0x20942de82af07e6 0x1f6c12b80d500fa) (w 0x9ac2608535054e 0xe400088230b72 0x1f415687c680fb 0x2a401280390002))))) (q (q (q (q (w 0x14fc391407d804e 0x93c3c1858507ea 0x1f401c854d0a62 0x23c0008025004e) (w 0x197a013c0010072 0x2a62c3826f032a 0x5ac07bc1cb064d 0x22b421e882506e2)) (q (w 0x230c31282d10152 0x2244341868701a6 0x35415787ef1022 0xa9c3e387db04ae) (w 0x94013882b055a 0xe42f0807d09be 0xbd431a40018002 0x9dc2cf8616804b))) (q (q (w 0x7b2013c54d139e 0xd1421c407d8482 0x205455340a98686 0x1e6406b80d881f3) (w 0x366299827081af 0x4761e283c309d9 0x21ac37e84fb087d 0x4e628f87ce826f)) (q (w 0x21320a7c6c50f4d 0xa242814183881e 0x18620d4c6db126e 0x18820d6c65d1256) (w 0x79c06d41b59256 0x116422641bb83d6 0x1042e641cb8826 0x79e2b4896c8083)))) (q (q (q (w 0x19a0fec8eb0849 0x12ec1c442138782 0x722115c45108a6 0x726287850d00a2) (w 0x90632086b51341 0x2ac16081270219 0x99e2f9824d8282 0x150a134c6f11055)) (q (w 0xd5c28e84d70a92 0x213c2f788530b6e 0x113c4e785c306e2 0x20e42658141072e) (w 0xfa42ec82690072 0x14e2134c4cd0992 0xd5c28e89851116 0x1c9c41988310b6e))) (q (q (w 0x273c2ba870d0fe2 0x17642f7854902c6 0x1c34378881e84df 0x17642f7826f0aea) (w 0x1324134800104df 0x9a6266817502ee 0x50422783710935 0x16c3c087d90996)) (q (w 0x1bc44e78725103e 0x9a400083e90bb2 0xa2626484cd02ea 0x20c402d85210081) (w 0x440f642b78b5e 0x170c09883890466 0x4c61d68397089e 0x4c4167c2b70e4d)))))))) (q (q (q (q (q (q (q (w 0x50c4e785790ae6 0x40848141028a 0x5d4144815104d2 0x17cc10284c9099a) (w 0xada098c5d90bde 0x4c42658727139e 0x54413480010bb2 0x4c626681750512)) (q (w 0x23720a0c1eb0219 0x49c2f94143819a 0x113c0078388824f 0x17cc160824d021a) (w 0x51630487f0821b 0x176426681270995 0x49c01c82ce824f 0x4c426681510302))) (q (q (w 0x132420085d9139e 0x15cc14c850e84d3 0x3ac25185f50aea 0xe5c09480ab049a) (w 0x1064265810d0b86 0x4c426485d9075a 0x1122126c4cd02fa 0x20c402d852106ae)) (q (w 0x1004134824d0e4e 0x13340a885d9139e 0x93601c84c907d2 0x4342e18267072d) (w 0x4c426685d9075a 0x9ba086c1270996 0x17642f984010672 0x1324266810d1072)))) (q (q (q (w 0x17ca093c24d0072 0x440f424d8672 0x182400087f084cf 0x11e4160812484d3) (w 0x99c2ec8415085e 0x13342ec810d0be6 0x23a086c1270262 0x23e2ec85f305ea)) (q (w 0x9a2092c9cf0fb1 0x17640478459149e 0x273c418408f821a 0xa8c3d741278a42) (w 0x1df412b87dd0263 0xb0410282fd024e 0x17cc2f7847905a2 0x176440f87c9082a))) (q (q (w 0x9a2093c001011e 0x49e2ec8127116e 0x16c392817f1475 0x22dc3e385b10082) (w 0x49609286090fde 0x57426784010e49 0x11643a1812502a2 0x4342ec808f024e)) (q (w 0x49e0ae8040824b 0x5760c881930b51 0xe0a0a0c0150281 0x26440f641918bb2) (w 0xe242398267862e 0x2ac08580ad08ae 0x5f40a08191001e 0x171c26583ad02ee))))) (q (q (q (q (w 0x50625784190bb2 0x1554134c2f30be9 0x115c1c4826704df 0x3c055810b015a) (w 0x10642e383ad0322 0x22a2055c4af0996 0x10a2056c07f047a 0x2b428388770b3a)) (q (w 0x53422b804d0712 0xeb4084831d01d2 0x2aa056c4190b8e 0x132c2ec80ad149e) (w 0x17640ae84af099e 0x2ae0a084190b8e 0x1e22056c05b0e49 0x2ac09840e98002))) (q (q (w 0x10dc34540ab8002 0xec2084c41308b2 0xbd40be879f07ae 0x1e1422c894d0212) (w 0x6aa085c0150f12 0x2a6a098c7af08b2 0x4c43d641418966 0x4ca098c001053a)) (q (w 0x21425981cb13b6 0x171c2098459086e 0x4c43d680ab0f5e 0x4055829d0216) (w 0xd5c4c240ab8546 0x4c61ee85808217 0x982099c2a50819 0x218c2fa84270a92)))) (q (q (q (w 0x1c041688191914e 0xd5c0e5c5cd0f0e 0xec2d787a30f66 0xa8c14e81330156) (w 0xd44315821a847b 0x14642e687870e12 0x17d416882f305f6 0xa74099854d0b5e)) (q (w 0x1e8c05582a3047a 0x1c8a055c2a3053a 0x23d2099c8370072 0xfec48d421b93fa) (w 0xec41a4894c847b 0x268c3918013002e 0x12cc19f426787fa 0x436257810c8513))) (q (q (w 0xade2f785971181 0x1432160c0011169 0xb3e2de84db0a4a 0x2a9216fc3610859) (w 0x2e44fb42ed8a56 0xd2c1a6844c8173 0xbee30286a885e7 0x1f6a17ec6090d51)) (q (w 0x492184c7dd0072 0x149427843178962 0xc864978820863b 0x1b2195c6050fdd) (w 0x2234456406d84ae 0x18f431d88c310d6 0x64c28943338096 0x43e4433f831e)))))) (q (q (q (q (q (w 0x2c00a82fa8687 0x43d042fb8022 0xd562a6816a868b 0x64c0c780110045) (w 0x4400582fc8047 0xdd41ca435b802a 0x1534279436787a6 0x10921c1c193031a)) (q (w 0x181c40c438b8816 0x64c0c68920872b 0x5741d685de8327 0x104c0f585bf0526) (w 0x89e113846c873f 0x7ac1cf84af0bbd 0x5762df841302ba 0x138a0f5c38d1249))) (q (q (w 0xb442c7838d91a2 0xec62578128873f 0xede01c85b310b9 0x294a1e0c00110b9) (w 0x235c22a43c58802 0x12521e9c8a71186 0xe741cc83b506f6 0x89c43443b586ae)) (q (w 0xe040f34227880e 0xf8e2a784ec83cf 0x1540d9806501e1 0x170c1c0893c80cb) (w 0xfbe3eb85828367 0x218c3b8839f084d 0x25721cfc5bb114e 0xe5a1f9c3551556)))) (q (q (q (w 0x136c18e4397895e 0x29c2cb8478863b 0x104c45d8397095e 0x103625a89f4814f) (w 0x282401680a70179 0x29e20c8459085e 0x10ae2a785310b09 0x10ce1fe83f71235)) (q (w 0x201221cc6050f81 0x182c4af443d87fe 0x39c07082f28893 0x1c05e444f8eb2) (w 0x11ce016842e88db 0x10b450489c51495 0x1e8a23cc45b0826 0xfd411e44498892))) (q (q (w 0x126e22e870e847b 0xd0c3d184490f96 0x14bc2e844498fa6 0x58a24ec5bf08ba) (w 0x10e422444a988ba 0x10e415787a28873 0xd0e1a189688873 0xcf21bdc37b0731)) (q (w 0x15ac48944bf85ce 0x7aa178c2e705e2 0x136c167850f00a2 0x7fa028c5bd0a4a) (w 0x10ba0f5c23f12d6 0xb7c1cb81ff814a 0x1e8c0e0878f0032 0x202c2e184db0366))))) (q (q (q (q (w 0x146420984590272 0x79e2e181e68033 0xb3e1b0854f12b9 0x6630380190f95) (w 0xe5e02c80550c35 0x16fc22d84130899 0xfe01f89c8898b 0x1102274c6090fa1)) (q (w 0x181c3e84441874a 0x79e29181e689e7 0x70227dc23d0991 0x29220e0c4db0a4e) (w 0x94c2a344ff870a 0x2de05b886c8a07 0x178c0c480a50695 0x10e42794189898a))) (q (q (w 0x7ce0f984e689e7 0x10e4273ca8d0fa1 0x14fe32080f28a2b 0x16c38e817f0cfd) (w 0x14fc02987a314da 0x3c206875302a6 0xbc1e183c9017a 0x253408b83a50ee6)) (q (w 0x145445d84390fa2 0xb7c40380190f72 0x1f441d48413074a 0x292c536402f8872) (w 0x1f4428a894d078e 0x25a4017873b0872 0x23da017c4390fa2 0x5440aa871d0866)))) (q (q (q (w 0x39c024875311ba 0xea400c80b7008a 0xb7c40381090186 0xe9421c87d10826) (w 0x22ec01780a50752 0x6621c87d1151a 0x246a017c00f08d9 0x13ec024c4af0966)) (q (w 0x29c00c84f30f96 0x29e27987cb022e 0x180427d808f0fa5 0x124053873b083e) (w 0x1f4400c84f30f96 0x59c52d40198872 0x116c22c84e6811f 0x6244d840198032))) (q (q (w 0x29e209845b1412 0x18ac05bc8eb11f5 0x39e36488a70d9a 0x45e26d852706b9) (w 0xae01583c906d5 0x29ba0b3c32d0e39 0x32c30d41898962 0xc1c03640c5818a)) (q (w 0xd762c784d08197 0xa6a058c2990161 0x17140e188a5045e 0x136c50a86f88533) (w 0x13c21e1c41b001e 0x136c131827f152e 0x106c20b85a10012 0xa5c1e1850e84c7))))))) (q (q (q (q (q (q (w 0x98e26d85c504c6 0xa6c1ee80e31249 0xb2400786f90a1e 0x136c12f82630b52) (w 0xa0c506400f8b8a 0x111400780b1016a 0x3e26d85c504c6 0x136c0e189df03d9)) (q (w 0x29c2058c00f002a 0x29414c81ed0506 0x136c007801504be 0x13bc1028284814b) (w 0xa443fe4205834a 0x294102866e84c7 0x171400a800f0162 0x1bba007c25f09b6))) (q (q (w 0x11a442e40a58c16 0x7b420e89648163 0x28342a883ad050a 0x1c0d384ef124a) (w 0x98e30082628507 0xa6417589bb0be5 0x17140e386f9009e 0xa4626d8a0504be)) (q (w 0xa4435380390d8d 0x6341aa4291801e 0xd563008818852f 0xa7413143c38d56) (w 0xf1e14b87a084c7 0x22942b789250df1 0x283414282eb0386 0x136c1488007034e)))) (q (q (q (w 0xf1c058829184be 0xd2a058c29d04c6 0x22940c781c70506 0x136c2e2850f0a1a) (w 0x812131c00f04be 0x97c26d81a5141a 0x13b42b984c8840b 0x107423883a906d6)) (q (w 0x118c05882c90b52 0x1be402782a10536 0x97c26d85c5038e 0xd52141c263001e) (w 0xa0c14ec6ab0542 0x8140f68291001e 0x3423884c88507 0xb0c2b485730b52))) (q (q (w 0xd9414280b108c6 0x13c42778a0d0542 0x17140f68283034e 0x814131825f09b6) (w 0x1be402789248163 0x2c40e1856f0532 0x2c6131825f09b6 0xf1c15086010f39)) (q (w 0x4a058c0b104c7 0x16a420a836107c6 0x2494027829b0592 0x277c0f6825f0a16) (w 0x2c401184db08ea 0xf0a027c5690b8a 0xd22141c1c7034e 0xa0a142c4f10a12))))) (q (q (q (q (w 0x71c142854d0542 0x136c007804f0a26 0x13b42e280b10046 0x144c0e38285131e) (w 0x8c00784db009e 0xa12027c5c50162 0x14340e3834b034e 0x8c00784db0a1e)) (q (w 0x1bba011c5c50162 0x13c01140b18c06 0x6944dd829c8047 0x16a40078285034e) (w 0x136c12f80230826 0x402027c2630b8a 0x32080c5c5070a 0x6961a483650ad2))) (q (q (w 0x13b40d3854d0539 0x7b447481a509e2 0x143419f81c3040a 0x3c12f85c50a26) (w 0x136c0118101009e 0x3447489a8834b 0xd2c0d384f106ca 0x3c12f85c5040a)) (q (w 0xe0426d8101009e 0x2892007c023034a 0x3c005818d0326 0x136c0118101009e) (w 0x1064369400f8a46 0x1eb401c87ae8047 0x20ac01c8838809f 0x6362ae82688203)))) (q (q (q (w 0x64e384864310f1 0x1e3a0d2c5af076d 0x7e410941c38a4e 0x7e60ba8672838f) (w 0xec2102c5b710b1 0x112c15a42138832 0x98e29089d284bf 0x99a085c5b70215)) (q (w 0x16dc4bf426787ee 0xa0e2cb82ec84d3 0xfca142c5c3089d 0x2a406b42918a9a) (w 0x35e2d888dc8153 0x25ba14cc5af11b9 0x344032429d867e 0x254111808c80cb))) (q (q (w 0x147c42a408d813a 0x88e28f87e2812b 0x722150c2a308d1 0x7262bf850f0442) (w 0x196450c89010519 0x236a110c0d504ae 0xad64928013009a 0x136c54181a1152d)) (q (w 0x255401c82a08593 0x93c11042a18072 0x18043048469112a 0x69401c84c1045a) (w 0xb244b482a10b96 0x6c28c8039083e 0x18043de42a1800e 0x203a150c0390542)))))) (q (q (q (q (q (w 0xe415082c98c02 0xb2400d42a18036 0x69411042c98072 0x1f4c11688950b96) (w 0x182423482a9049e 0x18043de873d0fd2 0x130415082c909b6 0x6c28c8039086a)) (q (w 0x2563008094834b 0x6e00d8039034a 0x208a0d2c24f0075 0xc92110c8310072) (w 0x3cc02c805510b6 0x1fbc00d87f08543 0xb8c13842c98ffa 0xaec14642ed8b6a))) (q (q (w 0x8d40e442bb857a 0x136c2e181a70342 0x69e291895d02d6 0x99a0e4c3fd0d9d) (w 0x8d60bd84d31296 0x5ec01c894b1065 0x7261fb81c8857b 0xaf60bd82bd09a6)) (q (w 0x1174192c60910a5 0xaf601c8833057a 0xaf419fc1850fed 0x1b3c25984ce857b) (w 0x20cc0bd81c9057a 0x12bc45e41c98072 0x72601c88330392 0x72441284590469)))) (q (q (q (w 0x8d600088328393 0x14d43da41c98392 0x8d422e85bf0ba2 0xe162598802857b) (w 0x18243fb43a98d9e 0x214c088817d0763 0xbd41d84111857a 0xea415e88530222)) (q (w 0x1f3a088c235021a 0x16bc2d888250172 0xea615e8853046a 0xec61fd8a9b0d9d) (w 0x18f21dbc23512ce 0x14e41e3c357073e 0x1f3c4e788490922 0x133c1d885d90f2e))) (q (q (w 0x44411a8459104a 0x72439682bd10a6 0x260c13b84908223 0x2ac17a87e3019a) (w 0x1d940aa81110fee 0xea402d84cf076e 0x72439682bd10a6 0x1fdc15e83248223)) (q (w 0x182419f41c982fa 0x44425984af0d9e 0x8d415e88530392 0x15f41ec85a48223) (w 0x124428c854d08ee 0x1daa0e4c9dd049e 0x231c2fb883b096a 0x58c4f58854846b))))) (q (q (q (q (w 0x354430882d08be 0x217434386250926 0x1f4c11a832908d2 0x12541cb837a846b) (w 0x102420583670d42 0xc9615787fe857b 0x1cca19fc49b0f79 0x289c3b5437b80b6)) (q (w 0x189419989350e9a 0x215411a88c70d0e 0x1ffc416845f11c6 0x35415687d3055e) (w 0xa9c3f4833f1076 0x24ea11ac7bd0a6a 0x20ec06a82350b76 0x1ffc3e987e9067e))) (q (q (w 0x1ef415782ad054e 0xb7e20982de846b 0x217219fc2ab0891 0x211a00dc2350036) (w 0xea642e801b0c0e 0xea4192801b14d5 0x161c2e6401b8f7a 0xea643587070876)) (q (w 0x714060804d0465 0x102c1a0404d8a46 0x71621184250812 0x108c40983bf0929) (w 0xf2c2af434186ae 0x21ac4b84207840e 0x92c03e43b190de 0x92e1b383b480fb)))) (q (q (q (w 0x2be05782c50b51 0x13a2162c0ab12d1 0xb143e843b58872 0x2a341da87c10872) (w 0x1f42162c4390fa2 0x1d4a1dac43914da 0x5440bb8299019a 0x1f4428a83b5099e)) (q (w 0xa6616287bf0872 0x158428181670e75 0x1f4c2ff8553030a 0x3344be86010b1a) (w 0x12d40248753062a 0x190c38982990926 0xe8438486ff0d12 0xed428a80190f8e))) (q (q (w 0x10e43e882c50f7e 0x12621c87d10686 0x10e43e884af0685 0x4943e941678a2a) (w 0x10e43e885ab0b5e 0x273c48b42998a2a 0x10e43e881250bb2 0x1a741ce89690a2a)) (q (w 0x59c14c85cd0e0e 0x100411e871d00b6 0x1f4428a804907d2 0xfec21540498872) (w 0x10e41a187d0824b 0x64148896882cf 0x1e8c127812502ce 0x14541da81391016))))))))) (q (q (q (q (q (q (q (q (w 0x6602484390fa2 0x260a024c0d112ad 0x1fea09cc05b02aa 0x146c419416787be) (w 0xa6621885f0847b 0x1402162c607105d 0x76441b421b8436 0x153429881250336)) (q (w 0x4963c482e91356 0x1ebc09285211061 0xb3446187010b9a 0x2ac3ee85b105a2) (w 0x1c9c23183c4824b 0xc643af827b02aa 0x172c3c485f50aaa 0x93c19e80ab0fba))) (q (q (w 0x17da0cdc7af024a 0x14843af850113fa 0xf419d8831063e 0x1ebc127833d0336) (w 0x2ac3ee8789024a 0xf6c28b8536824b 0x8bc1fa8a9b0b06 0x8fc48783bb106e)) (q (w 0x6ec2a985970bb2 0x22dc13b84a301b6 0xaa417787890bea 0x20ec09280190b96) (w 0x181c30087f1105e 0x4bc11e41258c12 0x6ec2cb88310f5e 0x22dc13b84a305ee)))) (q (q (q (w 0x4be28c878905de 0x4bc00c80570bed 0x1d7c066817d0e8a 0x2ac3ee812502ee) (w 0x35e06680d680af 0x9dc41885ad0271 0x54406b801905de 0x1d7c066817f0e4e)) (q (w 0x2ac3ee812502ee 0x254402bc2c500ae 0xb6c44e827081af 0x35c0a2412584ae) (w 0x5161778018825f 0x21bc38382190b99 0x17f40cdc63b0c82 0x8f622c894a8433))) (q (q (w 0xa6a162c31f05cd 0x70437d826501c6 0x29da071c5270b8a 0xb3c4bd41c189b6) (w 0x10542ee8622859f 0x136c3bd81ed059e 0x11a43fe41c18382 0x38c3f882a70002)) (q (w 0x26bc1ee81c1045e 0x1aa2071c77b0386 0x20b20e0c5111412 0x620e1c83b0036) (w 0x15443b6422f8556 0xb9e19a8319063e 0x23c2178c33705e1 0x83c10f42f78962))))) (q (q (q (q (w 0xc4c10b85650362 0xaec10a82e4841f 0x70a10bc28f051a 0x7ac2c2421f8c02) (w 0x24b215dc5230a9a 0x402b43358c0e 0xcde000882e80af 0x1e921a1c0011061)) (q (w 0xa0c4e743b5855e 0x18143ea4117822e 0xb4e1698692876f 0x4321ddc09308ad) (w 0xd9400643bf88ba 0xf1611a884686cb 0x109a1e5c2a50131 0x1f8400c85b91232))) (q (q (w 0x642dc891904c2 0xff426942618fc2 0x3cc0c8863c87b3 0xe43a241918b6e) (w 0x18141e243db8e86 0x8d41da83b687c7 0x16f429488010612 0x20c2948a070106)) (q (w 0x8d415383ca8613 0x20041538a07009e 0x20c18485290b7a 0x26b2184c60b046b) (w 0xa9c11ac235076a 0xedc18487a6876f 0x30211ac235054a 0x199a184c5690702)))) (q (q (q (w 0x116c21643b7837a 0x10fa1f9c4130797 0x71206ec0dd06f2 0x229c08a818708fe) (w 0x4562d982870006 0x220425180930ccd 0x14a42de82f5053a 0x61e1ab87ac8127)) (q (w 0x165214ec17b07b1 0x1fc21bcc4e30daa 0x2621ecc7ef0072 0x1fc21fbc019055a) (w 0x1ec21fec7f308ba 0xf1400087af08ba 0x58c00c82ad07ee 0x621fbc0190556))) (q (q (w 0x8bc1fb80c98192 0x62e24f818a87ef 0xa3c3af82ff0cad 0x102e12b85f711ea) (w 0x4206c2af0f5d 0x105e00084159382 0x83431e81ad036d 0xc0af812507a6)) (q (w 0x12c415a41ad850e 0x234c2a9860f106e 0xf6c0b887791102 0x97406180d1035a) (w 0xff4183881111ca 0x207c0278357055e 0x1d7c20b882f08be 0x95c2de84f70bee)))))) (q (q (q (q (q (w 0x441885b90f12 0x22020dbc23507ee 0x223425183db076e 0xabc40982d107fa) (w 0x207c02789930a5a 0x1e242de882f08be 0x230c1fb80011062 0x6dc3418415114e)) (q (w 0x76409941b78002 0x131c02883e1041b 0x6da15ac1b708c2 0x28ac205420d841a) (w 0x102a1dbc3df07ba 0xc9c28681af07ca 0x21a433a886f076e 0x16f405785f305a2))) (q (q (w 0x149426d8235050e 0xfdc1358001103e 0x9ec0bb875e815f 0x1440de81510562) (w 0x176c0f6856f0a1e 0xa1c15a820d015e 0x136c1008789046a 0x40db84610a4a)) (q (w 0x1462de83f704d6 0x1442ac811714b9 0x149426d87890402 0x6dc1fb826b0002) (w 0x117c1c3882e80a3 0x14600081b700a2 0x2ca057c69b0ead 0xc8208bc297022e)))) (q (q (q (w 0x6de028845b08ba 0x6dc100c2af0f59 0x266a0dbc05108b6 0x21a416885f506fe) (w 0x23b435b86af0c56 0xd5c4f487510ede 0x58413d87b3090e 0x1dbc0498738841b)) (q (w 0x6dc08b8235041a 0xabc3d882af07ee 0xc42049c05108ba 0x210a106c78d1266) (w 0x1e344b3820d03d2 0x3440d688e4841b 0xf4c43a8683018e 0x1d84106874702be))) (q (q (w 0x13dc3f98307060a 0x76a0d6c5bb04ae 0x25ec0ca84190776 0x94421e8273136a) (w 0x182c390862b0e0a 0x30c029805b0d6e 0x95c50988ed141e 0xd5c0d685290b76)) (q (w 0x24c13582870562 0x14422e845b036e 0x8362de823507ee 0x25ec49985690315) (w 0x116c22e85bd136a 0x1904047418b8a52 0x6bc390828f0d0e 0x62c18487050186))))) (q (q (q (q (w 0x1cfc4b381e912f6 0x14a402882570ef6 0x9ac11a82870562 0x182c057820d07ee) (w 0x11742de8357035a 0xac40db805108b6 0x9ac11a82870126 0xb5441e408f87ee)) (q (w 0x14422e8093011e 0x19dc2ad4051822e 0x2322047c05901e6 0x2be0cc809386ba) (w 0x45e343864101dd 0x134a028c05102c5 0x290a0b1c17f04ce 0x182c1e2418b82ee))) (q (q (w 0x1eb411387ae835b 0x7a615787bc836f 0x8363de860b0649 0x1362133c60300a2) (w 0x5f44a58aad07ae 0xad60aa827a8563 0xf1216ac4a900e9 0xb542548051147a)) (q (w 0xc4620682d584ce 0x1fc402886051075 0x25da16ac2d50622 0xbb2188c0ed0cee) (w 0x54c188432189f2 0x7a43ff431185c6 0x83610683c483d3 0x1ad4534432580a2)))) (q (q (q (w 0x19c435186430d76 0x200441384070d3e 0x16f429e88410a52 0x16d411a80d504ae) (w 0xc9e16a83f7064a 0x1e449280f70639 0x26c2b4802b040e 0x10042c18585013a)) (q (w 0x1443d680ad04a2 0x16f440082d5086a 0xb84532405180a6 0xa3c434830f0626) (w 0x904343867d1446 0x3b402a815100a2 0x35412b84f701de 0xb541fb85b5046a))) (q (q (w 0xc942ea8267064e 0x1e610087ee80a3 0x218454084a70229 0x231c03c84071026) (w 0x18ec453886f10d6 0x13dc40080510c7a 0xc9c11a80d507ee 0x16f419285d504ce)) (q (w 0x1d451e405185aa 0xc94133805100eb 0x231c3ab40518a52 0x95c12084990d0e) (w 0x1e62da832b01aa 0x1442de88010402 0x8d41fb82d5064a 0x12641578750813b))))))) (q (q (q (q (q (q (w 0x16f44008079013a 0xfdc11a82d504ae 0x1d2028c051064a 0x14a402883250c06) (w 0x1d6156801880a3 0x136203cc5bf127d 0x1174144894b053a 0x1c6c357830c813b)) (q (w 0x19f430f85e4815b 0x9040d8818706b2 0xb5c17086150d2e 0x6dc203801b0b66) (w 0x95c3db87ad009e 0x3de3d7837701aa 0x1bcc10785d70cd1 0x1acc12386890db6))) (q (q (w 0x65c0cc86b70d5a 0x14740c3878b1026 0x95c3db87a909ae 0x204a08ac7ad0b76) (w 0x229c36d81cf0496 0x135c31e863b0c7e 0xfb424a41b78a3a 0x8061cc839d06ea)) (q (w 0x42c24284830595 0x1a64453886313d2 0x34412386e90402 0x1ea40db80ef022a) (w 0x13440cc81970f6e 0x1eb40c384d704ae 0x17d43de40d18a3a 0x42c16885490bd6)))) (q (q (q (w 0x229c43189930846 0x83c29941158a3a 0x31c12b8869036a 0xa9415583b50032) (w 0x1a24321862b0db6 0x15435b86ad0d66 0x121c47689e91426 0x1edc3d487ad030e)) (q (w 0x58402887b50a3a 0x2824239822a836b 0xa4c2178441005e 0x104c2df805109b2) (w 0x6de00087af08b6 0xb441b8899b0159 0x73c25d8271098a 0x18f431f80eb1186))) (q (q (w 0x3b4004800705fe 0x2904061847310ea 0x1e942dc8257036e 0xaac19f86f102c2) (w 0x104c22d8739054a 0x43d785bf08f2 0x147426f87bd0f62 0xc62004c0510f6a)) (q (w 0x654129899b00d2 0x1a6c04986af0ea2 0xed400c825701a2 0x14743b782a50556) (w 0x1eb40c380510f6a 0x240da873905ea 0x1eca004c7bd0f62 0x180c3de80090166))))) (q (q (q (q (w 0x2cc0d540098f62 0x1d42034c2ab08be 0x45434185f70316 0x117424e87b306ae) (w 0x1a43d6804f015b 0x1e9400480510f6a 0x13e1558019054a 0x1ed420f80ad01ed)) (q (w 0xa943d2800900a2 0x1362034c2ab0032 0x53c1918aad00ee 0x136203bc3290ea2) (w 0x1eba056c703155a 0xbb449a87390562 0x1a0c34388c30c4a 0x1eb422f80770bee))) (q (q (w 0x95c02787bd00d2 0xa9415587a50032 0x2600480510f6a 0x13e1af819909a1) (w 0x1a60bc825300d5 0x4e2035c05901dd 0x13841014077819a 0x1c2431585910b1e)) (q (w 0xea059c701114e 0x62068c9dd03ce 0x5ec04e40b98172 0x2660048098813b) (w 0x4ac08484730d19 0x13643cf8aad0502 0x28841df80a70966 0x2643de894d086e)))) (q (q (q (w 0x1443b787ad0826 0x1b7c44b409988ba 0x1f42c085610bfe 0x176c1e6812d0302) (w 0x17d4269836f0ba6 0xfec003830b0bde 0xdc41c487510aa6 0x114c1a384d90926)) (q (w 0x1e9c3b78a4108a2 0x174428c83bf0012 0x1443da85bf08ba 0x42a003c49d0f66) (w 0x204c35986d5131a 0x10142d080510f6a 0x16fc22e85d10a32 0x267a075c49d0f66))) (q (q (w 0x1f431d85810e26 0x1dbc39c81810096 0x1f63d387510616 0x640b287710c79) (w 0x1f404e89b30e36 0x176c1688493096a 0x17bc2fa84c90ba6 0x243d3855307f6)) (q (w 0x30c24e87b306ae 0x2b420f80eb000e 0x1362003c45d077e 0xefc22e8007070a) (w 0x243d389d10132 0x1ebc00089d0800f 0x1e00380090f4e 0xd844ae407d8116)))))) (q (q (q (q (q (w 0x277406880310a9a 0xcb40cd85210076 0x1ce438d80cd062a 0x2b40be817f029e) (w 0x1ef4055810d0f4a 0x1eec03e87a70c02 0x14643c1407d800e 0x644d582570efa)) (q (w 0x17d416882ef05d2 0x2ac3d2876f0aa6 0xe8c0a882a08117 0x71424684811536) (w 0x1edc3d487390092 0x190c4538741079e 0xfd42e687090e02 0x1e942d784b301a2))) (q (q (w 0x218c1c640998156 0x61c3be870105a2 0xec12b85010166 0x22dc4e780190f66) (w 0x22c04c84d90bb2 0x18243d380ab0f4a 0x1f422c87ad0b5e 0x43d780070f76)) (q (w 0x1c3dd86010f7a 0x249a01dc9d5000f 0x1ec401d87bb0012 0x9ac05e4007800e) (w 0xee05a80188013 0x6203ec2810031 0xaa400c408b8176 0x27614f80188133)))) (q (q (q (w 0xaca056c1a10031 0x9fc00c40b584d6 0x2f617c80188177 0x62068c8bf0031) (w 0x144400c40eb85d6 0x45645b801881ef 0x2fa096c4eb0031 0x9ac50040bf84d6)) (q (w 0x5e613582be829f 0x62042c26b0109 0x36c00c417f8376 0xb6135802c81b7) (w 0x11ca084c26b0211 0x9ac017418784d6 0x3e0078018805f 0x620cdc1a70031))) (q (q (w 0x9ac13040198382 0x20ac02888248343 0x6ae02d8a10834f 0x174208bc117051d) (w 0xe441941b586fa 0x116416f41b7834e 0x706504802c8377 0x69a100c1711291)) (q (w 0x51413b420380ae 0x10dc523894c840f 0xe400d422b8bea 0x1dec0ff82f28037) (w 0x11642098129052a 0x1ffa094c4370b86 0x5ec30081790bea 0x1c8414d808d03ca))))) (q (q (q (q (w 0xd2c029805b04ca 0x271440683c90732 0x1a744a6835106c6 0x1fd429085010e0e) (w 0xdc43d381bf01c6 0x33422984ff0faa 0x1d5c2e1877b0186 0x6cc257897b096a)) (q (w 0x1443fe841308b2 0x9f414e873e811b 0x4e438487210c86 0x25ec25a87570a02) (w 0x104c22c81b3095e 0x23402887fd0b62 0x148416787f4811b 0x234071c0510ffa))) (q (q (w 0x104c22c81b3095e 0x1fd40a98906811b 0x13fc1b0873f0186 0x23400c842d0172) (w 0x12d4257875701c6 0x1ff420984590366 0x7f200cc12900a2 0x2362dd88c3114e)) (q (w 0x20ea071c40d0fe1 0x4a616882dd0bea 0x204a09cc60b105d 0x35c41c41fd892a) (w 0x409741ff881a 0x9060008838846b 0x22d44224235846a 0x92e1608838848f)))) (q (q (q (w 0xe22013c353004d 0x16fc22e80790426 0x84e302801a80f3 0x1e602883ad00f1) (w 0x108a0f9c1f703e5 0x2f42fa41f7914e 0x9862f5842284a7 0x99628088b90a95)) (q (w 0x1c240a98689042d 0x140413281430efa 0x35a10bc257019a 0x40ff40398072) (w 0xf5c19c827683ff 0x122c2d0824c84cf 0x9361eb83a504ce 0x93422f84590481))) (q (q (w 0x936126845900ae 0x1cc2133c2af000d 0x9ec0a8815501ca 0x153412f829884d7) (w 0x2a6a12fc06307ea 0x12cc19484c11132 0x44a13ec24d0202 0x22450f814b01c2)) (q (w 0xcf436182e912d6 0x93c044c4b3075a 0x12cc135827c81c3 0x44e133824d0202) (w 0x1bc05f80330d4d 0x7540438103020e 0x7e412181d30efe 0xe94044814d0292)))))))) (q (q (q (q (q (q (w 0xce3c284b702ee 0xcc037c31f0675 0x137c1b487850186 0x382019c24d074a) (w 0x1e14019888705fe 0x14043848689049a 0x15c0bb81130a42 0x18c126875d0226)) (q (w 0x17dc08985cb050e 0x148428087090d12 0x14c403140338226 0x22441fa81eb0b0a) (w 0xcc41187850bc2 0x44c2e5824d050e 0x2c1b583828067 0x172c143825e80af))) (q (q (w 0x44c1d2824d00ae 0x21e1fa823880af 0x218c27180490681 0x2cc0cc8643114e) (w 0xe8413287090e02 0x1d9c3b187ab06ae 0x262c0fe40898b62 0x2cc0cc81f70772)) (q (w 0x1c0443188a706ae 0x2240bb8140817f 0xcc01c83cf00ae 0x15a44b040578226) (w 0x21c28c8491034a 0x93428c85210062 0x54407240318226 0x85c03b81430e5e)))) (q (q (q (w 0xe425980570062 0x16c419485e10066 0x6943c140318226 0x1cac32081aa8067) (w 0xb343a48a3b0cfa 0x17cc16882f50672 0x1e0c29086a50bb2 0xc428c8007049e)) (q (w 0xc414886a5095e 0x1c12787830a42 0x76436740578a32 0x93c3c180570922) (w 0x1c28f85190062 0x15c01c820280af 0xf41a140578a3e 0x214019899c80ef))) (q (q (w 0x1dc4a68459021a 0xc4290800700ae 0xa0c00340338a32 0x63428e85ef10a6) (w 0x21437b884f138a 0x1164482810d0f3a 0x15e28c894d086e 0x1de37b80510d9d)) (q (w 0x18f439889731421 0xce44c9874b1476 0x17642f982d105ea 0x69c03b84af00f2) (w 0xc401980570a3a 0x1de28c824f0f06 0x1a042ca07109d 0xcc28c808500ee))))) (q (q (q (q (w 0x1e0c1b2836a80ef 0x17bc0f580270bb2 0x1dc24e854d0f3a 0xc401980570a32) (w 0x9c1578240804f 0x1bda013c0070066 0x61445e8033895e 0x54c0aa874b0e62)) (q (w 0x15e0ff803104f6 0xb443a582c70355 0x1f0c19e86c30e62 0x9bc3ce84b50632) (w 0x18a03bc1ff1056 0x226403b8085849e 0x130414380570ed2 0x141415b40578652))) (q (q (w 0x1a542a987830b02 0x8fc37b802f005a 0xcec086842f05ea 0x10dc20984590456) (w 0x7fc018879d00ae 0x1de24d800680af 0x17d202bc1ff00ae 0x1c24315855308ca)) (q (w 0x15c01385b10b9a 0xc5c2fb875c810f 0x2cc27140898e46 0x1c04431876306ae) (w 0x85c102884a8167 0x17d413b85490166 0x1c0443183290bc2 0x1c24315886905a2)))) (q (q (q (w 0x15c01385b10b9a 0x63c02f81da8167 0x18c18c800b0022 0x28ec2ba8579067a) (w 0x12d413785f5099e 0xb440ca80b302ee 0x172c14388690ace 0x16c42e687090c56)) (q (w 0x22401c8057004e 0x17343848689010e 0x15c2d880270062 0xbd400b8008804f) (w 0x8ac11e842f155a 0xce421b841308b2 0x9c00080d70456 0x1a004c03100ae))) (q (q (w 0x2600480278132 0x8d2018c35713f1 0x123415e403980ea 0x3cc4f4881300b2) (w 0x190c36d869d0d6a 0x147436c86d10dae 0x6d202bc35709ae 0x1ff402fc45f0a6a)) (q (w 0x17c41c406387b2 0x12c441b405f8002 0x5d43e1843d11a6 0x14e415c8727150a) (w 0x18f4181825d134e 0xa1c001839f0d06 0x135c0278789106a 0x24c0cb83050ebe)))))) (q (q (q (w 0xc1c28e825706ae 0x6dc29a8001103e 0x17c110810100a2 0xe601c800900c6) (w 0xd5c2b38367017d 0xfc383869d0c56 0x95c26b87090d12 0xe201fc6ff0db6)) (q (w 0x1c01cc001025e 0x17e04e8006809f 0x17c2031c51d0215 0x153429784ef0b3e) (w 0x226297804e810f 0x190429c813f0e4d 0x1d409488690cfa 0xe42a6803d103e))) (q (q (w 0x2404487f1000e 0xf615380068073 0xe609c80390fba 0x38a044c0bb01a5) (w 0x18409140398072 0x27605680068133 0x210a03ac075000d 0x822056c4bb0972)) (w 0x8ec2b840b38492 0x244205dc57b0b0a 0x55c3b440bf82d2 0x1af))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,1805979735667294212),(3,168),(4,139103321989175),(6,119860593524869),(7,127008962437172),(9,119860593524871),(11,119860593524883),(12,8523409190181766955072),(13,8322211925),(17,9335160511064878801074),(18,1139516819469754525),(19,1581108),(20,846764701413228677),(21,14228693133),(22,702644564997996597),(23,85771907293237),(24,107606942254149056426975317),(25,74961702855361106359713912),(28,139104932773974),(29,117107988783156),(30,2039991),(31,933441852307332245144253947957),(32,544999333565825032),(33,15237470023728966852612),(36,18790932487),(37,153935990202390),(38,71939609694261269792940167),(39,1139536065151549495),(40,2040039),(43,883921228384465493431310090269),(47,1499188),(49,1603340847884836949),(50,463901001544630279),(52,7674768878700193783944),(53,18790662149),(54,4280036472357084651573),(55,1139516821415936159),(56,549707643026093256057979797638),(58,2039860),(59,16711950551),(60,136904298946775),(62,12684795956),(65,136904230830134),(66,1116998822675226677),(67,1139547610291863716),(68,9335174023512558182452),(69,117107988668468),(70,1878051627853119541),(71,454892702778261509),(72,391846156487090205),(73,31435797935126603150802980),(74,138553901129833),(76,10478385691996046229533),(78,15369281588),(81,15384953880132746133523),(82,1008886589873487937),(83,1121518367436087458),(84,14648255077280829923332),(85,139103321989303),(86,8265145765949974241376),(87,31435797935126603150802949),(88,1008886589873487997),(89,8707732500884695056524),(90,136352328237109),(91,841892318282250434375598907421),(92,1013428127953821748),(93,8707908164362255843497),(94,139100905775156),(95,123155771826209),(96,1071984270166769830),(98,1787965338030366724),(100,136902083354676),(101,4280036474006352093237),(104,139104999415860),(105,1139547610292060348),(107,1116979577060073505),(108,1000348643310819624366475952157),(109,139099899183156),(110,1540282755446136839),(111,212945636025492529259076435972),(113,136903559659584),(115,106691983662512022409879581),(116,16980295843),(117,1139514621251829812),(123,118761551192116),(124,1139514613868953628),(126,389329884951174371177438964367626783047694),(128,1139547059529613432),(132,8302003224197641420853),(134,1139534415481471191),(135,232751467765222564116929134614),(136,1139537164662710374),(138,139104999710772),(139,247725469846388744),(142,1044961022799651021),(146,287221736446420953760455196701),(147,4464634540571037409288),(150,139102516387892),(151,14362288214),(152,1062963875161890992),(153,9335034403677772824780),(155,124825465155388385798840342),(161,4464634540572782362655),(162,139101174472756),(167,864795044049289269),(173,7563957791726800871560),(174,76171514150221969146683555),(177,68010121106634758406938708),(178,153935990145041),(179,15436669071),(181,129757876101284),(188,7084410015748688412725),(191,16980074548),(193,188022797295635),(194,139101979811997),(195,65289853518007069492412469),(196,76170628674970787597508732),(197,1013428677844148383),(200,626454483229301984297927049224),(201,207263780757536),(205,589330793846625478553500041268),(206,93098061459272188503171076),(208,7221379687042195548834786162688053),(212,1022571721747150195295640870967),(213,18790719505),(214,138555176222785),(217,8523409190731657134287),(221,8449622215536330580174),(224,65289853518007069492551733),(225,138552828133500),(226,102762974789300724207042566),(227,1207024624592855044),(228,9335088446322269692009),(229,626434234164558816624396238901),(231,3481929),(235,391851654179627039),(240,1806001728584532012),(241,123709958062285),(242,105565935476894),(243,127008962699471),(244,138555176222784),(245,1139536612759576738),(246,102266259734690),(248,3969701444668359264244805556172129060753260593),(249,107598678058756988312461357),(253,9150598493085333971064),(256,1013431975707664541),(259,139103590424628),(262,16913473660),(263,1052357243690878499665100554287),(265,5839167553),(268,10367615162160660275222),(269,4464580474287509905446),(271,138552828133497),(273,1035927977974374454),(275,3210116313280722427957),(277,1139534415213011132),(278,391859900516835359),(279,16711688244),(283,19949084011750378241654793),(286,1013430327111753888),(288,139104865665144),(291,138555109933176),(293,136353804124257),(297,139104059891764),(298,136902083084340),(300,3800421137435417001991),(302,170428463505427),(304,12544348980005004935229),(305,12101609103439419719688),(306,544992733207896100),(307,2040001),(308,13134550210374361849892),(310,169328817643556),(311,16980123821),(314,2352987313126665153439488146645004),(315,16980418748),(316,1751936540138848260),(317,30240126795807),(322,69823657410009289765150852),(331,139103724937379),(336,1842126183652057120),(346,30240126787601),(349,9335092958718997307554),(352,136347495702615),(354,7121303503895436451997),(356,9150598488138068787264),(357,1639378441399271468),(358,1387175209710575669),(361,1387155418836852789),(364,8194856082979735404887902930714630),(370,307041168638452088749129244700),(371,70126184071352828885745823),(374,1387177408264028189),(376,623991906020791995925701869725),(379,9224385467181551575197),(381,12886237309),(382,864771401797632121),(384,11363577191111229612061),(385,11437445232199360462895),(386,35737819324447),(388,1044962121573064870),(392,4611933745546032029718),(396,869299742987010207),(397,1139536064547561660),(400,4611924736697375571976),(401,1013430327178428575),(409,3800421128089433776150),(410,16913268857),(411,139103255052384),(413,139101174349986),(415,136902150684724),(418,10939760727),(420,887298196832829572),(422,950348591616016516),(423,124804368744580),(426,1116972980930379901),(429,12886237305),(432,1031444175731146949),(435,108210962388052657274740804),(438,125358017388676),(439,125358554259588),(444,2474741206379452507225104495181874),(445,138548129792009),(450,123709555400911),(453,1531287651155091475),(458,1116972980930379873),(459,218257487446025),(463,126039851215756280784781365),(464,206716307046485),(467,923326993851793540),(468,129370300254362941608615958),(469,932334193106534532),(471,986377388634980484),(472,15237402456538739040278),(480,136347764326487),(481,1135043455338201220),(482,138555176222816),(483,10368209637311876079669),(485,1121514519011147972),(497,138555175993409),(503,71939646596776407676010630),(505,136903627808964),(510,9187455935386055524416),(520,14757800630218742456338),(528,589328980125787105439928926342),(529,186923151433796),(532,7932955736241568268438),(539,123709488275589),(542,1139538262832316561),(545,1396146124611698710),(554,11363577191111095369757),(564,16913006713),(567,12986944727088527310875),(581,1026939476592181452),(586,32039670540121858879045636),(587,14610298741271156064322),(589,136904298913961),(590,136904567431383),(593,16980402364),(594,188022595969055),(606,864791189852258327),(607,58337681351883070110957725),(613,1139534415481462938),(616,31435797993673398306619428),(622,15436906723),(626,107598678058758090038738980),(640,206716307046453),(643,113260906021007),(668,18791014417),(669,1648378493358686254),(672,1387247788820561973),(674,138551350796352),(683,391859901523484704),(691,1387155418165714980),(696,131407076245678),(763,170427993727007),(778,26297162157928486757777430),(781,1787965337157812228),(782,27917549576),(784,1823994134176776196),(786,3514711),(787,123709957996577),(788,3514653),(789,3547445),(793,136352394838070),(795,626468995062089370050976153762),(796,153933775626259),(800,3514649),(801,3547417),(804,3416349),(807,3547421),(809,3514655),(817,138555109081153),(818,9334903781686459678748),(819,9076843046387410395302),(821,14942340130748496445506),(822,1819512527466643500),(824,15385134060406556999730),(827,2531609),(828,3449141),(836,3547447),(843,4280108543696695754774),(845,53330005368863),(846,3514697),(848,14610298737421724516418),(852,864771401797632064),(853,1134987379439861884),(856,3449173),(858,3514709),(860,4280108546445609181239),(863,136903627808937),(867,963850593599782998),(869,819735405523927094),(874,3481957),(877,3383655),(883,37480722203628425615786021),(887,1008886589873487968),(888,139102919524565),(890,30830043577577798159613956),(891,1117012568181407864),(897,1013428677844263072),(902,136904768684247),(906,70126220933327874010955926),(907,1873554624960036872),(922,86871887847441),(928,1013431975909269661),(952,1878047778421571637),(954,116561924366501),(958,544992733543440434),(961,1139538264174731440),(963,4464580486932766097461),(969,16980475965),(993,123709957595281),(994,1026920778719633462),(1014,138553766912117),(1024,1121531562716569813),(1030,125358352932996),(1031,1135032458745421929),(1033,186923755413586),(1036,1116972980930379896),(1038,154487558414404),(1057,1008926177124515936),(1073,3416421),(1076,1387155418501275701),(1077,3383639),(1079,3383607),(1081,1265545583842967574),(1082,279253417023766550),(1085,414377899525931016),(1088,139099899183261),(1089,1540282755446104086),(1091,1396149973036736534),(1093,2924825),(1097,16980566252),(1098,9297884160865784561694),(1100,9150310206077084893214),(1101,2531613),(1103,136902083084342),(1105,8301899612812734611484),(1107,3416405),(1109,2352987320683521518265183074754572),(1110,1540287703248683030),(1112,1860038328989499447),(1114,138555109081185),(1118,123709957578897),(1121,3416373),(1122,16980222140),(1123,1396163717603188789),(1130,11400358071124277542924),(1132,123158188204128),(1136,9335052420825128099997),(1148,1139514621251829917),(1149,12544222866021097578525),(1150,7674633752569565028488),(1151,1026926273861558336),(1152,869291495843684413),(1154,136904768676053),(1167,18791604256),(1176,130857454641328),(1178,188023401275423),(1180,586846752337671730751123243076),(1186,12544812896396356763712),(1188,123709957972128),(1190,123709488275652),(1193,138552693170260),(1194,138550679904310),(1196,8560320698771720708229),(1197,4464382312055480516630),(1203,1139531116677685405),(1205,1139516821281816738),(1209,136349106503689),(1211,1387177408733831221),(1212,9150589481488032718968),(1213,981897982156210240),(1216,9150553421901131186296),(1218,107598678076773038438522948),(1219,37480722217145821701881900),(1223,108312969494662),(1225,1878056575655444533),(1227,16644571233),(1229,869299194304913553),(1235,421967749342159459622661963987299036446724),(1237,106115355779234),(1240,136903627808916),(1242,8228216242957416915008),(1247,7674633752569565028492),(1249,1396151622304153631),(1250,130307430326404),(1251,1477290084553752584),(1255,16980590821),(1260,609136020532996765652402487430),(1267,9076770979996407218326),(1268,186923755470933),(1271,981897982156128310),(1273,16980476083),(1274,549710667369995814319500083332),(1275,123709488275604),(1278,3088695),(1279,74357461301979076927676551),(1281,4279914870218672046102),(1283,136904768757975),(1284,118761551708293),(1287,1531277205324726301),(1288,153933574184968),(1291,1139538264443338916),(1297,1396163717401862197),(1300,188022327492639),(1305,1139546510713200772),(1307,1396149973036736543),(1308,16979435581),(1310,15033958525),(1319,139104999710877),(1338,139103590424733),(1342,1139538264443093156),(1357,123709957988512),(1366,123709555318944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1402070c15f0e95 0x160a072ca3713fa 0x181c37741038802 0x12740ae836e820f) (w 0xe9405d410b80a2 0x285c24e83c28177 0x1b2a089c98f069e 0x1a094c0ab0012)) (q (w 0x44e08981398a62 0xd242f0810b06a9 0x4ac084807c8217 0x1e8418d89f7155a) (w 0xdbc1b684590216 0xd5203ec3490226 0x4a43558007055e 0x1b1c1a2834905f6))) (q (q (w 0x41c03ec34900fa 0x42e35f80068213 0x1b1c084879d06de 0x14d400341138692) (w 0x1aaa0a0c70d027f 0x1dea0a4c0010c1a 0x52437741578c16 0x2ea089c11300fa)) (q (w 0x14d41b6880d138a 0x44c3ce8051000e 0x1f405840bb8692 0x263c05d8a170d56) (w 0x1f605d852f069e 0x1f603e81091031 0x1bba058c0010d8d 0xd6c3ce849b02ae)))) (q (q (q (w 0x2ee35580e9000e 0x4a437782af0729 0x2ee00386ab0176 0x3a63558129020d) (w 0x1bdc03e83f30161 0xe9c1d583af01d2 0x2062058c6ab0176 0x435540e98c26)) (q (w 0xd341e580e8820f 0x1aa44a686ef0176 0x41c363807d0162 0x1bbc09482fc80fb) (w 0x292058c6ab0c0e 0x2c437b80070936 0xe9c35583af0266 0x1f603e80bb0756))) (q (q (w 0x1bdc03e82670d51 0xeac1d383af0162 0x401c407d8176 0x2c600a80ba814b) (w 0x2b205dc6070581 0xa5c15d40ad896a 0x1a61ff806881d3 0x39a026c56b0099)) (q (w 0x4340b140e78b76 0x426300807c820f 0x1a089c245000d 0x14ac0034129849e) (w 0x52615180068267 0x1a0abc251000d 0x734003415d8476 0x17602e800682c7))))) (q (q (q (q (w 0x1a0b4c1d1000d 0x6f400341758372 0x6360df800682ef 0x1a0c7c19f000d) (w 0x76c00341998346 0x99c30886a8800f 0x181403e419f80fa 0x9844c941a38d52)) (q (w 0x218c453835700c6 0x67c50386ee834b 0x67e0848819027e 0x67c36385b50195) (w 0x1b2a03ec07d05ba 0x99c354807d007a 0x68a03ec1091032 0x42403e8819045e))) (q (q (w 0x42625b81888197 0x1004399805b01dd 0x8640c4c8470c4e 0x3541e2885d0926) (w 0x19041d4419f9076 0x4240c441a38c76 0x9ca084c76b108e 0x20ea0c4c0ef003e)) (q (w 0x206c21f86f506ee 0x21ac44181890306 0x1c2431585b10dfe 0x68e41d81a30a02) (w 0x69e0c68133000d 0x18820dac14908d1 0xe4423741b78716 0xdc002864701fe)))) (q (q (q (w 0xfac03341b9813e 0x6e424b81dd0986 0x283c47d83bd092a 0x21a4317867d0d6a) (w 0xdc06f82790c36 0x39c046863d01e6 0x226c4344067813e 0xdc03380df0246)) (q (w 0x27c046863d01e6 0x9d42c988aa806f 0x16ec00f8021003a 0x1ac433c80b6803b) (w 0x7401b81210c96 0x16ec046863d01e6 0x14413387f6803b 0x44c0ae81ec803f))) (q (q (w 0xde19489968043 0xca033c2dd12ed 0x132c37b40338966 0x18142c2885d0aa6) (w 0x2de22e8384813f 0x37e09481390b09 0x145a073c3fb0a9e 0x643fb41218452)) (q (w 0x6e64ec89e68033 0x6e20deca3d108d 0x11c4f341b98826 0x6540434045808a) (w 0x9c4139884705a2 0x17c2033c25700ce 0x17642b9856b12d6 0x79c08e857d1086)))))) (q (q (q (q (q (w 0xcd419b80e90a9a 0x4a441f883d09b6 0x14643c6851f0a42 0x20f2043c6090fe6) (w 0x50a074c5ad04ee 0x6fe096874702a6 0x20f40df88131041 0x229c1468593040e)) (q (w 0x173438487010d12 0x51418a80cd01d2 0x1ca402d8126837f 0x1e342aa83191336) (w 0x4b60968747028a 0x17d2098c3d50261 0x5140748145025a 0x2312074c1bf0ec2))) (q (q (w 0x26ac098412d828a 0x17642ed844d1086 0x1e342f885970b42 0x1534018883c8263) (w 0x4b405681310a92 0xe8438088a710c6 0x3a441084670b5e 0x172c0a281bf0ec2)) (q (w 0x6ac3944031866e 0x17d42aa83191336 0x943a382cd05a2 0x190c31585f70ec2) (w 0xc428087090d12 0x1f7a018c0870f1a 0x236419a80310292 0x2c00880b08063)))) (q (q (q (w 0x13941b386e6810f 0x9da056c4d700c6 0x7ac291854d0c6e 0x4cc0bb86668163) (w 0x1604099857081d3 0xc63038030825b 0x3400980170195 0x285c3c18774801b)) (q (w 0xb0c2cf802109da 0x17840438277139e 0x160a009c1390a9a 0x30426a857d1272) (w 0x5dc2b580e902ba 0x2ac3ed40178266 0x1e1a098c7ef0012 0x9dc2a082d106a2))) (q (q (w 0xd9c0f98986837f 0x264c03184230812 0x1fd447f894509ae 0x218c36d869d037e) (w 0x1bfc383862b114e 0x178428087090e02 0x73628f87eb0b5e 0x25ea0e8c0130061)) (q (w 0x224c4f983b30046 0x1bac2a481f50596 0x218c150806304d2 0x173438487010c86) (w 0x1fac2d785e10faa 0x4bc02f84d70a3e 0xc430481310002 0x54c07c88c48047))))) (q (q (q (q (w 0x12d4257875712f6 0xc40118151099e 0x8e3048001025e 0x152434c886300c5) (w 0x176402d85ef073a 0xfec200897b0e42 0x1824098802307d2 0x1602011c51f0062)) (q (w 0x1c041d040218042 0x842a4806310c6 0x23fc01183f50ada 0x5fc0e884dd0fea) (w 0x1fdc28f81cd01b6 0x182409885e1010e 0x1e4c4c940238062 0x6fc0d087e10a92))) (q (q (w 0x1c0431588a710c6 0x9c07cc5010e12 0x8c00480ab0446 0x8e01886090262) (w 0x1fd447f85210395 0xc409885af0026 0x3c0cd417f8c12 0x148400b400f8a9a)) (q (w 0x15ac00787f511fe 0x1784043817f01b6 0xc430481310b5e 0x409780230b86) (w 0xe0409083e6801f 0x23144f784b307ea 0x5142cf85d90ad6 0x1f1407c811501b6)))) (q (q (q (w 0x3c00480ab0162 0x182409885e1010e 0x4bc01185c30062 0x11404b400f8002) (w 0x89407b81810196 0x842b88231029e 0x17bc25a812b0bb6 0x78c55683c91126)) (q (w 0xd8424589c5101a 0x1784043822b070a 0x253421b89f70826 0x4bc0078459021a) (w 0x6200bc0310002 0x3c00b84f70c12 0x5e0188001025e 0x51433285b1024d))) (q (q (w 0x16c19481c90456 0x116420f81070e3e 0x5c00480ab001e 0x660188001025e) (w 0x6142d687350081 0x27bc3e287e10316 0x16c00c81b306c2 0x2405581070e3e)) (q (w 0x11644a6810d002e 0x4bc007841f0826 0x1612007c0310002 0x5e09c85510226) (w 0xfa4200837b0735 0x8600784688033 0xcf40a881431129 0x1fa412b877d05a2))))))) (q (q (q (q (q (q (w 0xca400780310982 0xe82011c5b10042 0x20b43f48851007e 0x1daa01fc7ed10aa) (w 0x68a020c7e901ca 0x85437f886b01ba 0x1a2406a84431446 0x2522043c5010e12)) (q (w 0x5f425f40b182fa 0x2c008807c81bb 0x1804011407d802a 0x25600780948047) (w 0x3c10f40238046 0x3de007895281cb 0x842e580850045 0x10409c82e68047))) (q (q (w 0x840078601007e 0x8c17f807d012a 0x1063008040807f 0x62a042caad0019) (w 0x3c02040f988b2 0x288c4aa4041812a 0x1a2402080f9025e 0x3c01885010e12)) (q (w 0xbfc01f80950042 0x9c01040238046 0x1063e18732807f 0x82011c023007d) (w 0x212011c0230292 0x21622c8703047a 0x25619184b70019 0x64131801710a1)))) (q (q (q (w 0x1c38a805306e2 0x12d418c81af0186 0xbfc3b5821b110e 0x1a2434e833d0bee) (w 0x1c2438382d1032a 0xc4280877d04ca 0x3c07b80e500fa 0x8409480230266)) (q (w 0x1043b5401784ae 0x21bc32085f70356 0x1d3443486750cfa 0xc419e80dd05a2) (w 0x66007807d0042 0x1ccc3a684010e81 0x10613d815502a6 0x13d401583310411))) (q (q (w 0x1dac18c818f0aa2 0x3a425780190082 0x39c26d81e7001a 0x1f40188017101e) (w 0x3942e180f7001e 0x8409480230266 0x660a487e8802f 0x5e010800f002e)) (q (w 0x225413d81b50fd1 0xc4260801702a2 0x5e00780210652 0x21c280819f0325) (w 0x4bc00780310982 0x15ac0bb80c08083 0x75c3a6837101ba 0x3c03e80310122))))) (q (q (q (q (w 0x8409480230266 0x5dc02683ee810f 0x13626d81330ad6 0x256c33e86410211) (w 0xcf41688087059a 0x4bc06a81290982 0x214020880f01ce 0x84018800f002e)) (q (w 0x15840818732810f 0x162c07885ff02aa 0x75c2558a29071e 0x1a1c312864101aa) (w 0x24651186890e32 0xc640c7855102d5 0x21c17f80910ed6 0x2140978041101e))) (q (q (w 0x5c007807d0062 0x8409480230266 0x54413d8894802f 0xca401884c1002e) (w 0x8400c800f0042 0x13406e400f801e 0x180400740178252 0x204006400f807e)) (q (w 0x2c00880ca8033 0x16c11b400b802a 0x564b3800c8023 0x5b40ad80190135) (w 0x641fc800c8033 0x13d200cc15702b6 0x15440c780b30056 0x660b680188043)))) (q (q (q (w 0x29f2011c35f015d 0x213c1a881950272 0x230c4c9877104da 0x1b7436a80ac8057) (w 0x9c43b8867b0d32 0x32018c3570b76 0x15f42cf856d023a 0xbc0dc403f8b0a)) (q (w 0x15c4498402d805a 0x10a40ba816902c6 0x26c4504802c8083 0x16fc028841308b6) (w 0x1362978904805b 0x27dc042812b0455 0x206088883e80fb 0x4fc4828a071041))) (q (q (w 0x19dc29c40878c16 0x10f4168872910d2 0x14741e34091918a 0x1534394883d0a72) (w 0x15b42c1857d07f2 0x1d844b38091001a 0x57401e87df060a 0x1440408881027e)) (q (w 0x21c30580770016 0x2082040c60b07c6 0x47a016c02d00ee 0x7740f7864501fe) (w 0xc0c0798011072e 0x31c43786410c52 0x280c33a867d024a 0x95c1828869060e)))))) (q (q (q (q (q (w 0x20242dd803d0fbe 0x120416d8051107e 0xb403b8747017e 0x20aa008c0810c16) (w 0x182c008884500fa 0x32016c0110cc6 0x12d40b882011536 0x56c06b891e80ef)) (q (w 0x5ec0ab84b50066 0x20629c8731117a 0x214c2e180e91101 0xe7c168851d0946) (w 0xd5c040863d0056 0x2c20f8013109e 0x6644ac8006810f 0x182c04388448123))) (q (q (w 0x443318011005a 0x13341fd8032805b 0x7940bc408789a6 0x1040c6829a8137) (w 0x12cc04380b5088e 0x26c2a989f31126 0x10625a8033118a 0x6040ab812d0f05)) (q (w 0x154c462814f0082 0x12d4019866307f6 0x32020c3290966 0x21e0f1810d070a) (w 0x211401680410cc6 0x235204dc0110c16 0x84404b82d900c2 0x18616d813b00e6)))) (q (q (q (w 0x4cc42980570159 0x18407a809f0a32 0x16ec18584ad065e 0x1b7434c86510d1e) (w 0x55c200805306ae 0x18e431085390e62 0x31435083cf00aa 0x18f402580f300b2)) (q (w 0x205c16d885d0056 0x1cc43e1876910ae 0x4c31e884f0a72 0x1234247885d0056) (w 0x26c22c882b0902 0x1043a580e105b6 0x443058845005a 0xae0e0842e8023))) (q (q (w 0xb63f984850ffd 0x4743fa851d0061 0x17bc2c282d10b3e 0x1d5c4da8553118a) (w 0xf43ea82570d36 0x1cfc440813f02ba 0x1fdc23d8483090e 0x1443f987ef0fd6)) (q (w 0x44133800b0bc2 0x1fba02ac14108b6 0x154016c267005a 0x156008814108b6) (w 0xfe4e7854d007d 0x1b6424a86430091 0x15241e7806306f2 0x23142fa85d7001a))))) (q (q (q (q (w 0xc404982d105ca 0x1fd428e84d70046 0x1d5c4b3803f11fe 0xf43ea82570d36) (w 0x2204105813f02ba 0x120c24385bb0e7e 0x1fe43f587f708f6 0x178402887f30fde)) (q (w 0x29c00882670016 0x29c016800b00aa 0xb6005801100aa 0xcf2018ca750ff9) (w 0x1202ac16f063e 0x4f40788411006a 0x194c23580a10312 0x43c33888c30c82))) (q (q (w 0xc5426b86830d0e 0x12840ac85f7019a 0x94074876910a6 0x128c20f88170676) (w 0x293c2e9859705ea 0x1600582570b72 0x1f9a01ac69b0ed1 0xc44278149000a)) (q (w 0x211400887fd086a 0x4e42ec803e800b 0x2c19d8129139e 0x15e00887fd0063) (w 0x43c461811b04e1 0x17dc06683150d06 0x230c06c406184ae 0x28441e7863d0cd6)))) (q (q (q (w 0x154c39889730dee 0x17cc2fa899b0bb2 0xcec105881710ae 0x1ce005826f0632) (w 0x23f40a683ff12f1 0x14c0b9809380fe 0x19040d580f30e62 0x9c4501867d0186)) (q (w 0x58418c807305a2 0x1ce005833b04de 0x1cc3b484a100c1 0x11f424487fd04ae) (w 0x2114319801102c2 0x213c2dc80050e96 0x4401687fd00ae 0xbd402a833a800b))) (q (q (w 0x1a6c31940558016 0x4a402a80578ed2 0x1441584870e96 0x4401687fd108a) (w 0x160168845116a 0x25ca016c5c313fd 0x1f9a02ac05300d2 0x6ea034c0090156)) (q (w 0x115a039c4af0966 0x4142cb814702ce 0x27d204dc41905ee 0x2824217802b005e) (w 0x11641c2800b0826 0x21743a5848f1056 0x443fe800500d2 0x260428380908057)))))))) (q (q (q (q (q (q (q (w 0x26c173814b0b3e 0x5f4094810505ee 0x4e405886f70832 0x8418c402f8016) (w 0x2140178017058a 0x5e005813902fa 0xd5c28e81a50e2d 0x1c401489808043)) (q (w 0x214c099802d05e2 0x41400b884f0042 0x5243f382b50ed2 0x25cc41586f70832) (w 0x2141f483f50e62 0x5f40588741117a 0x14034885d0056 0x8600580110ffa))) (q (q (w 0x124c2da80610c65 0x1d2c25a876902a6 0x14010806910ba 0x1dc2014c0110ffa) (w 0x17dc1ab86830bd2 0x52404287e71056 0x39c427802902fa 0x8425a80330ed2)) (q (w 0x443fe806910ba 0xa61338021800a 0x1d5c01e827b0fa9 0x134c25a81510052) (w 0x1e400683fb0992 0x14010845d016e 0x2644df40058022 0x266c0b982d112d6)))) (q (q (q (w 0x130c1f483f10e62 0x190c2fe86490d9a 0x58407688750c7a 0x46005869b0ed2) (w 0x21bc36d820f01b1 0x18f431d863f1186 0x24c4b5402184ae 0x1cc4029899b02e6)) (q (w 0x188401081ab01e6 0x1400880c3018e 0x1a6c3b4881710ae 0x2c12b816100ca) (w 0x86005806e8023 0x95c047851d0021 0x84018884f0b72 0x1d2c0b0869b0ed2))) (q (q (w 0x21144298633116a 0x8cc03f84028023 0x15ac18489310b06 0x8419d813302ee) (w 0x15c008800b0252 0x9442288b5108a 0x18cc42280350016 0x464228997048e)) (q (w 0x23400e863d01d9 0x2c47c401d82c2 0x9600580ea8043 0x36a014c00b1101) (w 0x2c142402b8016 0x2e00580dc805b 0x213c398840101bd 0x21441589e90356))))) (q (q (q (q (w 0x17dc2f688990a92 0x16d426080050baa 0x190433a886f05c6 0x18ac388867d0d6a) (w 0x1a442e825705da 0x5a017c0110ffa 0x1d0425a83f50802 0x4140384017896a)) (q (w 0x1c5437b8047117a 0x6bc0618309000e 0x214c145828d0266 0x65419e806305fe) (w 0x21a42b382d10bce 0x1acc344862b0daa 0x213c1ab84230d6e 0x1425a8201002e))) (q (q (w 0x95c094806910ba 0x1d2c0be80851056 0x1e00887fd005e 0x108c32d83570339) (w 0x230c4538049036e 0xc54341887300d6 0x1c3b485f7019a 0x21742da8817000a)) (q (w 0x214415825700d2 0x1ff4017874b02fa 0x1e3fe86330022 0x10dc0c3804108a1) (w 0x44415841308b2 0x1cc0434017800e 0x44009802f88b2 0xd630280068027)))) (q (q (q (w 0x4e00380130cc5 0x5c21b8a331299 0x261200bc0111056 0x18c442981c70a3a) (w 0x96c0ca8397034e 0x9b409181570fce 0x16402d830108aa 0x193c36a805312e6)) (q (w 0x1adc359887b0c56 0xb6c40b89e906ae 0xd442e40418b72 0x4c4278041002e) (w 0x1c002874b01c2 0xd5c40e8080802f 0x44002807d1056 0x4c4278663000e))) (q (q (w 0x269a003c007002e 0x1a24315825d05a6 0x27a4410401184ae 0x57c046861c8027) (w 0x57401f401785b6 0x7439f802112ce 0x34c34d82d10eae 0x10d40a0845b0fde)) (q (w 0x99c3fc87eb027e 0x99c44f82670a8a 0x7624e82670fe6 0x1b544348a3900c5) (w 0x27a435b86b30c56 0x5043fa845b0fde 0x7400f81e904ce 0x7600380050c06)))))) (q (q (q (q (q (w 0x1c00e8267113d 0x99c1fe8140803b 0x76003801d086a 0x5c21e80150e8d) (w 0x13f43028393078a 0x55c1e7856306ea 0x109439481c50b1e 0x1ad429c80490846)) (q (w 0x19d433e86db0c82 0x14bc18280670ec2 0x14424e883f1082 0x182c41080830b76) (w 0x4200ac49d009a 0x1a2436d820f032e 0x1ab4359802309a2 0xd5c12b83070d6e))) (q (q (w 0x1f7c00984d70a3a 0x20fc40488411042 0x50422e803d107a 0x182c085801500a2) (w 0x1600e8005000e 0xf0441c40078496 0x902009c0050023 0x24044bb4015800a)) (q (w 0x18f431d88c30762 0x4dc0d4401781de 0x1b433a85fb0bfa 0x95c2da82e305da) (w 0x1540fd88bc803b 0x1d2c00b801f92e6 0x21141bb8129003a 0x18cc00288390176)))) (q (q (q (w 0x4d43fe80bb1132 0x20e4429801510ba 0x17f40214015800a 0xc84036867500b2) (w 0x95c2da82e305da 0x288c17f800a8043 0x18ec060886f0ad6 0x45c0778371035e)) (q (w 0x843a5801f002e 0x217427b81290266 0x95c00288390002 0x211444c81490fce) (w 0x4d43fe8015000e 0x406a86328003 0x63fe80051072 0xddc00081d70ed1))) (q (q (w 0x214c31980051072 0x87407e400b8ffa 0x1914376853b03be 0x12940c185ff0152) (w 0x194c312871900d6 0x22c434386890c76 0xc4418a85f706e6 0x12ac2ea80cf03ae)) (q (w 0x20e400584f70c66 0x21740008769000a 0x1ff4003884500d2 0x430280128003) (w 0x46423580fa8003 0x191c310840f0146 0xf12003c1e10cda 0x42608005014a))))) (q (q (q (q (w 0x4e01c883a8017 0x4a00ac0a50ffd 0x1407140138c0a 0x2ab404a40178002) (w 0x40098016803f 0x2943f44013800a 0x5200bc001000a 0x41338001000a)) (q (w 0x861338000802b 0x1332011c015147a 0x743ab88a3003e 0x12f43ea837703ae) (w 0x1fdc22f88010b82 0x5401180210fde 0x409f801300a2 0xb840d88006802b))) (q (q (w 0x185435d835905ae 0x22b434b82270aae 0x6c2dd83770d72 0x101c12b825901aa) (w 0x402887f70fd6 0x8b400987d50ff2 0x5401080130faa 0x1082003c001007a)) (q (w 0x1fc02e856d07f2 0x23840148019001a 0x124c1e28157087a 0x18143a387610e52) (w 0xccc49a8165087e 0x35409f800506ee 0x182c028883f0c82 0x4c46386870c4a)))) (q (q (q (w 0x182c4108001000e 0x167c50b4005800e 0x1400b4015939e 0x5c3088006802f) (w 0x1a002c0050fbe 0x2c00240178c0a 0x6000803d002e 0x40098213000d)) (q (w 0x161ff800c8003 0x1da000c00f0001 0x1164043400792ce 0x3600080268017) (w 0x2172009c00100bd 0x5e3ff800f035a 0x4007833f10b9 0xbc4224017802e))) (q (q (w 0x13400b800f132e 0x5200bc0170062 0x66000809d0272 0x4600b800f0021) (w 0x5c052401b841a 0x1d2008c01b0022 0x181400840178002 0x3041f489c68023)) (q (w 0x7600687fc8037 0x403a800f0022 0x1ff401888b48023 0x32200fc00f006e) (w 0x7e00f8001045e 0x22a010c0010075 0x405e40238002 0x960008024804f))))))) (q (q (q (q (q (w 0x342017c00104a9 0x401540318002 0xd600080b88057 0x94a01bc0010111) (w 0x3c42240018002 0x4401b80148077 0x211413381bd0a5e 0x217200ac01f001e)) (q (w 0x5424e8019001e 0x4407240198c0a 0x294080401f8032 0x7c30280110386) (w 0x3c00e40198032 0x7e00a849d0032 0x3400880170591 0x4600a8019003e))) (q (q (w 0x1200ac3c510b9 0xea002c09707f2 0x8c0654019932e 0x3400c401f8042) (w 0x5c4274019802e 0xb2010c011001e 0x116420984b51412 0x224c02280048047)) (q (w 0x7c0c0815d00f6 0x1bc401289c50792 0x25344fb80850916 0x116401a822b086e) (w 0x592002c0110826 0x214c39880631116 0x152401980e9117a 0x231401484a30b2e)))) (q (q (q (w 0x5c01380310002 0x270a000c4c1002a 0x229c43788130b26 0x1d2c025863d0c76) (w 0x334002882b0002 0x5400b8009026a 0x1f0c4b940018982 0x7c2002c4b5002e)) (q (w 0xe741cc858f07a2 0x73c348832f1026 0xb4424088a710c6 0x21ec31e863f0c82) (w 0xd5c00280f30322 0x1d2c070882b0b6e 0x1da425a80070016 0x130400a80170002))) (q (q (w 0x8418382870006 0x1ff2001c019001e 0x540048003005e 0xe00c84c1001e) (w 0x5c004c0130fcd 0x20e2001c00f0006 0x6c2c1400b8072 0xac0ae856b02ee)) (q (w 0xd5c079863f039e 0x1c002882b01c2 0x442987690046 0x5403487fd0a3a) (w 0x6428c8a070982 0xc28c8a070012 0x6426080150016 0x74302800f0042))))) (q (w 0x1f9a000c017001e 0x198c0088013009e 0x10d400c800d0ffa 0xb800f0002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h20 h36 h44 h59 h63 h64 h92 h110 h120 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4081,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u120 Z2057 120),(R u64 (R u63 Z3265 63) 64)⟩,⟨Z335,(R u92 Z1326 92),Z2336,Z3572⟩,⟨Z645,(R u63 Z1557 63),(R Z2618 u59 59),Z3859⟩,⟨(R Z824 u76 76),Z1808,(R (R u120 Z2909 120) u128 128),Z3992⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R Z2138 u44 44),Z3325⟩,⟨(R u1 Z424 1),(R u92 Z1424 92),(R u63 Z2392 63),Z3665⟩,⟨(R Z694 u10 10),Z1591,(R u36 Z2661 36),Z3903⟩,⟨Z924,(R u37 Z1878 37),(R u121 Z2940 121),Z4014⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4135,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1218 120),(R Z2196 u59 59),Z3437⟩,⟨(R Z511 u76 76),(R u85 Z1481 85),Z2435,Z3724⟩,⟨Z751,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3947⟩,⟨Z972,(R u37 Z1915 37),(R u121 Z3029 121),Z4035⟩⟩,⟨⟨Z247,(R u121 Z1271 121),(R (R Z2271 u76 76) u100 100),Z3505⟩,⟨Z551,Z1518,Z2551,Z3789⟩,⟨(R u12 Z790 12),Z1755,Z2806,Z3972⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z3158,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4085,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R u57 Z2070 57),(R u64 (R u63 Z3271 63) 64)⟩,⟨Z346,Z1358,Z2344,Z3579⟩,⟨Z660,(R u63 Z1562 63),Z2636,Z3864⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1814 u100 100),(R u57 Z2918 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1167 85),(R Z2142 u10 10),Z3337⟩,⟨(R u65 Z440 65),(R u92 Z1431 92),Z2400,Z3694⟩,⟨Z703,Z1606,(R u120 Z2678 120),Z3909⟩,⟨Z930,(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u120 Z1223 120),Z2205,Z3452⟩,⟨(R u12 Z516 12),(R u85 Z1488 85),(R (R Z2482 u110 110) u128 128),Z3759⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),Z2753,Z3953⟩,⟨Z983,(R u101 Z1938 101),(R Z3050 u127 127),Z4040⟩⟩,⟨⟨Z287,Z1282,(R u37 Z2278 37),Z3521⟩,⟨Z557,Z1530,Z2573,Z3813⟩,⟨(R u12 Z796 12),(R Z1759 u100 100),(R u120 Z2838 120),Z3978⟩,⟨(R u85 Z1068 85),Z2011,(R u64 Z3174 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1132 21),Z2086,(R u64 Z3280 64)⟩,⟨Z375,(R (R Z1366 u28 28) u59 59),Z2353,Z3618⟩,⟨(R Z668 u69 69),Z1570,Z2643,Z3879⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),(R u57 Z2927 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),(R (R Z2168 u110 110) u122 122),Z3375⟩,⟨Z455,(R u92 (R Z1441 u76 76) 92),Z2412,Z3710⟩,⟨(R Z721 u110 110),(R u92 Z1633 92),(R u120 Z2686 120),Z3915⟩,⟨Z954,(R u101 (R Z1904 u69 69) 101),(R u57 Z2950 57),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1227 120),Z2219,Z3462⟩,⟨(R u12 Z520 12),Z1500,(R Z2486 u128 128),Z3775⟩,⟨Z777,Z1712,(R u120 Z2792 120),(R Z3963 u20 20)⟩,⟨(R u92 Z1024 92),(R u37 Z1959 37),(R (R Z3099 u122 122) u128 128),Z4047⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1311 u10 10) u28 28),(R u101 Z2313 101),Z3540⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1540,(R Z2591 u122 122),Z3830⟩,⟨Z807,Z1765,(R Z2858 u127 127),Z3983⟩,⟨(R u21 Z1080 21),(R u36 Z2029 36),(R (R Z3206 u122 122) u128 128),Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4098,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3319⟩,⟨Z403,(R u92 Z1375 92),Z2387,Z3653⟩,⟨Z675,Z1582,Z2647,Z3886⟩,⟨Z903,(R (R u36 Z1842 36) u44 44),(R u121 Z2936 121),Z4008⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4130,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1213,(R (R Z2191 u44 44) u59 59),Z3427⟩,⟨Z504,Z1447,Z2421,Z3716⟩,⟨Z747,(R u92 Z1644 92),(R u37 (R u21 Z2710 21) 37),(R Z3943 u20 20)⟩,⟨Z967,(R u37 Z1908 37),(R u57 Z2955 57),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4157,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u57 Z1242 57),Z2250,Z3488⟩,⟨Z530,Z1511,Z2511,Z3783⟩,⟨(R u12 Z784 12),(R u36 Z1727 36),Z2796,Z3967⟩,⟨(R u92 Z1035 92),(R u101 Z1987 101),(R u121 Z3137 121),Z4052⟩⟩,⟨⟨Z331,(R u92 Z1315 92),(R Z2325 u110 110),Z3566⟩,⟨Z622,Z1545,Z2598,Z3840⟩,⟨Z817,(R u36 Z1774 36),(R u120 Z2901 120),Z3987⟩,⟨(R u21 Z1086 21),(R u120 Z2047 120),(R u64 (R u63 Z3219 63) 64),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4082,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1109 85),(R Z2059 u100 100),(R u64 (R u63 Z3267 63) 64)⟩,⟨Z336,(R u92 Z1328 92),Z2340,Z3574⟩,⟨Z647,Z1558,(R Z2619 u59 59),Z3861⟩,⟨Z830,Z1809,(R (R u120 Z2910 120) u128 128),Z3995⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1158 85),(R (R Z2139 u10 10) u44 44),Z3327⟩,⟨(R Z429 u10 10),(R u92 Z1425 92),(R u63 Z2394 63),Z3666⟩,⟨(R Z697 u10 10),Z1596,(R u120 Z2674 120),Z3904⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1219,Z2198,Z3439⟩,⟨Z512,(R u85 Z1482 85),(R Z2457 u44 44),Z3742⟩,⟨Z752,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3950⟩,⟨Z980,(R u101 Z1932 101),(R u121 Z3039 121),Z4036⟩⟩,⟨⟨Z258,(R u121 Z1274 121),(R (R Z2273 u76 76) u100 100),Z3506⟩,⟨Z554,Z1519,Z2562,Z3791⟩,⟨Z793,Z1756,(R u63 Z2823 63),Z3973⟩,⟨(R u85 Z1060 85),(R u101 Z1999 101),(R u64 Z3160 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R u57 Z2074 57),(R u64 (R u63 Z3274 63) 64)⟩,⟨(R Z349 u69 69),(R (R Z1363 u28 28) u59 59),Z2346,Z3602⟩,⟨Z663,(R u63 Z1563 63),Z2639,Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1815 u100 100),(R u57 Z2924 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4121,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R (R Z2143 u10 10) u44 44),Z3339⟩,⟨(R u65 Z443 65),(R u92 Z1433 92),(R u63 Z2401 63),Z3703⟩,⟨Z709,Z1609,(R u120 Z2680 120),Z3910⟩,⟨Z931,(R u101 Z1894 101),(R u57 Z2947 57),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1224 120),Z2211,Z3454⟩,⟨(R u12 Z517 12),(R u85 Z1490 85),(R Z2483 u110 110),Z3763⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),(R Z2777 u56 56),Z3958⟩,⟨(R u92 Z1017 92),(R u101 Z1941 101),Z3052,Z4041⟩⟩,⟨⟨Z288,Z1288,(R u37 Z2285 37),Z3522⟩,⟨(R Z559 u76 76),Z1533,Z2586,Z3817⟩,⟨Z801,(R Z1760 u100 100),(R u120 Z2839 120),Z3979⟩,⟨(R u85 Z1069 85),Z2020,Z3178,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),(R u121 Z2093 121),(R u64 Z3283 64)⟩,⟨Z381,(R Z1367 u59 59),Z2382,Z3619⟩,⟨(R Z669 u69 69),(R u63 Z1571 63),Z2644,Z3880⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1834 36),(R u57 Z2928 57),Z4003⟩⟩,⟨⟨⟨Z87,Z4126,Z87,Z87⟩,Z1180,(R (R Z2169 u110 110) u122 122),Z3388⟩,⟨Z492,(R u92 (R Z1443 u76 76) 92),Z2413,Z3712⟩,⟨(R Z723 u110 110),Z1635,Z2688,Z3916⟩,⟨Z956,Z1905,(R u57 Z2952 57),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,(R u120 Z1228 120),Z2220,Z3465⟩,⟨(R u12 Z521 12),Z1501,(R (R Z2487 u110 110) u128 128),Z3776⟩,⟨(R u12 Z778 12),(R u36 Z1723 36),(R u120 Z2793 120),Z3964⟩,⟨(R u92 Z1026 92),(R u37 Z1961 37),Z3105,Z4048⟩⟩,⟨⟨Z300,(R (R Z1312 u10 10) u28 28),(R u101 Z2317 101),Z3546⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1541,(R Z2592 u122 122),Z3833⟩,⟨Z811,(R u36 Z1770 36),(R u120 Z2888 120),Z3984⟩,⟨(R u21 Z1081 21),(R Z2035 u56 56),(R (R (R Z3207 u110 110) u122 122) u128 128),Z4070⟩⟩⟩,⟨⟨⟨⟨Z35,Z4099,Z35,Z35⟩,(R u21 Z1143 21),(R u121 Z2106 121),Z3321⟩,⟨Z404,Z1393,(R u63 Z2388 63),Z3656⟩,⟨Z681,Z1584,Z2649,(R Z3900 u20 20)⟩,⟨(R Z904 u20 20),(R (R u36 Z1843 36) u44 44),(R u121 Z2937 121),Z4011⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4131,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1215 120),(R (R Z2193 u44 44) u59 59),Z3432⟩,⟨Z505,(R u21 Z1449 21),Z2426,Z3718⟩,⟨Z748,Z1646,(R u37 (R u21 Z2716 21) 37),Z3944⟩,⟨Z968,(R u37 Z1910 37),(R u57 Z2956 57),(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4159,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u57 Z1245 57),Z2252,Z3495⟩,⟨Z531,Z1512,(R u121 Z2516 121),Z3784⟩,⟨Z787,(R u36 Z1728 36),Z2797,Z3968⟩,⟨Z1038,(R u101 Z1995 101),(R u121 Z3138 121),Z4054⟩⟩,⟨⟨Z332,(R u92 Z1316 92),Z2330,Z3568⟩,⟨(R Z642 u5 5),Z1546,Z2604,Z3841⟩,⟨Z818,(R u36 Z1775 36),(R (R u120 Z2906 120) u128 128),Z3988⟩,⟨(R u85 Z1103 85),(R u120 Z2051 120),(R u64 (R u63 Z3220 63) 64),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4083,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),Z2064,(R u64 (R u63 Z3268 63) 64)⟩,⟨Z343,(R Z1339 u122 122),Z2341,Z3577⟩,⟨Z648,Z1559,Z2626,Z3862⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R (R u120 Z2911 120) u128 128),Z3996⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4117,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),(R (R Z2140 u10 10) u44 44),Z3328⟩,⟨(R u65 Z434 65),(R u92 Z1427 92),Z2395,Z3668⟩,⟨Z698,(R Z1601 u127 127),Z2675,Z3907⟩,⟨Z927,(R u101 Z1889 101),(R u121 Z2942 121),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1221 120),Z2201,Z3445⟩,⟨(R u12 Z513 12),(R u85 Z1484 85),Z2466,Z3746⟩,⟨Z753,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3951⟩,⟨Z981,(R u101 Z1934 101),(R u121 Z3040 121),Z4037⟩⟩,⟨⟨Z262,(R u121 Z1277 121),(R (R Z2274 u76 76) u100 100),Z3517⟩,⟨Z555,Z1524,Z2565,Z3792⟩,⟨(R u12 Z794 12),Z1757,(R u63 Z2824 63),Z3974⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),(R u64 Z3162 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R u64 Z3276 64)⟩,⟨(R Z352 u69 69),(R (R Z1364 u28 28) u59 59),Z2347,Z3613⟩,⟨(R Z665 u69 69),Z1565,Z2641,Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),(R u57 Z2925 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R (R Z2164 u110 110) u122 122),Z3341⟩,⟨(R u65 Z449 65),(R u92 Z1435 92),(R u63 Z2402 63),Z3707⟩,⟨Z711,(R u64 Z1622 64),Z2682,Z3911⟩,⟨Z934,(R u101 Z1895 101),(R u57 Z2948 57),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1225,Z2217,Z3456⟩,⟨(R u12 Z518 12),(R u85 Z1493 85),(R (R Z2484 u110 110) u128 128),Z3764⟩,⟨Z775,(R u101 (R u65 Z1703 65) 101),(R u120 Z2790 120),Z3959⟩,⟨(R u92 Z1020 92),(R Z1957 u110 110),(R (R (R Z3076 u28 28) u44 44) u59 59),Z4042⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1309 u10 10) u28 28),(R u37 Z2287 37),Z3524⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1536,(R Z2588 u122 122),Z3821⟩,⟨Z805,(R Z1761 u100 100),(R u120 Z2842 120),(R Z3981 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2022 36),Z3183,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),(R u121 Z2096 121),Z3317⟩,⟨Z401,(R u92 Z1369 92),Z2383,Z3620⟩,⟨(R Z670 u69 69),(R u63 Z1572 63),Z2645,Z3881⟩,⟨Z883,(R (R u36 Z1839 36) u44 44),(R (R u57 Z2929 57) u59 59),Z4004⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4127,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1190,Z2170,Z3395⟩,⟨Z495,(R u92 (R Z1444 u76 76) 92),Z2415,Z3713⟩,⟨Z724,(R u92 Z1637 92),(R u120 Z2691 120),Z3940⟩,⟨(R Z957 u20 20),(R u37 Z1906 37),(R u57 Z2953 57),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4152,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1235,Z2221,Z3467⟩,⟨(R u12 Z522 12),Z1506,Z2488,Z3780⟩,⟨(R u12 Z782 12),(R u36 Z1724 36),(R u120 Z2794 120),Z3965⟩,⟨(R u92 Z1032 92),(R u101 Z1985 101),(R u63 (R u57 Z3106 57) 63),Z4050⟩⟩,⟨⟨(R Z323 u5 5),(R Z1313 u10 10),(R u101 Z2320 101),Z3563⟩,⟨Z618,Z1542,(R Z2593 u122 122),Z3835⟩,⟨Z812,(R u36 Z1771 36),(R u120 Z2897 120),Z3985⟩,⟨(R u21 Z1083 21),(R u120 Z2045 120),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1145 21),Z2112,Z3322⟩,⟨Z405,(R u92 Z1421 92),Z2389,Z3658⟩,⟨Z687,Z1585,(R u36 Z2650 36),Z3901⟩,⟨(R Z906 u20 20),(R (R u36 Z1844 36) u44 44),(R u121 Z2938 121),Z4012⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4133,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1216,(R (R Z2194 u44 44) u59 59),Z3433⟩,⟨(R Z506 u76 76),(R u21 Z1452 21),(R Z2432 u127 127),Z3721⟩,⟨Z749,(R Z1656 u128 128),(R u37 (R u21 Z2719 21) 37),Z3945⟩,⟨Z969,(R u37 Z1912 37),(R u121 Z3027 121),(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z173,Z4165,Z173,Z173⟩,(R u57 Z1251 57),Z2255,Z3500⟩,⟨Z532,Z1513,Z2537,Z3786⟩,⟨(R u12 Z788 12),Z1729,Z2799,Z3970⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),(R u121 Z3150 121),Z4055⟩⟩,⟨⟨Z333,(R u92 Z1317 92),Z2333,Z3569⟩,⟨(R Z643 u5 5),Z1547,(R Z2615 u59 59),Z3854⟩,⟨Z819,Z1782,(R (R u120 Z2907 120) u128 128),Z3990⟩,⟨(R u85 Z1104 85),Z2052,(R u64 (R u63 Z3221 63) 64),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R u57 Z2067 57),(R u64 (R u63 Z3270 63) 64)⟩,⟨Z344,Z1341,Z2342,Z3578⟩,⟨Z656,(R u63 Z1560 63),Z2630,Z3863⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1813 u100 100),(R u57 Z2917 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R (R Z2141 u10 10) u44 44),Z3331⟩,⟨(R u65 Z437 65),(R u92 Z1429 92),(R u63 Z2399 63),Z3670⟩,⟨Z700,(R Z1603 u127 127),Z2677,Z3908⟩,⟨Z929,(R u101 Z1890 101),(R u121 Z2943 121),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,Z2203,Z3446⟩,⟨(R u12 Z515 12),(R u85 Z1487 85),Z2468,Z3756⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3952⟩,⟨Z982,(R u101 Z1937 101),(R u121 Z3041 121),Z4039⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1280 121),(R (R Z2275 u76 76) u100 100),Z3519⟩,⟨Z556,Z1529,Z2567,Z3810⟩,⟨(R u12 Z795 12),Z1758,(R Z2829 u56 56),Z3975⟩,⟨(R u85 Z1066 85),Z2009,(R u64 Z3173 64),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R u64 Z3277 64)⟩,⟨Z353,(R (R Z1365 u28 28) u59 59),Z2348,Z3615⟩,⟨(R Z666 u69 69),(R u63 Z1566 63),Z2642,Z3875⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1828 36),(R u57 Z2926 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R (R Z2166 u110 110) u122 122),Z3372⟩,⟨(R u65 Z450 65),(R u92 Z1438 92),Z2409,Z3708⟩,⟨(R Z720 u110 110),(R Z1627 u28 28),(R u120 Z2684 120),Z3912⟩,⟨Z936,(R u101 Z1898 101),(R u57 Z2949 57),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1226 120),Z2218,Z3458⟩,⟨(R u12 Z519 12),Z1496,(R (R Z2485 u110 110) u128 128),Z3769⟩,⟨Z776,(R u101 (R u65 Z1704 65) 101),(R u120 Z2791 120),Z3962⟩,⟨(R u92 Z1023 92),Z1958,(R u92 Z3088 92),Z4043⟩⟩,⟨⟨(R Z297 u69 69),(R Z1310 u28 28),(R u37 Z2291 37),Z3525⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1539,(R Z2589 u122 122),Z3823⟩,⟨Z806,(R Z1762 u100 100),Z2851,(R Z3982 u20 20)⟩,⟨(R u21 Z1079 21),Z2026,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4097,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R u121 Z2100 121),Z3318⟩,⟨Z402,(R u92 Z1372 92),(R u63 Z2385 63),Z3652⟩,⟨Z671,Z1580,Z2646,Z3883⟩,⟨Z901,(R (R u36 Z1840 36) u44 44),(R u121 Z2935 121),Z4006⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4128,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1205 u20 20) u56 56),Z2188,Z3403⟩,⟨Z503,(R u92 (R Z1446 u76 76) 92),Z2417,Z3715⟩,⟨Z734,(R u92 Z1643 92),(R Z2697 u100 100),Z3942⟩,⟨(R Z959 u20 20),(R u37 Z1907 37),(R u57 Z2954 57),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4156,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1239 57),Z2222,Z3470⟩,⟨Z525,Z1507,(R u57 Z2490 57),Z3782⟩,⟨(R u12 Z783 12),(R u36 Z1726 36),(R u120 Z2795 120),Z3966⟩,⟨(R u92 Z1033 92),(R u101 Z1986 101),(R u63 (R u57 Z3118 57) 63),Z4051⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z1314 u10 10) u28 28),(R u101 Z2322 101),Z3564⟩,⟨Z619,Z1544,Z2594,Z3839⟩,⟨Z813,(R u36 Z1773 36),(R u120 Z2898 120),Z3986⟩,⟨(R u21 Z1085 21),Z2046,(R u64 (R u63 Z3215 63) 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1154,Z2117,Z3323⟩,⟨(R u1 Z417 1),(R u92 Z1422 92),(R u63 Z2390 63),Z3661⟩,⟨(R Z692 u10 10),Z1587,(R u36 Z2655 36),Z3902⟩,⟨Z922,(R u37 Z1874 37),(R u121 Z2939 121),Z4013⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1217 120),(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨(R Z508 u76 76),(R u85 Z1475 85),(R Z2434 u127 127),Z3722⟩,⟨Z750,Z1659,(R u37 (R u21 Z2720 21) 37),Z3946⟩,⟨Z971,(R u37 Z1913 37),(R u121 Z3028 121),Z4034⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u121 Z1265 121),Z2261,Z3501⟩,⟨Z538,Z1517,Z2541,Z3787⟩,⟨(R u12 Z789 12),Z1732,Z2804,Z3971⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),(R Z3155 u127 127),Z4056⟩⟩,⟨⟨Z334,(R u92 Z1325 92),Z2335,Z3570⟩,⟨(R Z644 u5 5),Z1553,(R Z2616 u59 59),Z3858⟩,⟨Z823,Z1785,(R u120 Z2908 120),Z3991⟩,⟨(R u85 Z1106 85),(R u120 Z2053 120),(R u63 (R Z3237 u59 59) 63),Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
