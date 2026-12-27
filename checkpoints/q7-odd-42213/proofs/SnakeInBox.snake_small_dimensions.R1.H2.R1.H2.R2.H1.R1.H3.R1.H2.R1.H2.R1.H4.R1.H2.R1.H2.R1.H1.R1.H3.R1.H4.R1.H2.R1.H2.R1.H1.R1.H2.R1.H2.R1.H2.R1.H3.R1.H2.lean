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
private def s2676425 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117658348077086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 162734700544036) (lf 14027432077) (lf 2023603)) (node (node (lf 17043571204103) (lf 126456722931776) (lf 17043571204103) (lf 17043571204103)) (lf 12953460881) (lf 1761367) (lf 3195139)) (node (lf 819742003734659206) (lf 35738221912093) (lf 6375989279) (lf 3506485)) (node (lf 2214846481) (lf 1614019) (lf 860261) (lf 3309933))) (node (node (node (lf 11074084997) (lf 14227767331) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 16040714439) (lf 7852564533)) (node (node (lf 44533509529617) (lf 1597547) (lf 44533509529617) (lf 44533509529617)) (lf 1482805) (lf 9076798002144061472918) (lf 3195149)) (node (lf 120407194820755) (lf 139101174472861) (lf 12986944728738600452128) (lf 3375433)) (node (lf 123705863954577) (lf 125908377182341) (lf 68726792429645) (lf 3506553))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 14027448465) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 14362173526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146124410372118) (lf 14967070875) (lf 3359007)) (node (lf 103914386186381) (lf 4228341815) (lf 107598678076773038304280644) (lf 3375445)) (node (lf 1351717) (lf 127008023044231) (lf 7449927727) (lf 105562780467216))) (node (node (node (lf 42333143965709) (lf 13087719478) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 14430134419) (lf 778303)) (node (node (lf 2080563207) (lf 15772467302) (lf 2080563207) (lf 2080563207)) (lf 12819341499) (lf 68725718556701) (lf 3522857)) (node (lf 88521357615247) (lf 4362592305) (lf 127008828350631) (lf 3539297)) (node (lf 3691307015) (lf 1679555) (lf 130857723101360) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 10604077086) (lf 1597573) (lf 1597573)) (lf 876591) (lf 1062963875027648652) (lf 1859795)) (node (node (lf 9961593105863934074886) (lf 138551351017536) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3959857203) (lf 1540278906820018198) (lf 3293443)) (node (lf 18790744086) (lf 68723570745373) (lf 123710025162911) (lf 3473719)) (node (lf 2214830097) (lf 1613893) (lf 16712016103) (lf 3309935))) (node (node (node (lf 13221601413) (lf 15033172003) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 16040714383) (lf 16712130743)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387172460461703204) (lf 136904298930391) (lf 3358995)) (node (lf 981871590655615122) (lf 139100905906333) (lf 123709958062288) (lf 3539273)) (node (lf 123708011454621) (lf 1630279) (lf 16980484325) (lf 3391869))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 15101206673) (lf 2072701)) (node (node (lf 99516339626117) (lf 125359358771296) (lf 99516339626117) (lf 99516339626117)) (lf 12819292311) (lf 53332555817045) (lf 3211553)) (node (lf 6936696433977169445004) (lf 96111964126363120197550110) (lf 130307766132933) (lf 3490133)) (node (lf 6778429477) (lf 5436399685) (lf 16040714415) (lf 123154966773776))) (node (node (node (lf 86321394720901) (lf 125356540198966) (lf 86321394720901) (lf 86321394720901)) (lf 4362477615) (lf 12544308438262509879364) (lf 1024097)) (node (node (lf 5838659591) (lf 16644923512) (lf 5838659591) (lf 5838659591)) (lf 16845889723) (lf 105181121531399715324264476) (lf 3309867)) (node (lf 105014032031887) (lf 12953575613) (lf 8781695141208057757862) (lf 3391845)) (node (lf 56628540137479) (lf 1794243) (lf 958547) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 7449747535) (lf 8389599349)) (node (node (lf 96217938927759) (lf 14362894422) (lf 96217938927759) (lf 96217938927759)) (lf 3959840787) (lf 119311441748167) (lf 3457285)) (node (lf 32437673631771) (lf 103916399665309) (lf 1008928926708973774) (lf 3408193)) (node (lf 4362346513) (lf 5704818693) (lf 909419) (lf 3473779))) (node (node (node (lf 7231862348606289805445) (lf 15435874339) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 5436465169) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 126458065109076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058197) (lf 136354476007638) (lf 3473689)) (node (lf 1286173) (lf 9298010295745849426076) (lf 1013431976446263456) (lf 3260747)) (node (lf 303139) (lf 5839052807) (lf 16980484269) (lf 3383707))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 91277957943850287122137102) (lf 6107603027) (lf 139105067180221)) (node (node (lf 810733704834072708) (lf 136354475212896) (lf 810733704834072708) (lf 810733704834072708)) (lf 16711606453) (lf 68725718605853) (lf 3211559)) (node (lf 846763051944411276) (lf 106115691372703) (lf 1044961022799544484) (lf 3473751)) (node (lf 88255274414894044026257412) (lf 180326886932550) (lf 16040960177) (lf 136349106503696))) (node (node (node (lf 112711552868493) (lf 136351656640566) (lf 112711552868493) (lf 112711552868493)) (lf 4362477585) (lf 12544308438262509879364) (lf 794689)) (node (lf 47832446984199) (lf 1548349) (lf 53332690001951) (lf 3178801)) (node (lf 8191210140627843104918) (lf 12953559201) (lf 1908841) (lf 3359079)) (node (lf 127005338427527) (lf 6241787981) (lf 1007667) (lf 136349911810076)))) (node (node (node (node (lf 4630814725) (lf 12886237248) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 14966989007) (lf 8389566565)) (node (node (lf 927837190414786694) (lf 15302418532) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 9076798002144061571270) (lf 3547567)) (node (lf 102815008792731) (lf 106115557138589) (lf 6510321745) (lf 3547567)) (node (lf 88521357631633) (lf 97926681115943859833552900) (lf 1958123) (lf 3375481))) (node (node (node (lf 4764917767) (lf 1925283) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 6510223377) (lf 136905708339416)) (node (node (lf 10403094675) (lf 138552693194836) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 8255152219) (lf 3391773)) (node (lf 10478164998020239958028) (lf 35738356211743) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 1351843) (lf 98531217821735768159698950) (lf 130307497500845) (lf 86871082516496))) (node (node (node (lf 9664798852) (lf 136351522422836) (lf 9664798852) (lf 9664798852)) (lf 12819226791) (lf 14430150867) (lf 139105000063164)) (node (node (lf 1237015) (lf 15772450916) (lf 1237015) (lf 1237015)) (lf 16644489396) (lf 53332555702301) (lf 3408169)) (node (lf 52231030431771) (lf 864796144299327662) (lf 13208364209916567371846) (lf 3293533)) (node (lf 1026915284114751620) (lf 745551) (lf 15906513073) (lf 10940022812))) (node (node (node (lf 774704907479523460) (lf 116561118134336) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879702673) (lf 118761551708308) (lf 8120967233)) (node (lf 100615985488007) (lf 68723570860061) (lf 52232909938719) (lf 3375413)) (node (lf 1318945) (lf 565315) (lf 8121032807) (lf 3539303)) (node (lf 3288653861) (lf 7315628109) (lf 13651140117477859147826) (lf 100066161770526))))) (node (node (node (node (node (lf 1106053) (lf 123155906297886) (lf 1106053) (lf 1106053)) (lf 162734700625958) (lf 15906480325) (lf 2056419)) (node (node (lf 25840603766799) (lf 12885778496) (lf 25840603766799) (lf 25840603766799)) (lf 864788446912544912) (lf 52232641372183) (lf 3227907)) (node (lf 18790744086) (lf 33538661785629) (lf 123710025195735) (lf 3522869)) (node (lf 4362346527) (lf 1630403) (lf 991337) (lf 3342701))) (node (node (node (lf 13221568645) (lf 14228414548) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 13893165199) (lf 7852433461)) (node (node (lf 10035389081661512728588) (lf 16643981379) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 1387141674136125476) (lf 9076798001593970114710) (lf 3293455)) (node (lf 120409073901723) (lf 103915996946589) (lf 123710025179297) (lf 3408201)) (node (lf 123708011454623) (lf 954875284410613892) (lf 68726792429613) (lf 3539321))) (node (node (node (lf 11208302727) (lf 100067638165556) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 15101206733) (lf 16980598971)) (node (node (lf 99516339626131) (lf 15772336214) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036613654) (lf 14698569883) (lf 3440927)) (node (lf 103914654638229) (lf 4228309039) (lf 107598678076773038304280612) (lf 3391829)) (node (lf 3557138469) (lf 963883583311200390) (lf 13503516619794991923246) (lf 13087408144))) (node (node (node (lf 9887797121270329483268) (lf 116560447045686) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452239) (lf 14698569875) (lf 8255168575)) (node (node (lf 3691241495) (lf 136354877866086) (lf 3691241495) (lf 3691241495)) (lf 12685107355) (lf 68725718491165) (lf 3162411)) (node (lf 105014166282395) (lf 4362575905) (lf 131407143297191) (lf 3309923)) (node (lf 6912663591) (lf 1794253) (lf 130857454665904) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (lf 876603) (lf 1695823) (lf 1859763)) (node (node (lf 9961593105864873598982) (lf 14227767363) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3557187603) (lf 1540282755446259734) (lf 3326211)) (node (lf 2293792) (lf 106115557187765) (lf 123710025097375) (lf 3506487)) (node (lf 4362346525) (lf 5704884293) (lf 16712016101) (lf 3482023))) (node (node (node (lf 11074183301) (lf 15033720928) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 8781650092566125265038) (lf 16577781975)) (node (node (lf 7674638247921714299016) (lf 117661971955796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387172460931489828) (lf 136904298930389) (lf 3375385)) (node (lf 981886983952629915) (lf 7084401006900703232156) (lf 1013431976446263456) (lf 3162443)) (node (lf 123708011454609) (lf 5839118407) (lf 15906676941) (lf 3416479))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 3154436111) (lf 1008921229322190992) (lf 8389501021)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 12282290327) (lf 53332555816989) (lf 3244321)) (node (lf 720662262378037388) (lf 106115691405495) (lf 130307497435301) (lf 3539285)) (node (lf 6778298373) (lf 1477237857751449668) (lf 131407143362735) (lf 125353990062096))) (node (node (node (lf 112709673787525) (lf 126456051843126) (lf 112709673787525) (lf 112709673787525)) (lf 3288719377) (lf 1531274456545771588) (lf 1024065)) (node (node (lf 5838921751) (lf 16912449643) (lf 5838921751) (lf 5838921751)) (lf 12550824091) (lf 1826911) (lf 3326251)) (node (lf 122606218076303) (lf 12953575601) (lf 9076843046387410583718) (lf 3457381)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 958515) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 12214255651) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 7449731143) (lf 8121131109)) (node (node (lf 113810124972175) (lf 15033172035) (lf 113810124972175) (lf 113810124972175)) (lf 92484965266054652776169490) (lf 122610110881991) (lf 3482023)) (node (lf 50029859676187) (lf 139100906021045) (lf 1008928926708908190) (lf 3440961)) (node (lf 6509830161) (lf 6778560517) (lf 876643) (lf 3506547))) (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 6510223437) (lf 206716307144808)) (node (node (lf 1204243) (lf 14227955796) (lf 1204243) (lf 1204243)) (lf 12148056213) (lf 136354476007636) (lf 3490073)) (node (lf 51131384569883) (lf 9298023808193998979228) (lf 123709555343520) (lf 3293515)) (node (lf 319523) (lf 6912794631) (lf 15906480301) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 126455917625396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 5704933395) (lf 16980590828)) (node (node (lf 954862087519248530) (lf 138553498501216) (lf 954862087519248530) (lf 954862087519248530)) (lf 16711688375) (lf 53332555767885) (lf 3227943)) (node (lf 846764701413179532) (lf 106115691307167) (lf 1062975421309026468) (lf 3490135)) (node (lf 125906229502117) (lf 180326886932548) (lf 16040730801) (lf 138548129792016))) (node (node (node (lf 95118293049477) (lf 138550679928886) (lf 95118293049477) (lf 95118293049477)) (lf 11215908654132681342992) (lf 1531287651155091524) (lf 8389599329)) (node (lf 100615985488019) (lf 35738222026805) (lf 6510338127) (lf 3211569)) (node (lf 8191210140627843104910) (lf 106115557105825) (lf 7047274597) (lf 3408231)) (node (lf 127005875298439) (lf 7315529805) (lf 811091) (lf 138548935098396)))) (node (node (node (node (lf 1170973288927690757) (lf 1597475) (lf 1170973288927690757) (lf 1170973288927690757)) (lf 1532067) (lf 16040730831) (lf 8389566549)) (node (node (lf 927837191354310790) (lf 15435874371) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550856883) (lf 8191327264458147414166) (lf 3358983)) (node (lf 120407194837147) (lf 139101174472885) (lf 53332555735073) (lf 3227973)) (node (lf 106113677910173) (lf 125908377247941) (lf 1925347) (lf 3408249))) (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 12396644407632502292496) (lf 2056315)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 6376087635) (lf 3440925)) (node (lf 88521223397525) (lf 4362592311) (lf 15504023779) (lf 3211601)) (node (lf 1368227) (lf 127008023109831) (lf 9298226494919463764140) (lf 10939924496))) (node (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 14698586323) (lf 16980476092)) (node (node (lf 2080563219) (lf 136354743648356) (lf 2080563219) (lf 2080563219)) (lf 16644571318) (lf 68725987057693) (lf 3424553)) (node (lf 86441664369572614550798358) (lf 864796144299262110) (lf 13208364209916567371814) (lf 3342685)) (node (lf 1368103) (lf 876635) (lf 130857723298000) (lf 98966515908636))) (node (node (node (lf 918828891648401540) (lf 117660629778496) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 972894631594852500) (lf 1729450434685042752)) (node (lf 118208171532423) (lf 35738221977645) (lf 6376087583) (lf 3391797)) (node (lf 2214846493) (lf 581699) (lf 860263) (lf 3178861)) (node (lf 7046750245) (lf 100344827939109294114897932) (lf 2056439) (lf 105563719991326))))) (node (node (node (node (node (lf 1204357) (lf 125354929586206) (lf 1204357) (lf 1204357)) (lf 162734700625956) (lf 13758931085) (lf 2056403)) (node (node (lf 43432789811215) (lf 15772155968) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 1540282755446358086) (lf 3252619)) (node (lf 18790744086) (lf 68723570810925) (lf 123710025195679) (lf 3359031)) (node (lf 6509830175) (lf 1728707) (lf 15638257893) (lf 3211631))) (node (node (node (lf 10000375941) (lf 14362001443) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 16040845519) (lf 16712130791)) (node (node (lf 10035389090457605750796) (lf 16644595832) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11363716799950764785700) (lf 123709622509781) (lf 3457297)) (node (lf 120409073868947) (lf 139100905971885) (lf 123710025113761) (lf 3457353)) (node (lf 106113677893777) (lf 1026932878448541828) (lf 13429720636300764741676) (lf 3187075))) (node (node (node (lf 13355786375) (lf 105565196386356) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 123709085556881) (lf 16846119099)) (node (node (lf 117108525670547) (lf 136353804124246) (lf 117108525670547) (lf 117108525670547)) (lf 12282388647) (lf 16846119067) (lf 3490079)) (node (lf 103914654638221) (lf 4228309023) (lf 107598678058756990325784612) (lf 3424597)) (node (lf 6778363941) (lf 1035941177349128326) (lf 16040911055) (lf 116557896908816))) (node (node (node (lf 9887797121271134814221) (lf 117659958689846) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 1720442135247568958)) (node (node (lf 5838725143) (lf 138553901154406) (lf 5838725143) (lf 5838725143)) (lf 16845873339) (lf 105181121531399715726983196) (lf 3195179)) (node (lf 122606352326807) (lf 4362477601) (lf 9076870068535266394310) (lf 3342691)) (node (lf 6912532487) (lf 1695939) (lf 129757943038128) (lf 116558702215196)))) (node (node (node (node (lf 1335431) (lf 138549069316126) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 5436465223) (lf 1728691)) (node (node (lf 87420906365063) (lf 14228676692) (lf 87420906365063) (lf 87420906365063)) (lf 3959873587) (lf 12617996332616565440534) (lf 3350935)) (node (lf 1269787) (lf 106115557187741) (lf 122610245099679) (lf 3522871)) (node (lf 6509830173) (lf 6778626117) (lf 136355080093924) (lf 3359091))) (node (node (node (lf 13221666949) (lf 15301640227) (lf 13221666949) (lf 13221666949)) (lf 90673421238059478307602444) (lf 1712209) (lf 16577781943)) (node (node (lf 7674638256168252850316) (lf 123159530176596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058227) (lf 123159866687700) (lf 3408153)) (node (lf 981886983818403986) (lf 9298023808194401697964) (lf 123709958062240) (lf 3195211)) (node (lf 864779649745649808) (lf 6912860231) (lf 15906676909) (lf 3441021))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 1728595) (lf 8389369917)) (node (node (lf 117110136348821) (lf 15033262176) (lf 117110136348821) (lf 117110136348821)) (lf 9076653868811560468630) (lf 68725718605909) (lf 3178789)) (node (lf 846764701413228692) (lf 106115691405471) (lf 1062977070778040516) (lf 3359063)) (node (lf 55528357404677) (lf 180325276237892) (lf 1076488969238724782) (lf 126453501706256))) (node (node (node (lf 95118293082253) (lf 12214689846) (lf 95118293082253) (lf 95118293082253)) (lf 4362477613) (lf 1531287651155091538) (lf 991329)) (node (node (lf 47832446984211) (lf 16913358972) (lf 47832446984211) (lf 47832446984211)) (lf 16845856923) (lf 6510338139) (lf 3391789)) (node (lf 7010483411371519295630) (lf 12953575585) (lf 9076870068535266164902) (lf 3506533)) (node (lf 100617059360903) (lf 1679437) (lf 1007715) (lf 126454307012636)))) (node (node (node (node (lf 873787397950718084) (lf 12215148598) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 5302181903) (lf 8121131093)) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (lf 12282405043) (lf 122610110881943) (lf 3514795)) (node (lf 10404369013426501156891) (lf 139100906021021) (lf 1843297) (lf 3506497)) (node (lf 6510092321) (lf 55531042086981) (lf 1007723) (lf 3539315))) (node (node (node (lf 4764852231) (lf 1925155) (lf 4764852231) (lf 4764852231)) (lf 12684992677) (lf 5436448785) (lf 16712130777)) (node (node (lf 10109185075051814371347) (lf 15772319828) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 103915996881045) (lf 1794139) (lf 3522841)) (node (lf 51131384602653) (lf 1564735) (lf 1859683) (lf 3342667)) (node (lf 417827) (lf 56630687948871) (lf 139104127590605) (lf 3539327))) (node (node (node (lf 9195012228) (lf 12080472116) (lf 9195012228) (lf 9195012228)) (lf 12819243183) (lf 6107619411) (lf 139105000063164)) (node (node (lf 954862087049461892) (lf 126459138850916) (lf 954862087049461892) (lf 954862087049461892)) (lf 16711688373) (lf 68725987057749) (lf 3309863)) (node (lf 1302559) (lf 105015911309471) (lf 1062977070777794724) (lf 3539287)) (node (lf 125906229436549) (lf 647245) (lf 15906709713) (lf 86871887822876))) (node (node (node (lf 112710479093893) (lf 12885450816) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783057) (lf 119311307415701) (lf 8389599297)) (node (lf 118208171532435) (lf 33539064504349) (lf 6510338079) (lf 3277107)) (node (lf 8191210140627843072142) (lf 869299194305052832) (lf 7047274597) (lf 3457383)) (node (lf 819750800901554310) (lf 6241755205) (lf 811059) (lf 10940039198)))) (node (node (node (node (lf 9463472261) (lf 1335363) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 14027448463) (lf 8389566517)) (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 9076798002144061571222) (lf 3383707)) (node (lf 120407060603027) (lf 106115557073053) (lf 6510321697) (lf 3211591)) (node (lf 123705863954589) (lf 117111747289221) (lf 2056427) (lf 3449251))) (node (node (node (lf 9666409167489918418951) (lf 16644333688) (lf 9666409167489918418951) (lf 9666409167489918418951)) (lf 15906349229) (lf 15101206735) (lf 1024123)) (node (node (lf 12013756563) (lf 125358687682646) (lf 12013756563) (lf 12013756563)) (lf 1396149973036711974) (lf 6376087579) (lf 3490077)) (node (lf 103914654638235) (lf 4362592303) (lf 8634112179769926238370) (lf 3293521)) (node (lf 1466531) (lf 118211393151111) (lf 1957999) (lf 98965710602256))) (node (node (node (lf 15944059559941) (lf 105565330604086) (lf 15944059559941) (lf 15944059559941)) (lf 16040452263) (lf 14295916691) (lf 909407)) (node (node (lf 3691175955) (lf 138553766936676) (lf 3691175955) (lf 3691175955)) (lf 16644571316) (lf 68725718556749) (lf 3457321)) (node (lf 86441664369572614550765582) (lf 860289795624386718) (lf 13208337187768711561254) (lf 3318163)) (node (lf 3691372583) (lf 12175328519692063703106) (lf 130857723297968) (lf 100066027552796))) (node (node (node (lf 918828892453732493) (lf 123158187999296) (lf 918828892453732493) (lf 918828892453732493)) (lf 12953460909) (lf 117112082825364) (lf 3162371)) (node (lf 118209782210711) (lf 35738221977629) (lf 6376054863) (lf 3424565)) (node (lf 18144022470673) (lf 680003) (lf 8121032805) (lf 3195245)) (node (lf 162730942447652) (lf 14027432133) (lf 2023651) (lf 10603749406))))) (node (node (node (node (node (lf 1335429) (lf 126454441230366) (lf 1335429) (lf 1335429)) (lf 483373) (lf 15906480269) (lf 2056371)) (node (node (lf 43432789794823) (lf 136352327729216) (lf 43432789794823) (lf 43432789794823)) (lf 3691421747) (lf 1540282755446358038) (lf 3260675)) (node (lf 2293782) (lf 68723570810909) (lf 123710025162959) (lf 3408183)) (node (lf 53330676293663) (lf 1859779) (lf 136904835916005) (lf 3285391))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 14966972559) (lf 16712130775)) (node (node (lf 10035389090458612408334) (lf 16912449603) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 1387172460931489842) (lf 136903762043093) (lf 3522833)) (node (lf 837756402579759250) (lf 139100905971869) (lf 123709622460577) (lf 3490121)) (node (lf 123705863938193) (lf 1026937276495052932) (lf 13429788191944845393964) (lf 3219847))) (node (node (node (lf 10134610055) (lf 12080144436) (lf 10134610055) (lf 10134610055)) (lf 4228259887) (lf 14027432081) (lf 1135045110511911098)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (lf 12819292327) (lf 1126021967331868826) (lf 3522847)) (node (lf 103914386137229) (lf 4228243487) (lf 107598678076773038304034852) (lf 3473749)) (node (lf 3557072901) (lf 1035945575395639430) (lf 16040911023) (lf 117657408552976))) (node (node (node (lf 9887797121271134789636) (lf 123157516910646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1450033) (lf 1744981) (lf 1024121)) (node (node (lf 3691175943) (lf 16643981419) (lf 3691175943) (lf 3691175943)) (lf 12819325083) (lf 105181121531399715726917660) (lf 3244331)) (node (lf 122606218076311) (lf 11806208975238779502624) (lf 9076870068535266394278) (lf 3375461)) (node (lf 56628540203047) (lf 1794255) (lf 958563) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 6376005711) (lf 1126035161941164210)) (node (node (lf 96216999387271) (lf 14362001475) (lf 96216999387271) (lf 96216999387271)) (lf 3691405331) (lf 122610110882003) (lf 3416479)) (node (lf 17044376608787) (lf 139101174472891) (lf 122609976598687) (lf 3211583)) (node (lf 53330676293661) (lf 6778691653) (lf 893035) (lf 3391859))) (node (node (node (lf 13221798021) (lf 15302156388) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 6510223439) (lf 16577650871)) (node (node (lf 7674638256168252850312) (lf 125358553464916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058213) (lf 136354006221012) (lf 3424537)) (node (lf 981886983952621714) (lf 9298023808194401697948) (lf 123709957996704) (lf 3244363)) (node (lf 1335331) (lf 6912925767) (lf 16980484301) (lf 3359103))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 7449468943) (lf 5839167571) (lf 114852565098911132447113276)) (node (node (lf 117110136283269) (lf 15772418144) (lf 117110136283269) (lf 117110136283269)) (lf 12953510069) (lf 51133398294557) (lf 3309861)) (node (lf 846764701413228684) (lf 106115691372719) (lf 1062977070778040484) (lf 3408215)) (node (lf 55528894275589) (lf 180326886850628) (lf 16040960209) (lf 9664552976))) (node (node (node (lf 112710479126669) (lf 15772074038) (lf 112710479126669) (lf 112710479126669)) (lf 3288702993) (lf 1531287650685304900) (lf 991297)) (node (node (lf 47832447049751) (lf 138555109113976) (lf 47832447049751) (lf 47832447049751)) (lf 9224227824150620029082) (lf 6510338135) (lf 3440943)) (node (lf 8191075032088930599054) (lf 12953559217) (lf 9076870067985174806694) (lf 3539301)) (node (lf 127005875364007) (lf 5436448837) (lf 1007699) (lf 10469859356)))) (node (node (node (node (lf 1089541) (lf 12885426211) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 14027448519) (lf 8121131061)) (node (node (lf 113811198828687) (lf 15301640259) (lf 113811198828687) (lf 113811198828687)) (lf 12550840499) (lf 118211661586583) (lf 3522821)) (node (lf 87421711769747) (lf 106115557138605) (lf 6510338129) (lf 3522881)) (node (lf 87046201075363972919820304) (lf 55531042021381) (lf 1941739) (lf 3252619))) (node (node (node (lf 2617434119) (lf 1335403) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 53331750395921) (lf 16712016089)) (node (node (lf 10134659219) (lf 136353669906516) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 6376104027) (lf 3293467)) (node (lf 10478164998020239958042) (lf 4362592315) (lf 6913040483) (lf 3391821)) (node (lf 811043) (lf 56630687883271) (lf 139104127590573) (lf 3211649))) (node (node (node (lf 9664798854) (lf 15772057652) (lf 9664798854) (lf 9664798854)) (lf 16040468655) (lf 5839151123) (lf 16980590780)) (node (node (lf 954862087519248516) (lf 15301697636) (lf 954862087519248516) (lf 954862087519248516)) (lf 12886393012) (lf 53332555767837) (lf 3375401)) (node (lf 17044242358287) (lf 105015642808479) (lf 1892455) (lf 3277149)) (node (lf 810742502000967812) (lf 745549) (lf 15906709681) (lf 10469269532))) (node (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (lf 12953460911) (lf 118761551708356) (lf 8389402689)) (node (lf 118209782145171) (lf 68723570860085) (lf 6376087639) (lf 3309875)) (node (lf 8191210140077751713934) (lf 1597507) (lf 8121032807) (lf 3506535)) (node (lf 1035923583015338118) (lf 7315497029) (lf 679987) (lf 98966650126366)))) (node (node (node (node (lf 10000343173) (lf 1597603) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 14966972615) (lf 7852564565)) (node (node (lf 44533509398541) (lf 1925187) (lf 44533509398541) (lf 44533509398541)) (lf 6863008549520194945170) (lf 9076770979996205891734) (lf 3178765)) (node (lf 120409073885339) (lf 139101174472877) (lf 6510223393) (lf 3342663)) (node (lf 106113677910161) (lf 125907840311429) (lf 1941613) (lf 3473785))) (node (node (node (lf 9597689991) (lf 16912449571) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 123709085573265) (lf 8389615675)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 1396149973036711958) (lf 14967070931) (lf 3522845)) (node (lf 86322065875085) (lf 4362592287) (lf 1876069) (lf 3342673)) (node (lf 1859747) (lf 127007486173319) (lf 7449927759) (lf 100065222246416))) (node (node (node (lf 24740957921293) (lf 12214362166) (lf 24740957921293) (lf 24740957921293)) (lf 12819226767) (lf 14698602707) (lf 909375)) (node (node (lf 5838659603) (lf 15435915366) (lf 5838659603) (lf 5838659603)) (lf 1531963) (lf 51132995575837) (lf 3506473)) (node (lf 88521357615255) (lf 1581121) (lf 128108608413863) (lf 3514795)) (node (lf 6912598055) (lf 1695949) (lf 1071986469257216176) (lf 105563585773596))) (node (node (node (lf 918828892453707908) (lf 125357211287616) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 118761551593620) (lf 3187075)) (node (lf 118209782145159) (lf 68723839311925) (lf 6376054815) (lf 3473717)) (node (lf 53328528793629) (lf 811075) (lf 8121032805) (lf 3244397)) (node (lf 1333122667527847972) (lf 15906513101) (lf 2023635) (lf 116558836432926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x121a478c3af0909 0x1eac3b448f3889e 0x1a743a6848a91eb 0x13c447bc1090d56) (w 0xa1c31182a691f3 0x23f63d8874c91f7 0x17d416048ff8e42 0x1a543ba870b0aba)) (q (w 0x122c3a887530d26 0x1a4e1d7857b03c6 0x1aac480c7b10e09 0xa1c08282bf1207) (w 0x1ea63d587a8920b 0x8341a181dd0579 0x434186850dce 0x24261318098920f))) (q (q (w 0x242e300860b0acd 0xe92486c0eb0209 0x11dc23c85a9005a 0x243e22d86410ca6) (w 0x4ee09d80b9024d 0x52c0a982e3025d 0x244e47e86aa9223 0x121a48ac109090e)) (q (w 0x181423c49178bee 0xa1c15f49198ca6 0x113c236491b81de 0x1ebe3d887ae923b) (w 0x126e24d85ff0941 0x17dc2f482fd054d 0xa7414d812c8943 0x216c2d48850923f)))) (q (q (q (w 0x22e42d488ae9243 0x24962fd86529247 0x234c44481a31019 0xd341a9821c924f) (w 0x24a629b8558869b 0x1d0235cc7ab0d71 0x221a495c74d0f62 0x24b6468880b0346)) (q (w 0x1cb2388c7ab0e21 0x1e342fc492f8f4e 0x1e7437e478d8d3a 0x1dd43c587508dfb) (w 0x24ce48086f89263 0x1d0a49ac5f30a89 0x1c4437d49378f56 0x1d12388c2a306ce))) (q (q (w 0x142424e47458f3a 0x1c4c37e82aa9273 0x1c4638883670bd6 0xaa249dc7050579) (w 0x17ac151493d850e 0x16a432d42a38556 0x1a5634a86bc8557 0xf74374875d0e65)) (q (w 0x19a447746bd841a 0x250618d8656927f 0x11ae23585e908e5 0x1baa239c2f10cad) (w 0x1e6a375c20d0d1a 0x11e24a1c6fb0f56 0x17d42a2494588b2 0x25261938656928f))))) (q (q (q (q (w 0x1bea4a5c6430439 0x229400a494d8f56 0x16bc32d48a5907a 0x1d243af8700929f) (w 0x254e23782a912a3 0x25563b5878b0e8d 0x1d224abc54508de 0x188c4a947498ebe)) (q (w 0x256e2cf865a92b3 0x1dc24aec5090935 0x15743b3895f8f62 0x258e32084c692c3) (w 0x8324b2c5f708dd 0x19bc43e46e98dd2 0x118c08e84c692cf 0x7d410b829e823b))) (q (q (w 0x1eb2231c1bb05aa 0x189431c46fd8dfa 0x25ae19d82bc92d3 0x25b637d87ab0db1) (w 0x1b6e36d879d0e25 0x5b420f84c10a21 0x1914307451182ea 0x25c6277848492df)) (q (w 0x1e124b9c5f7054d 0x24be2e183dd125e 0x1a0a4bac2530bc5 0x437389778f2e) (w 0xc4c192821c92f3 0x44bb872e8627 0x1eac391497787ba 0x46c263497b8e86)))) (q (q (q (w 0x25fe14382bc92fb 0x8724c0c06f0151 0x151218ac3150652 0xb9c1ac49838392) (w 0x1a2a173c17502de 0xa6406043598d1a 0x1a7c3d2872a8d17 0x17cc2a0468d87ba)) (q (w 0x1d0c3b48469130b 0x8d410e47698d1e 0x262614d860e930f 0x118c30784c50c8d) (w 0x5cc0ba80bb092e 0x1d7c3a9446380a2 0x11ba3a9c70b092f 0x135c236498b8be6))) (q (q (w 0x16042a2498d8c46 0xe3c43f498f8392 0x105c2d983ea9323 0x264e1c185e30bba) (w 0x26562f182330bb5 0x7d24cbc4a70c71 0x1d4c160499984a6 0x3ac143848b0ea7)) (q (w 0x14443fd499b89de 0x144628a8179030a 0x1c9a47cc0e511f1 0xf4436f899d8ebe) (w 0x1ad634c86b4933f 0x167c2ee49a18216 0x36408449a384ce 0x16044cf8200934b)))))) (q (q (q (q (q (w 0x269e1c78468933f 0x23a2c7450f59 0x24ea341c6850d06 0x1ab408546858d3a) (w 0x11b449589708f5b 0x17dc236493b889e 0x94c1ba49a98552 0x25ec1e749ab84b2)) (q (w 0x178c1ff85ba935b 0x16041e749af8bba 0x26ce21685e29363 0x20024dac11902e1) (w 0x25ba4dbc4ef09ea 0xe3c428496f88be 0x26ee1c788689373 0x1c32370c6990dc1))) (q (q (w 0x1a64381470d8d32 0x1c0e4bc820c8d33 0xaf2373c6e70419 0x1cbc1ee49798bea) (w 0xc2e185821c8e5f 0xc4619183110439 0x26224dec8850fbe 0x94c10e81f50c86)) (q (w 0x26fe0dd85e3132a 0x270637d87ab0d59 0x23d439149c38216 0x271e4b282a8938b) (w 0xaa24e4c8f50db1 0xd1448249cb8c46 0x21124e6c0e3120b 0x1e2c39249cf8ce2)))) (q (q (q (w 0xa7a4e8c6b10e4b 0x2744085429f817a 0x27564bd846e93a7 0x54a4ebc1851399) (w 0x16dc2a749d980d2 0x277607182c293b7 0x16bc4c982310cb5 0x190432183eb043a)) (q (w 0x264a4efc60f1327 0xe0c162860f0b3a 0x158c2af86250376 0x264e0f783bb0ac2) (w 0x264c4f0c4910c71 0x131a4c9c55f0c4a 0x7d410b82d5053e 0x278e32080510376))) (q (q (w 0x27960ca818d0fbd 0x278c16b82ad0cad 0x16bc1f586410c1e 0x18941c184930bba) (w 0x94c10c83bb0ac6 0x264c02881bb03ea 0x422156c55f0ac2 0xab431c49939206)) (q (w 0x18944f0855f0c4a 0x24dc35642ad8abe 0x19fc33e800093c3 0x19fe16988888cfb) (w 0x67c23149e38ce2 0x118c4eb880c88c7 0x178c4d785ab0896 0x96c12c82530bba))))) (q (q (q (q (w 0x7d442d820f042e 0x21cc31c849305aa 0x6ec28a862513c6 0x15842b1855f00a2) (w 0x19c444488ed0776 0x112e1a289dc84b3 0x96633482ad04b1 0x1ac4156c78b0db9)) (q (w 0x1b764cd887288c7 0x18944f1c4ad0c71 0x964233855f0a2a 0x279e489848884b3) (w 0x27a622780eb121a 0x12224f5c44f12e1 0x19c444447538ea6 0x27be34c89ca93db))) (q (q (w 0x11b44f8c9e10209 0x6c40da89ca93e7 0x27de073810893eb 0x1aba4fcc18511f1) (w 0xa6c17746af8f3a 0x26660dd89988f3b 0x27ee43d82d310c9 0x26aa4fec0e50ff1)) (q (w 0x178a4ffc3210336 0x280e1e18a01882e 0x1441c18879094e 0x281e1c183c2940b) (w 0x158c12986711409 0x157c312863904b2 0x282611e832a940b 0x195c329831505c6)))) (q (q (q (w 0x28364e082a89417 0x282c0bb4a0f8216 0x26fc47c86050ff6 0x108c20b841f0a22) (w 0xb1c33888850786 0xe0c0fa82d10596 0x158c02881bb0752 0x28142af86250ac2)) (q (w 0xe0c50145118902 0x284633888789407 0x12b41dd849113bd 0x157c28a8383116a) (w 0x7d416285610ac6 0x1c42162c0510376 0xbc40e48801067e 0x282c32b88bd02ee))) (q (q (w 0x26fc2ed86050b52 0x105c20f8a0104ce 0x230c42681950846 0xb14253887b140e) (w 0x7d416882cb058e 0x1440dd8a050a22 0x18e412c85610ac6 0x280a162c55f0c4a)) (q (w 0x267a288c639094e 0x177421689230392 0x266c4558491137e 0x86428888631096) (w 0xb54169899903ea 0x18941d48639058a 0x157c02881db0376 0x192412c85610ac6))))))) (q (q (q (q (q (q (w 0xb161d085508433 0x265a248c66910e5 0x280a288c55f0c4a 0x94c02885630abe) (w 0xb440fa45118a22 0x144602881bb0a22 0x14442b0c6691171 0x802288c21904b2)) (q (w 0xb024cdc1c90b02 0x1582382c69d0e0a 0x231a12cc21904b2 0x1b405646dd8dba) (w 0x27464e88108933f 0x11fa4efc27f0159 0x12844b84a018742 0x1a74347874d0df6))) (q (q (w 0x302250c6ab0d5a 0x1b72347c0c5022e 0x1284085469d83b6 0x20340ba81990fe6) (w 0x178c4ca88f90506 0xb1c1658889032a 0x231c34e81ef05a6 0x108c1dd866910b6)) (q (w 0x157c1d4841f082e 0x86628882190ac6 0x8641c189970785 0x157c028862504b2) (w 0x9663d887208433 0x12721e1c7b10dad 0xbac30744a188b2 0xb8c196451185da)))) (q (q (q (w 0x157e12d8098865b 0xcca185c3170615 0x153a108c32f0422 0xcbe2a883178806) (w 0x150a199c18b13d1 0x177234ec2a90bea 0x277236ec5e307fe 0x1bee19d80e31326)) (q (w 0x12b23a6c4630215 0x13fc24548f98776 0x17cc2ac49e9875e 0x138448e4a038912) (w 0x282e270846c940b 0x284e08881130d79 0x18942c3853b0ad5 0x5ec4f8846e942b))) (q (q (w 0x285e283849893e3 0x286622f85030931 0x187c1c7893508dd 0x286e07b88a4926b) (w 0x24ae479892b08d9 0x1dda502c61b1409 0xc7410e4a1d8ebe 0x187c2374a1f861a)) (q (w 0x288e43f89911443 0x1dca393ca1d0e4d 0x27141e74a1d8f56 0x16fc2e086bc944b) (w 0x28a629d8566944f 0xf1e1c184a9078d 0x11c43a2c7450c9d 0x28b63af876c9457))))) (q (q (q (q (w 0x1d0a3bac78b0ee9 0x26e42374743943a 0x14242984a1d889e 0x10f42838530945f) (w 0x28ce281852c9463 0x1c0a1e1c3c30ee1 0x44408780810106 0x43e0be815b02ba)) (q (w 0x11c251ac42d0a65 0x1e2c3b5447192a2 0x28de04882648ed7 0x28e60ed83a90ad5) (w 0x157251dc8fd0f31 0x4641774a3d8752 0x128625284a0947f 0x22e2520c3890a89))) (q (q (w 0x1952521c6110c2a 0x199c4634a458b52 0x292633388b8948f 0x15aa525c66710e5) (w 0x2540ba4a4d808a 0x29461ff8532949f 0x284a1acc3590001 0x5f409b813900be)) (q (w 0x20c509830914a7 0x1b0c0ae815b010a 0x15aa35dc17d0d76 0x1b0e29d85850c56) (w 0x5d2509c66711d9 0xb841ad4a558122 0xd6e335888685c3 0x156a52bc6671111)))) (q (q (q (w 0x27541e74a598a6e 0x2976172860e94b7 0x54a38bc7190e2d 0x14dc2ae4a5f804e) (w 0x28b43594a61875e 0x1dc412c83ce945b 0x1dc6333885a84b3 0x298e18f830f0439)) (q (w 0xcc2532c6231415 0x1592198c20f042e 0x113c4954a678a76 0x1b1e38c86c69257) (w 0x154a534c5490ca5 0x29b63298a6b8c06 0x29be40380ef10d5 0x762538c38f11b9))) (q (q (w 0x2422539c027046e 0x1242af49098852 0x29ce0dc8a728abf 0x1732323c59d0c8d) (w 0xe0c1e245cd8b32 0x14f61c3853c878b 0xe8a232c38508c9 0xe041d243a38702)) (q (w 0xe9e1c083a6874b 0x7da0fac1bb03e9 0x165c2dd41f78376 0x7660dc81d88b77) (w 0x265a0ebc1b903ad 0xbac14f49978c4e 0xbae2c785a6853f 0x7aa2d2c58f0b49)))))) (q (q (q (q (q (w 0x6d414941eb8366 0xe661bc83988527 0x170a1dcc37b0771 0x164c29c45a78b22) (w 0x7460d881d08a73 0x24f22e1c6171279 0x20644de493d8c46 0x29862b98a60937b)) (q (w 0x27a24c7c621131d 0x186c50549e981ca 0x29d60c186fa9417 0x289a487c3e9121d) (w 0x6c44834a278b22 0x1a263448000920f 0x2340c6810001 0x1a4400d40018d0e))) (q (q (w 0x6e34b801a8d0f 0x2d201ec69b0079 0x1b8c10640b58d52 0x836372820c8d23) (w 0x942116c6ed0459 0x1bd414942518dde 0xa4e37b82928d2f 0xf7234dc72b07b9)) (q (w 0x1cc41ee46a98e5a 0x1b9639983dc8dc7 0xfea1eec73507b9 0x1d9429c43fb8e6e) (w 0x14e63b185388ddb 0x17e2377c78f0bf1 0x1e4c2fc46f58f2a 0x17e63c885f88def)))) (q (q (q (w 0xf2360c7b10d81 0x1ec405a403d8f62 0x8b63d5822c816b 0x1bba1fdc7ab07f5) (w 0x1e2c35246ef8f56 0x1a1e3c586868d4b 0x1b12359c75f0d65 0x1c6435f46c58ebe)) (q (w 0x1a9e38c86a68d7f 0x1a4200dc7190035 0x1e9434d46918f4a 0x1a863d386a08d37) (w 0x1a0238cc7a70ef9 0x1e9c10646818f4e 0x1aa63d386a8841b 0x1c6a369c7970da5))) (q (q (w 0x1e1c000471b8f2e 0x1b8e3c386e28003 0x1ada351c75d0d45 0x1d7439e46b78eba) (w 0x1cb63ae87588e57 0x1b92344c75d0d11 0xf9400a46e58eba 0xe161c2801487cb)) (q (w 0x521c0c3810029 0x228400a47319036 0xdde1bb80148e67 0x521c1c3830029) (w 0xf8400a4387870e 0xfa61f4801487c3 0x5239ac8990029 0x21dc00a4737911a))))) (q (q (q (q (w 0x1d6645480148e7b 0x523aec8910029 0x227400a475f90c2 0x1d9644a80148ec7) (w 0x523bec8490029 0x1f8c00a47878f86 0x4e00983ea802b 0xfaa3c5c81f07d5)) (q (w 0x3c1f540098012 0xfae41c878a801f 0xa7a29ec1bf0a79 0x6bc398429f837a) (w 0x1cce41b87328e63 0xe1a1bbc81d06ed 0x6dc3764387837e 0x14e60db85388ddb))) (q (q (w 0x1cda39ac82f0e69 0x206439e47379046 0x1d6642087588e7b 0x1d7a3aec8270eb9) (w 0x20cc3b1475f902a 0x1d9641587648ec7 0x1e1a3bec8110ef9 0x1f6400a47878f76)) (q (w 0x1e2e1f1890e802b 0xa9234ec1c90d39 0x1c0a3c7c1c9128e 0xa9c0e3828b0512) (w 0x23d43c747918546 0x22923c7c621129a 0x23a4004800f0026 0x1e56316856a8f27)))) (q (q (q (w 0xa9a3cbc70d057d 0x184c45747a59286 0xfdc35e47a78c2a 0x150c2a2858f044a) (w 0x1eae1d7885287ef 0x122c22b83b10d05 0x10d41fd47b1890e 0x1684271838d00c2)) (q (w 0x1eee2be886887f7 0x23723e1c57d115d 0x14a23f1c6110c26 0x185c428481b887a) (w 0x15f4428481f8c26 0x1bfc3b585429073 0x114c22889769093 0x21de4e983d290c3))) (q (q (w 0x223608589e108d5 0x2594153489189ae 0x252a44ac94d126e 0x8ce32d86570466) (w 0x1c0e0ef81e50e05 0x9ee13d82750439 0xfda44cc0dd0d05 0x127a1fbc5f5051a)) (q (w 0x78c52c489d8c0a 0x143422f897c9143 0x3d406048a98c82 0x30c08b829908c2) (w 0xa3406e82be8183 0x7840ee86eb06b2 0x81410181cb038a 0x250e14782be921f)))))))) (q (q (q (q (q (q (q (w 0xb3c438494b81ba 0x1e7e156879e92cb 0xafa52cc4c908d1 0x24042368a778bee) (w 0x41435686ab126e 0x190c32b4a7981c6 0x29f6202807e94f7 0x14dc53fc1e30ab9)) (q (w 0x31c06783769503 0x2a1619d88749507 0x11e2543c0cd08f1 0x14343c94a89819e) (w 0x4c39e4a8b8a1e 0xf4a546c009001e 0x7841604a8f871e 0x226607388989523))) (q (q (w 0x56a549c0e3057d 0xa41d246c78d8e 0x3340a9847d080a 0x3d407d88a4952b) (w 0x286e07f8a1a81eb 0x2a5e1be837908d1 0x2a6615b829505b5 0x2a6e34d877b05d5)) (q (w 0x2a762c7822507e6 0xdd254dc58f1535 0x3a54fc5b1069a 0x1a443784aa1877a) (w 0x1a6c39c46f184e6 0x1ce611282ea8d37 0x26c251bc357146d 0x150a551c37b06f2)))) (q (q (q (w 0x9741894aa58b26 0xb0a553c1bb0b32 0x1572554c247048a 0xc643f94aab8072) (w 0xdc5554aad8636 0x2abe35a87a29557 0x1ce2558c6330212 0x14dc2a04ab387e6)) (q (w 0xfe61fc8a9a956b 0x2ade07380dd0d01 0x196a55cc3b907a1 0x181c32b4a9f953e) (w 0x1e0a55ec2b71577 0x1ce62c787390dd6 0xa343798ab70581 0x2ae2139c6f104e6))) (q (q (w 0x150a379c3590e3e 0x167c3294ab78a6a 0x2a962c78aa49573 0xb3255fc02f0701) (w 0x3c39a4ac183de 0x80a561c0090026 0x2b1e3588ac5855a 0x2b2608584630409)) (q (w 0x2afa565c99d0f41 0x3f41664abf8372 0x2a364428a8c959b 0x2b3e1f783f30ed1) (w 0x2b462c785930a81 0x11042e283bb0855 0x1692569c50f0126 0x90256ac6e50f02))))) (q (q (q (q (w 0x179256bc06d0b62 0x7bc2b34ad98b3e 0x3c3ae4adb8b8e 0x230e46180130012) (w 0x2b7625186090ac9 0x127256fc0c90291 0x1572570c62f1436 0x26b42344ae383ca)) (q (w 0x127424d844d0752 0x22dc259861f071e 0x2b962288468935b 0x2b9e3368671110d) (w 0xf4a574c3c30405 0x15ba575c6b10e4a 0x66c54a4aed8776 0x22dc3f884590632))) (q (q (w 0xf3a577c4d509b6 0x1a0c1d48af18726 0x36406e80e70946 0x15144e4820095e7) (w 0x1af24e4c53703c6 0x2bcc13782c1051a 0x240415687250406 0x1cbc08586ab0d62)) (q (w 0x76c3f887d109b2 0xdd4132819b033e 0x90c13b80970b92 0x19041a6821d0f26) (w 0x16c42fd86050c86 0x20f432d86570b5e 0x228c47488e71076 0xe344bb44d98b02)))) (q (q (q (w 0x1ac439283d30726 0x20ec06e80e70216 0x236c2c088a311ce 0x7e42f583f692ef) (w 0x240416182bf1552 0x42435686ab11ea 0x228c41d866112ee 0x13cc27689650b02)) (q (w 0xfde33688db15ce 0x1f4454fc19f153d 0x20f413383f70872 0x19a4477831b11d2) (w 0x19b427a880b15ce 0xf4c1c683dc87ef 0x24041568725121e 0x25dc08486ab0d62))) (q (q (w 0x228c473883b0cc2 0x13b427988db0b02 0x2b9c4b283f70a2e 0xe4c37943f78cda) (w 0xf4c1e8803503c6 0x1c940ae844b1296 0x1aac35886c11202 0x16041a280e30212)) (q (w 0x132c0cd87f0806b 0x2a2c1a684d906ea 0x19042d787930816 0x196c2d8821d04ee) (w 0x20f447486570c86 0x202c28c803489b3 0x19043c9840b09b2 0x20ec32d86570b5e)))))) (q (q (q (q (q (w 0x80201ac8c51146 0x26843b044d983c6 0x1e242d345178a42 0x17c404486650d46) (w 0xafc01981e303ba 0x24043d7815d0896 0x38c08486ab0d82 0x2a7c4054033868a)) (q (w 0x10bc3e882810066 0x21c401a85170872 0x23bc18d83f7059e 0x236c474883d0cd2) (w 0x11a2019cae70cda 0x24dc480803594ee 0x22608486ad0d56 0xfde140819f06e9))) (q (q (w 0x15d445084130ab9 0x126a209c1e30a6e 0x240c22545178752 0x97410e45198212) (w 0x180c321856b0aca 0x1bce32d86570b62 0x14623c4c5c50f25 0x116454a451981c6)) (q (w 0x3244ec490f8632 0x145457789ad01ea 0x1e4a4bbc31911b6 0x23bc45489ad929e) (w 0xc643158ad312ee 0x257c51e49d9921e 0x11ac07a87410936 0x25dc30082b70192)))) (q (q (q (w 0x1454259831915de 0x236c29b88b7071e 0xdd456b834c92ef 0x27240e0897711de) (w 0x20f44ec88e303c6 0x1604140831911d2 0x243c45b838f0c3e 0x2b7c02a490f91b6)) (q (w 0x2b4058808d02d6 0x243c545806f088e 0x25943e882810632 0x64c3f888871016) (w 0x5e40c68195030a 0xce33688c50066 0x1952487c0c708f1 0x240c4a549778c86))) (q (q (w 0x28f6516810a93b3 0x1ac415683610405 0xc4c2d886549517 0x13c0804a9f843a) (w 0x129c487849d0932 0xf3a554c62708b2 0x33c392847b0712 0xea408483830d62)) (q (w 0x127424c80d901f6 0x189c22c84a7121e 0x2b7e168885c95af 0xe92577c0330ce2) (w 0x19c442e4af38012 0x2bde386877895eb 0x240e08489030585 0x13b627984ed0e5d))))) (q (q (q (q (w 0x226434189d90211 0x160456b8aa889e7 0x19c443f881910f2 0x276657782b90066) (w 0x1b9c35a88990211 0x2aa60e581c50ef2 0x2a3a52cc45114b1 0x23d439285411566)) (q (w 0xa3415e87070e12 0x72c279877f0dce 0x160430f85371392 0x1dfe48180e7071e) (w 0x80c14686850dad 0x13cc0e2877f0dce 0xe3c2c089c90396 0x13ce48180e70c3e))) (q (q (w 0x2b72342c6db06cd 0x1bca36dc5c50776 0x206431385890776 0x2aa4450477f910a) (w 0x197c3bf88811392 0x21d440b83410686 0x2a342c0861f1106 0x19a444488a9129e)) (q (w 0x1b6a32fc8910fbe 0x1de236dc6270b12 0x13cc2e088a11342 0x240c06c86db1102) (w 0x22a44a78a8d0cbe 0x19a43fd8889064e 0x220c43a88170a32 0x22443ef887f0b02)))) (q (q (q (w 0x8340e2854489e7 0xee42b5871d0a6a 0x2a3c1e7842f0752 0x1ab435888f50e4a) (w 0x187c1a082bb0212 0x7740f181db0b02 0xeec54642bb83c2 0x25244a786f30c82)) (q (w 0x189c26a8889064e 0x197e2c488851032 0x1b6c3fd88a91519 0x253c04480d901c6) (w 0x197c3348889064e 0x78c44085890576 0x187c44887df09e6 0x21fc40b88831322))) (q (q (w 0xcc31389d90ce2 0x129c23c408995de 0xac432d42bb88b2 0x143c54684790b5e) (w 0x78c28c87fb0a1a 0x265c44485891102 0x21e422c84a70cd2 0x22457780330ce2)) (q (w 0x1b6e193894e89e7 0x1dfe286850f1519 0x24dc480865f0069 0x78c35686ab1102) (w 0x38c28c83450212 0x222436d877f0ff6 0x187c44887df0cd2 0x13cc338887f1322))))))) (q (q (q (q (q (q (w 0xd60198aef0112 0x14dc0f18ae90ab9 0x118c08440898aea 0xac432b44638406) (w 0x9f413b821c89e7 0x276626a88728cbf 0xd601982d50069 0xb544f280cd0575)) (q (w 0x228412482729553 0x1c34370895f0406 0x1502139c7290e42 0x2a3c54d872311ea) (w 0x160428d84c909a6 0x9ca28dc61f071e 0x1d0c450427383c6 0x10ac43085bd08d2))) (q (q (w 0x26c421983a90766 0x71428d8273151e 0x220429b89c90396 0x102c049844115a6) (w 0x22a436d877f151a 0x205c4f286691112 0x6143fd888310ea 0x16040c981950f82)) (q (w 0xb4442e861f071e 0x2aa40ca887f10f2 0xd6019803505aa 0xe0a139c2790159) (w 0x46c0a44469818e 0x159412e81f48293 0x166c29e451b8ad6 0x1dfe33488888e87)))) (q (q (q (w 0xe12554c0d90585 0x1ad43bc4ad788c2 0x1afe35f813695bb 0x2ba613c80910159) (w 0x21ea577c6b51349 0x2bee01a8af98ce2 0x17fc32b82b108f1 0x200257ec6390bf6)) (q (w 0xb5457d4aff81c6 0x16842a040338066 0xafa2d0c619071a 0xe9257dc0e30672) (w 0x7a41604b018806 0x1ba437386891132 0x104420685589607 0x2bc00e80ac8823))) (q (q (w 0x2c1e05d812e960b 0x1fa584c2e90c8d 0x7605680af003a 0x5c40b7825f0131) (w 0x2c362d486529617 0x17b62f685f31455 0x2932515c38f079d 0x167c2a04a4d8086)) (q (w 0x1a340314b0f8a6e 0x127420f83c480c7 0x189c230849f0d1b 0x16b40e9854e9623) (w 0x159410c85669627 0x269e30f89a6962b 0x153258bc53b0a9d 0x127a58cc5870a76))))) (q (q (q (q (w 0x10b42f04b1b88b2 0x2c7e1c7846a963b 0x18942c3853b1629 0x2c8e1148a9a9643) (w 0x1ec406f80e906b1 0x1562592c72f07ba 0x194a593c48b1262 0x24c42ae4b298c0e)) (q (w 0x2cae2de8b1c9263 0x2512596c38908ed 0x257c5014b2f894a 0x26142374a0391fa) (w 0x5940b3814a9663 0x12dc25d846c82cb 0x6cc0da82bc82cf 0x2cce07584888977))) (q (q (w 0xdec59ac42d0799 0x5e40844b3786f2 0x2cee48087989673 0x41259ec53b0c1d) (w 0x224a59fc7010d66 0x22444454b418a5a 0x5ec25484a71126 0x2ec3f087fd093a)) (q (w 0x13141bc811d0242 0x47631384c10986 0x15ec44b853b1135 0x1d1c39283cf1546) (w 0x222c307862308de 0xde41be837b094e 0x6345a04b438c4e 0x11bc3a586b5020a)))) (q (q (q (w 0x2d16311837906fa 0x2d1e23b802d08f1 0x46c3f08b451116 0x127406c810102be) (w 0xa7c08e83771686 0x130426184c50542 0x22445a04b438c4e 0x62c544888b06f2)) (q (w 0x4040af811b0fc2 0x189c26084c3093a 0x4741bb82d510ea 0x2a5a08ecb43108e) (w 0x186c26a810913c2 0x25243fe88a701c6 0x65444887e10236 0x12a425388931116))) (q (q (w 0x211c16a8875023a 0x131442f83791686 0x22460c68890823b 0x224a544c66b10e9) (w 0x19c443a4b418cd2 0x135430d8a969687 0xbc447d8846968b 0x1ff25a4c65705aa)) (q (w 0x6140c687e10236 0x1d5435a80eb0212 0x223c1bd837d1666 0x12ac54184789697) (w 0x5e459a852e969b 0x2cd61bc837b0212 0x229a5a7c42d0a5d 0x130459a4b519282)))))) (q (q (q (q (q (w 0x1c943aa86b501d6 0xdec1be8b330ea2 0x12ac23c4b359126 0x2d56311846e96a7) (w 0x2cd64478b4b1669 0x226a5a5c4d708d5 0xdec2b8858914fe 0x2d663ba8b5786fe)) (q (w 0x47642f811d1669 0x2cd61be837b1665 0x1d5435a818b1219 0x138454b4b5b966a) (w 0x25441534a978c36 0x2d7e33388a696bb 0x2d4253cc17b14f1 0x228a5a8c4c50cce))) (q (q (w 0x23ea5b0c11d0cce 0x11bc3a5869908e6 0x2d8e30b837906fa 0x11dc05c802d01a1) (w 0x223a5b2c4c308f2 0x2d942528b679666 0xc8415386f911fa 0x2d8c445865705e2)) (q (w 0xdf41bd8b61114e 0x211c30b8287098a 0x474451885f16a2 0x2d8617882a696a3) (w 0x224a5b1c0e30ff9 0x228c5a88b658cda 0x15f42a04b51823a 0x14ba5b4c8970c26)))) (q (q (q (w 0x19bc43a4b6b8892 0x2dbe33788a296db 0x4765a88875023a 0x2bca363c6c70ea9) (w 0x14242964b518742 0xdec363848c96e3 0x241bb46c786fa 0x2dd621e8b738026)) (q (w 0x2dde298841d02e9 0x127a5bcc63d0f19 0x8e40eb4b7b8c56 0x2dfe190865a96fb) (w 0x29fa5c0c1170fc1 0x195a5c1c37f06f6 0x110c5ba4b858642 0x152e2a5847c96eb))) (q (q (w 0x7541bb80bf0cb6 0xc6c30a888b1506 0x184c44b8611114e 0xddc1d0847c970f) (w 0x2e1c15b860d0532 0x225c445831b1506 0x18443098615114e 0xa644a4812c970f)) (q (w 0x47415b8607052e 0x1e6c31942998636 0x15fc2a288f51713 0x225c0e0837f06f2) (w 0x2e1c18d82990556 0x160c319429996be 0x24dc5c6c79b1717 0x2a0c445846f171f))))) (q (q (q (q (w 0xde41be8b870532 0x2a0e2be86328533 0xa6614c863105b1 0x2e1e05c80cb06ed) (w 0x2db23cbc7970ea9 0x2e043fe42998532 0x2e4634c82a69703 0x11fc28583ff16a1)) (q (w 0x6745c3852d0a66 0x194c171812f025a 0x12ac5a386050cae 0x1b1a5a8c377113e) (w 0x224a5c9c0ef09e2 0x2d465a88b958ce2 0x260e1bf83791305 0xdfc1be863b0f19))) (q (q (w 0x23ec1788657172f 0x11bc3a587410d32 0x188c143837906fa 0x142c1ff80089733) (w 0x1d242374b9b8a66 0xde41be88fb0e02 0x4b419388470c46 0x14b25cec2f105c6)) (q (w 0x17ac2374b9b9736 0x1d3c3868937057e 0x223c0758b350eaa 0x4bc0ce8b9b0952) (w 0x196c32b86430676 0x2e741bc837d113e 0xbb617686569737 0x224c5ce8b9b025a)))) (q (q (q (w 0x217c5a8888b1686 0xddc14c88a3023a 0x1d042374b5190ea 0xde41be8623172e) (w 0xa423e4b97850e 0x222a5c3cb8702a6 0x66c5c38b9b972e 0x195c3028643025e)) (q (w 0xb54423832106ee 0x228c5a8811d10be 0x1a643b74b518532 0x4125cec2a9170f) (w 0xb8c1764b9f9226 0x4745a882ed825a 0x127420f849e96a3 0xdf41bd84889743))) (q (q (w 0x189c253849c9747 0x61c0c78b80974b 0x12ac199888a830f 0x1be4153418f86f6) (w 0x60c3634b818f1a 0x45c3fe80ef09fe 0xcec0868b5b0fc2 0x141c4a780128d8f)) (q (w 0x1b1c44784a9093a 0x2e5405d80bf113e 0x6345cf848c8d8f 0x2d6e1be837b01d6) (w 0x12ac5cd4b9f89de 0x2e9c23c8b9a974f 0xb544238b9f1126 0x24e625489389737))))))))) (q (q (q (q (q (q (q (q (w 0x2e5c5d3c2bb1115 0x2fc3f08b9b111e 0x1b1c43a82d5108e 0x2a4a5cdc0b90bf6) (w 0x188c5d34ba9850e 0xdf45d487070dde 0x246a5d5c28706fe 0x13fc24687550e1a)) (q (w 0xd145d5888f01de 0x211c5cd81170ffa 0x18ec363887505aa 0xdf41bd86570bf6) (w 0x11c415346c78172 0x11c61bc837d0c46 0x189c09589391729 0x56c36287009737))) (q (q (w 0xce4071818311f6 0x45c19387fd108e 0x13ac15d888b1736 0x2fc05c810d093a) (w 0x189c17182f10176 0xc9c5cc88469737 0x135c35f874a9733 0x61c5cc87e11696)) (q (w 0x12a425388931116 0xbc408683791736 0xc9c19987e0830f 0x1d5434c88fb108e) (w 0xcce178837b166a 0x1f845ca818f08f1 0x224a0c7c3331116 0xce40c184ab1726)))) (q (q (q (w 0x63c08b87fd08f2 0x61c44783331116 0x43605f80b9021a 0x2cd431188950e9d) (w 0x2e7c4498b531116 0x135c238418786f2 0x189c49c8893174e 0x211c1438187111e)) (q (w 0xc8418d87e10256 0xbc4171810d10ea 0x2e405f80bb0d8e 0x228c08e885f16a2) (w 0x2d04453410d8532 0x61e5ac85f88257 0x2e0a095c10d0255 0x65443a418f8af6))) (q (q (w 0xce644f8b748667 0x1bba238c725079d 0xb5442382870c3a 0xdf43b9866b10ea) (w 0x17e65c1863d06fe 0x189435fc5890c71 0x2a2616a8a888d8f 0x161c4b44b51908e)) (q (w 0x2dd6075848c92d3 0xdf41bd84a916cd 0xdf41bd8b7496cf 0x2e4e1a28ba896eb) (w 0x2dd444785090ffa 0x1bdc37a84970e1a 0xdfc1be82870c3a 0x2e565a884eb0c7a))))) (q (q (q (q (w 0x1bda5ccc1a90a5d 0xdfc1be82870c3a 0x125c5a88b9b8c7a 0x2d9c19c852896a3) (w 0x47442f8b9516a2 0x43445382991146 0x7245ce410d8256 0x13c24e411d9306)) (q (w 0x15c42fc412b8932 0x162444d4299914e 0xa6642f82990bf3 0x1884307863b030d) (w 0x2a1c423829f050e 0x225c29e8511025a 0x2c42f837f06fa 0x1164313812b0982))) (q (q (w 0x162c44f810d094e 0xd444941878b12 0x47201ac4810952 0x187c01a8847050e) (w 0xb8c32a4035912e 0x4b41938658823b 0x167c302845f023a 0x260c2a0812b108e)) (q (w 0xde444b80350c3e 0x15c4313800b06fe 0x112c3fe411d8b16 0x211a29ec1e30a12) (w 0x21d45a482d5172e 0x47429e88930ce2 0x1dcc386869911ea 0x226c2b88b830ef2)))) (q (q (q (w 0xa640c3888b0b12 0x11ba08ec10d10be 0x4aa0c3c37906fa 0xa663138459094e) (w 0x211a29ec259031d 0x189c31c49839736 0x2d46362870a9693 0xde41bd857b0a79)) (q (w 0x253c1d1453d90be 0x1f840f8854d062a 0x2244361853b0b52 0x227c40e8581112e) (w 0x222c1e0800306f2 0x18e42548893132e 0x12a45a04b678c4e 0x2d9c45386270c72))) (q (q (w 0x2d9e07d84a29683 0x2e5631384a90c71 0x222a5cbc937030d 0x14ec5a484a7006a) (w 0x2e7e2d4854e973b 0x8045a281c1114e 0x1ca439186e1126e 0x129c4458035079e)) (q (w 0x76c1bc837b1692 0x154201ac6270ad6 0xd44494b458746 0xf045a08b9d172a) (w 0x217c08e853d1136 0x13424f4035821a 0x14f60ce852c823b 0x2d0659a8b970e9d)))))) (q (q (q (q (q (w 0x211c16a8a85057d 0x1c345a085eb0c46 0x222c0758b350eaa 0xb541994a85911e) (w 0xaac44b43338212 0x2d6c3f0898f0642 0xafc453833b10ea 0xccc42382871736)) (q (w 0x125c38686b511ea 0x25c407587550e9e 0x2a14255889309de 0xdfc1bc837d06f6) (w 0xdf45aa4333911e 0xb545a1498f86f2 0xccc3634a85908e 0x63a5a1c85f006a))) (q (q (w 0x2d5659a87510eea 0xe925adc2af0a9d 0x226a5cbc5a90b5e 0xd45a1888f16aa) (w 0x293c10e403590be 0x293e44f881d069a 0x4b21dec3bd0945 0x195a5a1c643098a)) (q (w 0x19b44514b558c0a 0xd45b74b9d806a 0x2e8c5c8875496df 0x13040d1817501b2) (w 0x4b40938353012a 0xb8c53182870c2e 0x250432b884705e2 0x227c40e8b6f10ea)))) (q (q (q (w 0x224c01a88a310be 0x4340058b43173a 0xde41558b6896df 0xc8432d859f06fe) (w 0x1d3c47a866f10ea 0xdf41bd8b6f1666 0x2da642f80351146 0x14bc25183ff1541)) (q (w 0x1314097850901f6 0x2c2fd86050c86 0x6a4190865b0cae 0x14240944aa1913e) (w 0xb8c32b41298982 0x2e4618f865696df 0x3ec0d18123149e 0x2dbe5b78126949f))) (q (q (w 0x4a45a182ed149e 0x223c5b68aa10016 0x43401a88a316d2 0x4aa086cb9d1126) (w 0xafa094c5fb0c0a 0x196a176c15b16a2 0xa1c1534a4f94a2 0x228c0868b5e94a3)) (q (w 0xc640a64035806a 0x2d8c59c410d8352 0x61c4454aa1833a 0x23f43cc8b8a830f) (w 0x61c252888f1666 0x217c1be837b171e 0x2d0e18d82aa830f 0x185c4538897108e))))) (q (q (q (q (w 0x21d40c386110c26 0x95c2ed41878cde 0x160c4e983ce96a3 0x274e0bc837906f6) (w 0x190419cc00f0671 0x199c45385a90ca6 0x227c2998443087a 0x112a0c3c18713a6)) (q (w 0x117423c49d38e1a 0x1e844ce83ce96bf 0x225c309857d0c66 0x61e1bc837b030e) (w 0x25da5b1c00f16e5 0x227c19c4b698b52 0x227c5b14339887a 0x2db630a863296c7))) (q (q (w 0x225a4b1c50312c5 0x2d742374b73948a 0x2d8a5c7c37906fa 0xe0a5cec5030a0e) (w 0x18143294ba38256 0xff41ff8ba788ee 0xa841af82d69753 0x68c4e687fc9757)) (q (w 0x14cc0bc8bab10ea 0x2e0c2fc4bad90be 0x1ad459c85328bf3 0x2ce65ba80eb0eaa) (w 0x17e62b8895f0bf1 0x17e45bac6ab0211 0x18e43fe80e30306 0x2ce444786270a12)))) (q (q (q (w 0x14a427582d510ea 0x228c42f8bad108e 0x2a8429645f9830e 0x1ad442f8a970fc2) (w 0xf3439189370e52 0xdec1bc85f9085a 0x116c5a689828fc3 0xf344ce87e11116)) (q (w 0x228c42f837906f6 0x1f862fc842d030e 0xf324c1c45f0255 0x260c4478b3311fe) (w 0xde41be837b0fc2 0xce42fc842d10be 0x17fc26343cd8bf2 0xce41e680350bf6))) (q (q (w 0x175432943cd8bf2 0x17e431c83390c82 0x61c45183cd114e 0xd42638338879b) (w 0x17e41e685fb0bfe 0x18945ab8638806b 0x1dd416181e31136 0x12343aa87510e1a)) (q (w 0x14143fe80ef068a 0x2e7420c888f16c6 0xdf41bd803509d6 0x17e40c388a310be) (w 0x229a01ac5f90886 0x24dc4c788471512 0xdec1be8b330e9e 0x222c42f84a9111e))))))) (q (q (q (q (q (q (w 0x61c45180350956 0x180c11789da8673 0xc4c5b48655043a 0x162c2ed85e504ae) (w 0x227c40e8b370b52 0xce45a0861f112e 0x24dc392898f108e 0x222c599874f0ea2)) (q (w 0xd425484ab111e 0xdf41bd81871146 0xccc31c403590be 0x2d640c7889b0c4a) (w 0x120459a87510eea 0x2784083418790be 0x2a8c5b988a6831f 0x1e343928b9b0c76))) (q (q (w 0x1d043a3874905e2 0xa1c311898f171e 0x222c542837f06fa 0x217c0c3888f132e) (w 0x2d5a0c3c0351126 0xdec0c3857104b2 0x2d920c3c85f06f2 0xd60c388a3006a)) (q (w 0x12620c3c1c10aa9 0x117c24e4259878a 0x15445be854c8667 0xf362758b4e8673) (w 0x1502246c62f0599 0xf8c28945f99572 0x1b4e36981ea8fc3 0xb023fec23703ad)))) (q (q (q (w 0x4c39b481d922e 0x217e45a800f0012 0x126c24e83c115ad 0xed44f5489b8c56) (w 0x22d63168988913f 0x23fe1a083430d79 0x261a4c1c4ab0c71 0x97432982ab0c86)) (q (w 0x28542d485650a9e 0x261e2c486250a76 0x8d44c4c02f03ad 0x180c2a789eb8a9a) (w 0x2a162d482ab0ca6 0xafa544c3270fbd 0x117c4b14a978bd6 0x2a8630b863292c7))) (q (q (w 0x3ac551c917057d 0x41256bc8fd1202 0x3c45484b3582f6 0x20a2078c6e90d12) (w 0xebc4fc4a918ce2 0x6cc1d7855c93f3 0x6cc1004b37836e 0x199c41d4b398362)) (q (w 0x6c41c785449683 0x19b441d4b4d836e 0xb44337883a96af 0x2d8e333883e96b3) (w 0x28a2557caaf0215 0xb3c40b4a2983de 0x16a458b4b5996b2 0x3c009873096cb))))) (q (q (q (q (w 0x112429947318012 0x1e8c3708b3896e7 0xaac4164b7d8c66 0xc6c5be86131707) (w 0x2e3e2c1866f102e 0x20b25c1c5811705 0x15ec2c0883116ca 0x2d962b88b83055e)) (q (w 0x1b5c48081b512d5 0x6cc5b28b838402 0x2d965ac88130362 0x205a5cdc0eb0581) (w 0x2e3c41d8b6505aa 0x2e3e0e989da96cb 0x2e0a5cec5e9090d 0x6cc25486390ae2))) (q (q (w 0x189c5ac88130362 0x20a25c1c2d5102e 0xb5440b8b830cee 0xe8a5c1cb65107e) (w 0x113c3774bad8806 0x1bbe0db81b50c36 0x1894418857b166d 0x18f437788211306)) (q (w 0x1dd43838b65107e 0x209407582c10e12 0x6cc5ac88131706 0x15c459c46ef836a) (w 0x1c2415686ef166f 0x6d40d980eb0582 0x2e0c4128b591026 0xb5433888168ddf)))) (q (q (q (w 0x2d8a377c6ef1052 0x1bbe377883b16ca 0x42a5acc0d90945 0x10845034b638312) (w 0x2df25c1c56716cb 0x1874169883b0b06 0xaa25d7c6ef101e 0x203c30e81b1036a)) (q (w 0x260a5d8c94d0dde 0x18a433b8829166e 0x2ebc40b86751076 0x2ebe5d886d91042) (w 0x6cc5d78b9b1025 0x2ebe5d88707036a 0x2e6e0da81b31735 0x6c449e89339266))) (q (q (w 0x27d25d8c6ef101e 0x1bbc4078bb38df2 0x18740db81b516f2 0x2ebc377880f089e) (w 0x20fc586882c96f3 0x1e6c319857f0c76 0x1e345bc89f5129a 0x203c31181b7036a)) (q (w 0x12ea0dbc44f0dde 0xbc44ad44bb866a 0x2ecc0db883a975f 0x20b20dbc6ef101e) (w 0xd940fe4bb3969a 0x1acc16988170216 0x27d437f8701055a 0x6cc0db8bb11026)))))) (q (q (q (q (q (w 0x6de377880f0362 0x204c17889330545 0x260c2fd86290cae 0x2084377880f0362) (w 0x6de5bc883f036e 0x2ce42c08a851059 0x204c5cd8709055a 0x2de441f86ef05a6)) (q (w 0x205c0db8a909267 0x181423e41b79266 0x2a462c581b69267 0x20c459c83c314c1) (w 0x6cc548882d0b12 0x196a0dbc1b70ae2 0x10642994a9185e2 0x2e364a68b8c96f3))) (q (q (w 0x20ec377880f0c2e 0x6c40da82a9036e 0x203c0db883b0c2e 0x18b451441b78dde) (w 0x2d362c08b4c9453 0x12a441481950215 0x2eca5cdc1b7104a 0x2e6c31c85710b16)) (q (w 0x1bfc380876b0d66 0x188c0db88250c4e 0x203c4fa86ef101e 0xab459c49f58dde) (w 0x20b431082a90dfe 0x2e6e4cb85710b16 0x1bbc40781b1036a 0x6dc41289f51042)))) (q (q (q (w 0x287c25d837493eb 0x20c43eb8b210b8e 0x15ec0bc818d04ce 0x2ce4416810b03fa) (w 0x6cc2548829169a 0x6dc4128835035e 0xab437c89010c46 0x1c0435986ff0ed6)) (q (w 0x6c41698813127a 0x1bbc40789f5102e 0x6dc41286270c72 0x1dbc3708b368367) (w 0x6cc2c5882d169a 0x6ce377880f0c46 0x6d40d98b9b1041 0x2094377880f0362))) (q (q (w 0x20d439841b3836e 0x7f60d98b56836f 0x17742f2841b0b99 0x1cc62248a2e8977) (w 0x17923ebc02f0745 0x872409c5af0886 0x17942f185b10b92 0x197c40981b7087a)) (q (w 0x20d40d7866f102e 0x190432181b31076 0x2c342be882c835f 0x2a840fe8829035e) (w 0x6d4154894d0f36 0x1bbc40786170362 0x15720d7c1b31076 0x185c5be41b18a2e))))) (q (q (q (q (w 0x1bbc40781b31076 0x253a0d7c1af0ae2 0x6bc41f41b58642 0x6bc0d98b40835f) (w 0x46c323860e835f 0x14e20d9c511053e 0xdfc37641b786fe 0xdfe22c8ba483fb)) (q (w 0x2a0a28bc6251629 0x189c49c45398c26 0x1bbe3128b3c8ddb 0x2252407c00b1621) (w 0x160454748178c46 0x1da630f87689043 0x17b2412c61f159d 0x188434e45e78bce))) (q (q (w 0x1a762ba89c88bdb 0x15e02b800300b1 0x166069800501ad 0x34e2b485fd0ad9) (w 0x243a06bc5751141 0x12ac57e456988ba 0x20961f888248adb 0x53a414c58b1509)) (q (w 0x134c1ee482d880a 0x18842a248318992 0x152a41ac5370392 0x195c32d8abd0c0a) (w 0x2c022a5c0cd064e 0x196c302847d005e 0x3341938949157a 0x2a8440b879a9077)))) (q (q (q (w 0x185c3d28aa0907f 0x1b644a682a88f4b 0x22560e482870c42 0x7240f185750402) (w 0x78c2ba82009143 0x24e60fe878c921f 0x8024e4c1cf0551 0x67409749f583ca)) (q (w 0x7640a88153000a 0x19044a44a7394e6 0xecc1f888609507 0x15744108a2308d6) (w 0x1db44af899d0e92 0x1a742a081cb0ece 0x21d4441853703c6 0x264430f865b0b3e))) (q (q (w 0x2a160d7887f0b02 0x159c20b83bf137d 0x206454288810de6 0x1724155840b110a) (w 0x22021dfc2d110ba 0x21741df8589150a 0x21e4155840b05a2 0x190c41d85b1043a)) (q (w 0x196c2fd86030c0a 0x221440c89490556 0x1b6c5418a8d064e 0x1a4414886f6877f) (w 0x18ec189867d0486 0x2184329865b0ef6 0x72c0e2859f05d6 0x15041f9840d0766)))))))) (q (q (q (q (q (q (q (w 0x1dac41089b10a8a 0x2c7c3a387490e4a 0x21d444188851032 0x6bc30f85370c92) (w 0xeb42df85588523 0x15142a081c51536 0x192443a876b0eea 0x1bb43fd463b8a6e)) (q (w 0x41c42e80d901c6 0x1134227887b05a2 0x18ec3a386b11446 0x133c26b84df10fa) (w 0x21e44c8861f0522 0x22042b883bf0fbe 0xa462c5887f0b12 0xe9431dc4030cb5))) (q (q (w 0x2d4c23b80cf0562 0x1164253803310fa 0x10b41e846f790f6 0x13ac4ce85290eeb) (w 0x3ac53086930eee 0x12ac56f83af03c6 0x23dc0758ade937f 0x26fc43e89e509de)) (q (w 0xebc43f8571077e 0x22042c582910dee 0xc4c37942918b12 0x20740ed80d30b8e) (w 0x1aac312890111fa 0x23dc08488810752 0x279444288190d26 0x15b443e84ef077e)))) (q (q (q (w 0x21744cb887b01d6 0x20722b6c29105a2 0x26ca37bc90111fa 0x244c599481d8b7a) (w 0x26ce07583af020e 0x21e4168885d089e 0xea44c349bf8ada 0x24dc47e8a231666)) (q (w 0x220408386ad0d56 0x206422780eb137e 0x15b443c885d110a 0xabc522498785a2) (w 0xe242a685550c06 0x21f401985a91122 0x21e44c3887b172a 0xa441df87df0ada))) (q (q (w 0x115c06f84888523 0x15122b6c3af077f 0x261e31082a9170e 0x23ca4dfc4af0a59) (w 0x156a489c1051226 0x924123897992f2 0x9261d78558848f 0x3ac0834a858a6e)) (q (w 0x2b0e46c8ac2951f 0x2b3e2d883250cb5 0x11a256fc3af0911 0x8840e84469819e) (w 0x23cc51d8b6c95fb 0x2c4633488c69477 0x234a58ac66911c9 0x8a41754b378cce))))) (q (q (q (q (w 0x17cc2f485450a82 0x2ce65bc852c8453 0x11da59ec4430a5d 0x23d42f64b41894a) (w 0x1e8c3cd8699169b 0x13e42434b539542 0xa2415344f981ca 0x111421f800896af)) (q (w 0x2df6304847c96f3 0x2e6e07281830211 0x1aea087c1af021d 0x6bc52946bb835e) (w 0x289e0d78a2694a7 0x1c0a3c8c1af0f21 0x6bc33e4703835e 0x60d780008cfb))) (q (q (w 0x2182340c1af0d01 0x6bc1ac4861835e 0x1a0e0d7868286b3 0x1ba2344c1af0d11) (w 0x6bc37546e9835e 0x1b9e0d786e68dd7 0x832348c1af0d21 0x6bc3d8420d835e)) (q (w 0x1af60d786bc8f63 0x1ce2378c1af0de1 0x6bc44c4739835e 0x2c0e0d78b029133) (w 0x23fa592c1af1649 0x6bc07848ff835e 0x6be0e488bc81e3 0xac013812f02a1)))) (q (q (q (w 0x3ac489412f800a 0x240078764974b 0xf72467c8cf0026 0x6941ba4bb186b2) (w 0x18bc07b849c9767 0x16a42f24bb588c2 0x2ee60e482a8976f 0x4b2512ca250a81)) (q (w 0x126a096c0bf0986 0x244a44dc89b078a 0x2ef60c18bbb81ca 0x2efe10782170655) (w 0x2ec203ec23f00f9 0x33c23e4bc18716 0x180c30582ee9787 0xa1c07582be978b))) (q (q (w 0x13fc0728486978f 0x1a6449b89a89793 0x284a4d4c7a30f36 0x2f2e2cb859d0caa) (w 0x76c2b34bcd91d2 0x2f460e48204979f 0x2f4e2b380510ac9 0x2d9a5eac59b0b32)) (q (w 0x1e7c1014b678782 0x604085479f8c66 0x27760f189dc97af 0x15342a782d51311) (w 0x166c2cb82130b16 0x2f660c081088427 0x84c5e6c36f1799 0x2f6e35a81068427)))))) (q (q (q (q (q (w 0x189c14c845904b1 0x84e10988d897bb 0x2f2a5efc1e30405 0x22540ff4bcb86de) (w 0x21bc42b81e30392 0x15d413382d305aa 0x7fe5e588e90426 0x2662109c6b31669)) (q (w 0x1624470489585a6 0x6ac2994bcb83fe 0x159c5ea889497c3 0x18942cd85991796) (w 0x34a0ffc1ff11c2 0x3ac37b459b8752 0x2f2e0d18174912b 0xe8a0ffc1ff1799))) (q (q (w 0x16743294bcd805a 0x26242a64bd58b2e 0x3b42434be38a9e 0x2f9e02681f497cb) (w 0x2fa6027804b05cd 0x281a53bca771665 0x11645a04beb8952 0x2fb622c8b469683)) (q (w 0x150a520ca4108f9 0x5325f7c2270456 0x23b25f8c14f004a 0x7fc442866b17aa) (w 0xa24145870283ff 0x13b634184ec97e7 0x20d238fc3590e3d 0x39447b4bf5871e)))) (q (q (q (w 0x14408e4bf78306 0x2fe602883c4823b 0x165c2cc81ff0bb9 0x166647e8ade83ff) (w 0xf2a5fdc1c10545 0xa924e2c541138a 0x21ba5fec1c90c42 0xb5416988571142)) (q (w 0x21be02583c490af 0x23642c4885711c1 0x22320ffc1ff0b16 0x194c4764857871e) (w 0x16740ff88850cd6 0x1e8431941ff8b2e 0x167644c86e68b2f 0xf42442c02b03ad))) (q (q (w 0xa2415248d99596 0x23b61c7881691c3 0x2b2e28484a50a55 0xe3c572c4cd15c9) (w 0x1dee348877a97ff 0x812600c7030ab9 0x10ea601c1c504da 0x3cc347469b8d36)) (q (w 0x151214ec45d053a 0x1a0a347c1cb072e 0xaa2602c6e703c2 0x3a41ac4c07922e) (w 0xcdc3744c0981be 0x70c3c84c0b867a 0x28060658a00981b 0x7fc4748bd51425))))) (q (q (q (q (w 0x23a622485e083ff 0x1e32509c0e9020d 0x82e2ca820b0d2e 0x1a5e371875709cd) (w 0x82a1ecc3d909cd 0xe3c237420b8b26 0x113c3cd89370c2a 0xc6c54446e396da)) (q (w 0x81412281ea8eaf 0x302441841eb8402 0x122401d82009063 0xb3c439403b81d2) (w 0xe3c5684a898cce 0x744103829295a3 0x1b3c25c81eb0f1a 0x7f41d58b250da2))) (q (q (w 0x3ac60486810d12 0x12141bd80e901be 0xe440e8c3f511fa 0x1b841d78883089e) (w 0x121423682a10f46 0x113c237879911fa 0x18545b6879b126e 0xd9410242079476)) (q (w 0x742149c0190216 0x37c07580010416 0x23f4242837b01d2 0x81c1d7829303a3) (w 0xa8430a846d08de 0x24dc3d186e10d6a 0x23f422784850f36 0x1b8c51d8b6d0f32)))) (q (q (q (w 0xb3c2d48868840f 0x28ec075831b0cb6 0x12141d781d08527 0xa4c54441d191fa) (w 0x1b8c1038a3b01d6 0xf4420783dc840f 0xde460480010416 0xe4424180df01d6)) (q (w 0x1e844ce87990542 0x1ad4509820702ce 0x11b423783f50f46 0x1e6c49b844f0c2a) (w 0x1e8c35a810716da 0x6a4401400196da 0x14ac46642078336 0x80457e82028417))) (q (q (w 0x14ae09a82a28527 0xb72544c66f1089 0xbaa000c6310002 0x292175c2a30456) (w 0x1ba413582030496 0xf6c25c878d0512 0x19e2738067032e 0x8242c883490cc9)) (q (w 0x4d45928b570b2a 0x7ac0e18067099e 0xebc1e483ab036e 0x1ad437181d10216) (w 0x1e8c35386990dc2 0xd7c07280eb0f5e 0x1b24604875b0d12 0x1a7c340870f0da2))))))) (q (q (q (q (q (q (w 0x12141bd80df0cfa 0x28ec074879911fa 0x1854236846f07ea 0x2db43cd8937089e) (w 0xe4423740678cce 0x18540008067014b 0x2db43cd8937089e 0x5e410583dc8003)) (q (w 0x12bc085842d081e 0x12042418c0907a2 0x119c083837909d6 0x11b423783f502ce) (w 0x24dc3d0899d089e 0x2db43d186b50f36 0x600086310c2a 0x1e6c49b844f0149))) (q (q (w 0x19b40008b6d0c2a 0x19e2d48b7e8003 0x17ec11989ab0599 0x2960ff865706ea) (w 0x2ec209ac28d0dd1 0x1b9a0dbc3910756 0x7cc2b541d18da6 0x16542c9878c8413)) (q (w 0x92e36881ea8417 0x1b9a1a4c66f14ad 0xbec15143db84d6 0x88c15144b98386) (w 0xbc4155467d8386 0x1a9e2e3856e8d3f 0xbae0e482eb0bd9 0x241a052cabb0149)))) (q (q (q (w 0xa9a364c2870386 0x234029469f8d3e 0x1f74190885c80a7 0x1374266872e8da3) (w 0xf6e13783da8da7 0xf62371c2f711c1 0x1cac21d43d587aa 0x22e126808a87b3)) (q (w 0xbc4126cbfb14d9 0x6da387c5a90556 0x1ff20dbc38b0762 0xc0c151472b804e) (w 0x198c49c478d8386 0x198e16082bf03c6 0x15323fec6030a99 0x3b44a148e18b0a))) (q (q (w 0x238629d88e081db 0x241e42888531242 0xd3210ec1ff0439 0x7fc4d7434d83fe) (w 0xc560ff83149273 0xc2a188c1ff0621 0x7fc50f430b83fe 0x26be0ff8a629287)) (q (w 0x22189c1ff0625 0x7fc119400983fe 0x9ee0ff827a8467 0x4a007c1ff001d) (w 0x7fc379401383fe 0x287e0ff8a9e8de7 0x197a51dc1ff15e5 0x7fc5bc465f83fe))))) (q (q (q (q (w 0x295e11086f083ff 0x1d7a531c0090ef9 0x28da54fc0090026 0x2aee0f782790b8e) (w 0x1d8a579c0130eb1 0x2bf60048013001e 0x81c3f481a30fa9 0x4c0078a6296f3)) (q (w 0x2f562d6854e94c7 0x2bca5fdc5370a85 0x1ba2579c009001e 0x1512179c2f305f6) (w 0x39459a42fb8a6e 0x6740d487fa981f 0x304e0d187f89823 0x3056072817b1561))) (q (q (w 0x305e1ab83550439 0x2a7a60cc2350cb5 0xd2c10e4a9f801e 0x304e60988669837) (w 0x306a60ec33502e9 0x19b44274c1b869e 0x2f061c88bc0983f 0x3086282850b14c5)) (q (w 0x872611c43d0a5d 0x1ff2612cc17136a 0x197c1ba47fd8b52 0x13841838744984f) (w 0x3cc452474594ca 0x2e0c2b540f381f2 0x30a633588ee9707 0x11ba615c5c70acd)))) (q (q (q (w 0x11143c94c2d831e 0x27844864c2f887e 0x2cca618c44f08de 0x142c4d649319262) (w 0x142c3c949ad8c82 0x25244d689be9867 0x26b60ce88ef064e 0x14ba61ac50b1845)) (q (w 0x16bc3c94c3787fe 0x178261cc65b0c82 0x1acc0834c3b8b92 0x87261fc70b187b) (w 0x2eb42a74c418b6e 0x311633488669887 0x2eb2623cbdb0ea9 0x2eb62a8854f005a))) (q (q (w 0x2112624c3a91665 0x1e4a625c7db0642 0x34c4714c4d8236 0x2bae5758108989f) (w 0xf42628c4fd1781 0x192c2a04c538e4a 0x315e08b88a498ab 0x1c025d8c3b11761)) (q (w 0x76c1604c3d987a 0x137426686bc98b3 0x16963bd85a498b7 0x11c23bdc4430745) (w 0xd5c1664471875e 0x317e221853298bb 0x3186282850b0f26 0x26843a54c638a5a)))))) (q (q (q (q (q (w 0x319661f8bc69343 0x319e335866910f9 0x11ba634c67111a5 0x13240db40198032) (w 0x1e5e3cb88f298d7 0x31b607486ad020d 0x20c2626cc4d02e1 0x113c237846d072e)) (q (w 0x31be503856e9063 0x2ef2638c4af18c5 0x30ac10e4bbd89fe 0xb34305829b18e7) (w 0x2e1263ac62d182e 0x7044e54c778c82 0x31ee0d08b6a98f3 0x24aa0fec35903f9))) (q (q (w 0x24ae5d2851d8a3a 0x254a364c1c70d91 0x31f631181c9071e 0x25c42368c6b08dd) (w 0x1be438088fd0e92 0xd340b84971889e 0x1afe25686be98d7 0x31fe20f84170a5d)) (q (w 0xf4a640c2a11051 0x162c46a4c838872 0x162c4344c858b12 0x1dbc370890e990f) (w 0x322629b81c90a86 0x24aa645cb650a35 0x24ae31184ef01d6 0x244a646c1930211)))) (q (q (q (w 0x8ca647c0e5030a 0x23ca648c37504ea 0x32560758c93988e 0x145424084670d7d) (w 0x13bc28e89128d7f 0x23d4175451d8c46 0x1dac1754c97929a 0x20c43a587470d32)) (q (w 0x1e0c64b874f113e 0x255c1ca83971812 0x188c22785370392 0x64c08542eb8a3a) (w 0x1e0e4148868872b 0xd4150864905d6 0x20c61a6837485d7 0x1afc49582eb10d5))) (q (q (w 0x3ac34942eb85a6 0xb5442988430d27 0x1afc17582d309de 0x31f42fa895685d7) (w 0x21a44dd81c90d7f 0x188c2278c95113f 0x3192495c2a11052 0x113c63e4c6581d6)) (q (w 0x1bac3314c7d850e 0x24f408381c30d56 0x31f461f8c3d0cc7 0xa1c63283410686) (w 0x227c311844f01d6 0x24ac4148623089e 0xd0c331489f8542 0x319461f8c3d0682))))) (q (q (q (q (w 0x188c22780eb050e 0x7241c786be8cc7 0xb4c44f46bf8c46 0x198e3318c94913f) (w 0x14b2495cc4715bd 0xbc41514adf8346 0x39427f8c9298cb 0x2f061bc8bc0992f)) (q (w 0x287264cc2d5109d 0x14fc42180eb031e 0xb0a0c7c2d50c3e 0x76c0268049183a) (w 0x12241d48a150a36 0x1aac0d1890111fa 0x324c08387f709d6 0x3ac2c3853b192e))) (q (q (w 0xb54227884310a2 0x26cc421418f831e 0x63c16a8c1d90a6 0xb4c44f844f1932) (w 0xc7c4c442eb85d6 0x3266522854d0a9e 0x198a64dc8690b52 0x11cc1514c9d98fa)) (q (w 0x5ec48944738d32 0x1e5a489c0e509fe 0x30723cbc4ff068a 0x18a431282d5089e) (w 0x323a175c89f05d6 0x1e343c8489f89e2 0xb541698842983b 0x327e61f82c0991f)))) (q (q (q (w 0x328e0758ca1850e 0x21fa652c44f0d7d 0x32961758ca51902 0x2ebe1518baf0bd9) (w 0x3294653c2911089 0xb4c43642eb85d6 0x1aac0834ca581d6 0x21b4143820b1953)) (q (w 0x2154227862305a6 0x82e4418ca505aa 0x1b2415442eb85d6 0x120423389e2994b) (w 0x32ae17585710a2a 0x63e427818f10a5 0x63c2c086630f05 0xbac65582d305aa))) (q (q (w 0x24f20c7c2eb0af6 0x3ac6518c3d03f6 0x21fc148882883f7 0x63e0c782eb0b02) (w 0x153c18f831b1311 0x31f442947838a9a 0x18a4312886b05aa 0x31f61758573031e)) (q (w 0x18a42fe85fb1935 0x248464c4c9b85aa 0x192464d81fb10a2 0xb542fe85fb0ae2) (w 0x7ee0c782eb18fa 0xb5a175c23503ad 0x63c31481fb0522 0x3bc3cb418f8416)))))))))) (q (q (w 0xe8c18f863a83f7 0x15342a7802f1312 0x82e29d85a90b0a 0xdd2026c04d0ad5) (w 0x15fc4644797935e 0x4e40308a529313 0x31f615588da94a7 0x66c468889f1015)) (w 0x1ad41ca489f8352 0x67c4c687d10e96 0x1fc4489880b125a 0x44fc44f113e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,12544308434414017486853),(13,1950096024462786565),(14,515044718053547161499015979150),(25,125356473065558),(26,1491011),(29,103374078517964625997496327),(30,15237325877750203006983),(38,74357498236005667501695111),(41,59847953106111429574983815),(43,1179785),(44,116560313417877),(49,2150158270771006118234128973406212),(51,139103590424733),(62,1067465272343003277),(68,463926291654434864),(69,9961593115210722435078),(82,626455997559808350312398586006),(90,15237379927543069720595),(96,968373436358566035),(105,1071984270166769830),(107,1612349146651205687),(118,1396163717401862163),(120,421967749017640905964235237204143015870468),(121,9150409306713055330424),(122,9150553421901131186296),(134,8301904127413720400020),(135,389300641935207681905832873525591345864708),(142,9076770979996205637767),(148,1130525566757953671),(149,9076798002144061571207),(150,116010960257179),(151,65893393982529255817584773),(154,14905446623357811671084),(157,837758051981418645),(164,66195625320336024197562508),(178,8227964015537009361036),(179,1531287651356467285),(195,1062977070777794597),(199,1139547600761561152),(215,1026938368556441637),(216,7261652348774667755353967336112166),(217,5111776354931606614421562975297691),(218,139101979811997),(219,262470492369558261266127536146),(232,262474118076966323544475885574),(235,98967590576260),(236,125355869642884),(245,89471357805428340108328966),(250,100067236438150),(251,126455515504774),(253,391859900516810783),(254,30831298194880434066735108),(255,1013429776952729733),(259,869283249305419806),(260,74357498236005667501957255),(261,9335092958719265743028),(262,1769972931565568044),(264,1135012671898681500),(265,235847324770326),(268,1121523314164293729),(270,102266259734690),(276,901327947572963502295234478148),(278,126034501461787381667758092),(281,1139514071697440930),(291,886458763716739078921877053478),(292,13208364209916567371863),(293,118485651263155735139483654),(294,93096623225803162780139573),(296,126941269622481847775969294),(300,609136020754362200886062203014),(313,7674633752568625479820),(317,869296994543485073),(328,1139547607808778304),(329,89471284018450945624293380),(332,1121518367436087431),(334,959367336615452819),(335,100067639189659),(337,169328817643556),(341,16980418748),(342,3481897),(349,136903627808916),(354,8560320698775009263749),(368,864796144500588702),(371,549703412597448901392638066830),(373,103915929772164),(374,232751467765222564116929134614),(377,14905446628856040955950),(381,107598678058758090038738980),(389,869298644079460514),(392,851279847053607069),(393,1139514621721690274),(394,1139514621251829917),(395,8560320698774472663204),(406,9298023808193998979227),(407,1044961022799618212),(408,1135011022027219100),(409,9076798003793396162710),(412,8560320698773868544132),(420,16913006713),(422,869299742987010207),(428,1842008532686258180),(429,136352327770232),(443,80273342496835),(447,1121518367436087446),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(458,18791276561),(460,11953940565911115702276),(465,116561924366468),(466,125358017388676),(467,125358554259588),(476,12027736550504854511622),(478,74357129229057803783684231),(479,188022327394323),(481,2941225),(482,126457663250566),(483,9187514500331274297478),(486,123705796321361),(490,12839492374438441771036),(492,14942295089804420415504),(493,1783483730447704081),(494,15053020595190753755202),(496,923326993851793540),(498,932334193106534532),(500,986377388634980484),(501,119860593524899),(507,869299194304913553),(508,37480722217145821701881900),(509,15385147562957692182545),(520,13208337187768711651407),(521,1612345298226110519),(549,170427993604127),(561,468400752075997206),(562,981902380739747986),(564,7859209291242790887558),(565,186923151433796),(568,1914087023150030916),(569,1950197743649988644),(582,7932955736241568268438),(584,138550679707702),(587,3514711),(589,999917878962077846),(592,9076811516241478590614),(604,169329153187885),(605,1062977070844739758),(620,1333122671218974756),(630,262472608284849956897687650308),(633,139104999612565),(636,1540281106178916383),(648,1108009767241474203),(651,9187550532977523703905),(652,30239120162847),(653,74357498236005667501949062),(654,436896998315434006),(661,11363613213309903577117),(668,25233924197),(670,1013431976445862045),(677,1139536614101786781),(687,113260906021007),(688,138552692973652),(692,118761551470739),(694,188023401275411),(715,235303609466984),(716,1860043276791988246),(717,1071984270166507591),(718,262463237744594295481530769412),(720,13134644787616005505101),(722,32947139744644019507281964),(723,1648378493358686254),(733,1135037413527748780),(737,1387175209375014948),(742,131407076245678),(755,37782916805584029322084412),(758,13135468948547038912565),(764,881489781753175892616410841156),(797,139101979844796),(803,138555311210682),(815,106115355779234),(817,3911160151423622504501),(830,169328347848749),(831,1135044007576961088),(832,1769950938648330244),(833,1787965337157812228),(834,10957658747848140128288),(835,1914067227443822597),(836,1823994134176776196),(837,7748447747163028619411),(838,609136020532996765652402487430),(839,107598678058756990325923845),(840,1751958533056086060),(841,56631157776439),(842,3514653),(843,2515281263158786803703400460992540),(844,3547445),(845,262472305868950137102397882384),(846,4280108551392136192036),(847,11364333886012674973746),(848,3219725),(849,3318031),(850,3481873),(851,9076838540037124907174),(852,14499618272979467206722),(855,3449113),(857,3514649),(858,3547417),(859,3318043),(860,3416349),(861,4683326650489069047411050351887272877389692945),(862,262470492037476332793191841836),(863,468429892288659509),(864,3383583),(865,1040457422433992870),(866,3514655),(867,16711999704),(868,6287809440369762425722977250328582),(872,9334903781686459678748),(873,119688268305299409180672066),(877,139101979713693),(878,130857454641328),(880,3547433),(881,11363757363134139375652),(882,14942340130748496445506),(883,1783483730447679532),(884,1819512527466643500),(885,1842030525603495980),(886,9187491976835109216406),(887,9224493560170953719986),(888,32038895664264827462058000),(889,76473634933671680831619234),(890,15938536382617843548210),(891,15237433991081509568534),(893,292764214899245087),(894,3121461),(897,262474420603587145679784525828),(898,1860016886029533206),(902,3547447),(903,1387247788820561973),(904,19647332235247981995261984),(907,3547457),(908,3219821),(909,3252549),(911,1472713363241877508),(914,3481929),(915,2941257),(917,12080947341),(918,3318109),(919,14610298737421724516418),(920,8302007728897048961169),(921,80273342496875),(922,1026900988382969956),(923,954843394345042004),(924,37480722140567033904218156),(926,864771401797632064),(929,15436906723),(930,309521886338974375509729124381),(932,3514709),(934,2433056),(937,26297162157928486757777430),(939,1139514621720789020),(940,1134987379439861884),(942,963850593599782998),(943,819735405523927094),(945,1035908187637710950),(946,1008886589873487968),(948,126034501659974905484714052),(949,3481957),(952,138550545686580),(954,180333933559878),(957,1013426478418272388),(958,810728206269186100),(959,138551350796352),(961,76473265998789109008048317),(963,657604719426961424),(964,9150661547879103561848),(965,139102919524565),(966,169328347815965),(967,15385052987364913676341),(968,6247269392052798159050050571173894),(969,1117012568181407864),(970,8560329705973257527462),(971,76471679389618445088997536),(974,9224227824150620070042),(975,544999333565956134),(978,544992733543440434),(979,125358553636981),(980,3416445),(981,1035926876180766772),(982,3407904),(983,3383679),(984,119998505593084561080893444),(989,1026920778719633462),(993,1026937271394050132),(1003,116561924366501),(1008,1008928925903593630),(1009,138553766912117),(1022,1139548710005153988),(1031,9187514495383337353363),(1033,1139538264174731440),(1035,1878047778421571637),(1037,123709958062287),(1038,127555160891473),(1039,125356406153333),(1040,180326685646928),(1042,15385052987366054699085),(1044,139104932896948),(1046,7564052382712339865754),(1048,58337607564905675761123487),(1050,13134550211474074665013),(1052,1026919679208005684),(1053,1139536064345972893),(1055,4464580486932766097461),(1060,93393799696301145501483044),(1067,55531511914528),(1071,981901280825409620),(1072,262468981064678267941168398340),(1079,126457663250575),(1083,57179973910560),(1090,98967590576277),(1094,50583239688224),(1096,53332018757661),(1098,1860038328989442086),(1100,1787965339640979460),(1101,549710667369995814319500083332),(1102,9261373529272213880982),(1103,614076596096737093731865854005),(1104,56631627276341),(1106,1116972980930379896),(1108,1139531116677685405),(1114,9224412492627606724791),(1121,981902380337037398),(1127,1008926177124515936),(1132,207264921813062),(1136,129757876101316),(1140,1071986468787191953),(1142,1878056575655444533),(1144,1540287703718486098),(1145,1540282755446382614),(1146,3416421),(1147,423386198426517526),(1148,8523404687681584226503),(1149,1387155418501275701),(1150,3383639),(1151,262470492037476332793527459884),(1152,3383607),(1153,279253416017133590),(1154,247727118711250966),(1155,7231934393003637768244),(1156,131401304367238),(1157,1071984270166614182),(1158,153937466810400),(1159,1333122121328943140),(1160,65892360838755939798630540),(1161,47834460315677),(1162,423386199231823894),(1163,1540282755446104086),(1164,1139540462594072724),(1165,11437373172956055117855),(1166,1531287651155107925),(1167,981885336094474395),(1168,1067452076055625780),(1169,1067469668241670228),(1170,16980566252),(1171,9297884160865784561694),(1172,13208364209916567396422),(1173,56630687973398),(1174,9150310206077084893214),(1175,274854729019115366590001463342),(1176,257522661627167870579594682406),(1177,138003005079700),(1178,13135613061535890055204),(1179,3416405),(1180,9298230997419579277484),(1181,4280081524847844958278),(1182,1387155418165714980),(1183,138555109081185),(1184,139104999710901),(1185,869298643609600157),(1186,118761685950612),(1187,107598678058756988312379428),(1188,139104999612573),(1189,170428463505427),(1190,3416373),(1191,16980222140),(1192,2793781),(1193,35061985084649333087158308),(1194,2924885),(1195,287233524912201906522698580004),(1196,3136315825087020679204),(1197,16980082797),(1198,8302007728899599098006),(1199,3383655),(1200,13171443699621292458022),(1201,1139534415481462938),(1202,1116998822607650870),(1203,123158188204128),(1204,136904701681880),(1205,1396151622304153638),(1206,2531625),(1207,9076816018191838306482),(1208,765082007038280474758465732626),(1209,1387172462475051061),(1210,1071984268623077543),(1211,139104060145851),(1212,886458763938104537795170590758),(1213,2793801),(1214,9224371956382669463709),(1215,1396149973036736550),(1216,62871706505693199774892168),(1217,1121531562716569813),(1218,107598678076773038304157764),(1219,31435797993673398306619428),(1220,1026943868463816800),(1221,1531287651624853572),(1222,12544222866021097578525),(1223,186922681524277),(1224,1026926273861558336),(1225,20871118870),(1226,130857454665901),(1227,136904768676053),(1228,100067437764742),(1229,162734499340326),(1230,3514697),(1231,62870636653085369849487502),(1232,2793504),(1233,130857453854769),(1234,18791718944),(1235,1531279404817883218),(1236,13909367499717016461348),(1237,869298093920936096),(1238,5030594719408646270371490887073912),(1239,1139516821281816738),(1240,180326685524036),(1241,56630687973431),(1242,67102393593621030745907350),(1243,117658348167263),(1244,1026919676791791668),(1245,1026920776303419446),(1246,7084401004151520624668),(1247,9150598492536249680032),(1248,2531609),(1249,2531360),(1250,287234733948715503539704086596),(1251,102770058384057175516815396),(1252,11363716822490753155077),(1253,1387155418031472676),(1254,30240126795807),(1255,105565196656692),(1256,22079078422),(1257,238047958712351),(1258,1481748054784229444),(1259,53330005368863),(1260,9297978721614351212598),(1261,9335097462319832473764),(1262,1396172513494884383),(1263,7674624745369370738828),(1264,2793753),(1265,9187586561774072807636),(1266,105563586043937),(1267,1265559329550417942),(1268,188023401275423),(1269,71335183677961894706446501),(1270,138551351017569),(1271,1950105371452784676),(1272,35061985084649331610591254),(1273,4280059003001081430038),(1274,1333122671218819079),(1275,153935319138311),(1276,56631359103007),(1277,1121513960731312182),(1278,819741999438938135),(1279,9334921792243591536797),(1280,1031443076219117701),(1281,124825649627337670324174870),(1282,1531292598621872157),(1283,117661570228358),(1284,8744621485983115149468),(1285,1531292598487629853),(1286,1265575270522699812),(1287,522446697188851744),(1288,116561118240852),(1289,18791194631),(1290,1121523316177813670),(1291,74357239914028594649227462),(1292,9076811514592278274246),(1293,9150553435095270719608),(1294,102767107193252801845829684),(1295,9335178503470605254818),(1296,1531279404348096580),(1297,12544812896396356763712),(1298,35062833733974060490604612),(1299,33551491928950896100589612),(1300,8781695141208258961583),(1301,1477237859160858694),(1302,2924825),(1303,8302007728900270194847),(1304,1013428677844263072),(1305,1013430327178879136),(1306,123709554950225),(1307,71937838568131166416920721),(1308,9076843046387409543207),(1309,1026940575633998021),(1310,2924576),(1311,75564874335441879278280861),(1312,7221065244830796531410916342513700),(1313,138552693170293),(1314,139105000005820),(1315,138552827387990),(1316,138552693170260),(1317,138550679904310),(1318,9076843046387410083975),(1319,9335065929974206136480),(1320,1387172460931506229),(1321,386578382959305066761281567925472439017489),(1322,67102393539577835217404049),(1323,32038895664264827462000656),(1324,12544308441011691626564),(1325,4280113046196610187332),(1326,9076816013242291151026),(1327,6936718953624775065733),(1328,1612345298226176038),(1329,981897982156111924),(1330,12544348966810663952413),(1331,9076870068535266418886),(1332,1139548160316448965),(1333,1130533264211607716),(1334,1139540463466348708),(1335,8486322015906839584791),(1336,1135032458745126981),(1337,4624946528543653260316782477156500),(1338,35737819201567),(1339,103374594950228149008785430),(1340,35062243352573865502171165),(1341,16980082875),(1342,887303695062114436),(1343,13208337187768711561271),(1344,13208337187768912887863),(1345,139102919237789),(1346,13208364209916567396439),(1347,972894631594729629),(1348,105565196853300),(1349,1265568674258346022),(1350,981897982156210240),(1351,18791194679),(1352,16980475965),(1353,1396149973036711967),(1354,68916630976868551216070813),(1355,1396180210076278806),(1356,9150449855054633795732),(1357,37480722203628425615786028),(1358,37480722203630075017445425),(1359,981897982156128310),(1360,206716307046453),(1361,103374594981762692249214998),(1362,13134604256868827963428),(1363,1139542110049312935),(1364,1396198901773951014),(1365,13208337187768711176199),(1366,869298644079050780),(1367,3088416),(1368,544999333565825046),(1369,1639378441399312433),(1370,107598678076773038438522948),(1371,107602773289988398068310052),(1372,16980590701),(1373,1040432130981879953),(1374,1139514071965794452),(1375,108312969494662),(1376,74357461157846294518423702),(1377,1026940575633997924),(1378,233653200617510),(1379,154488363417638),(1380,57177826164768),(1381,8302003224201131196575),(1382,74356870862035935812698271),(1383,16980025517),(1384,13134604256868827963477),(1385,1040449725315408017),(1386,269902968788186869195566759980),(1387,1860038328989499447),(1388,127557308907629),(1389,9076843046387410460847),(1390,2941209),(1391,1013431976446140575),(1392,614085362838499057492575682680),(1393,13208337187768711561223),(1394,12544348983853698424900),(1395,16644571233),(1396,7674633752569565028492),(1397,468418346275307542),(1398,74357719596934553157623974),(1399,29059375136),(1400,1477237859160735749),(1401,1135026966690889852),(1402,105565330874422),(1403,2941239),(1404,117660629868630),(1405,1396151622304153631),(1406,1035947774888738918),(1407,963857187447693335),(1408,130307430326404),(1409,421967749342159459622661963987299036446724),(1410,7674638256168252850309),(1411,981886983952621719),(1412,138555311210687),(1413,549707643026093256057979797638),(1414,16980590821),(1415,107603142224867673168977988),(1416,138552827191382),(1417,1044961022799421613),(1418,138553900974177),(1419,1062977070912282788),(1420,1121526065091354820),(1421,9076770979996407218326),(1422,130857722839121),(1423,186923755470933),(1424,1121527164602982497),(1425,37480722203628425615786021),(1426,6936846556150277352341345514569732),(1427,272378244514564324466885181462),(1428,16980476083),(1429,129754184147025),(1430,118761551708229),(1431,123709488275604),(1432,881516070945989070249781796932),(1433,1540278906820018231),(1434,153933708501014),(1435,138553498476640),(1436,123709555335328),(1437,3088695),(1438,123709957972128),(1439,20736901142),(1440,123709488275652),(1441,139103590424757),(1442,70126147164364328817426564),(1443,118761551708293),(1444,136904768684247),(1445,1531277205324726301),(1446,15385971725539604209717),(1447,123709957603409),(1448,1062977069368352943),(1449,544994935519879221),(1450,16980271292),(1451,1387172460931538997),(1452,9076798001593970114583),(1453,8707908163813707849909),(1454,1535791248634716210),(1455,118761551200403),(1456,1387212596864000050),(1457,18790719505),(1458,131406002446470),(1459,74357461301979076927676551),(1460,139103590383803),(1461,123709957603473),(1462,206716307046485),(1463,9335178488075764588690),(1464,1013428677843878047),(1465,123709554950289),(1466,27649114134),(1467,557140121031335525053537443990),(1468,869283245211238428),(1469,8523368657784919343254),(1470,124808865546388),(1471,139104060186781),(1472,36876517584269137930526770),(1473,74357498236005668575559814),(1474,139104999710877),(1475,2924853),(1476,228706539700328),(1477,25233924212),(1478,20737630324),(1479,9335097462319832539309),(1480,139104999710893),(1481,170427993727007),(1482,136904768757975),(1483,139104127328388),(1484,1013431975909269661),(1485,153937466892319),(1486,1540295400299880470),(1487,1139538264443338916),(1488,9076770979996205965462),(1489,4990022473165680938140083596443780),(1490,423386199433338912),(1491,1139540462594072772),(1492,1139529467276435661),(1493,12214345781),(1494,8560320698774942154901),(1495,107605762279519288740454436),(1496,2150158273491163044394182490865668),(1497,7121298999746992775313),(1498,999917878961954963),(1499,1139538264443191472),(1500,1387172463682953266),(1501,423386199433150495),(1502,47834460594207),(1503,864795044384989340),(1504,32039855016569794759639046),(1505,959382182505652357),(1506,1022421581635739802),(1507,1396163717401862197),(1508,188022327492639),(1509,68010268576990810476822670),(1510,116561924366485),(1511,9076870068535266394151),(1512,1333122671084740656),(1513,9076870068535266394247),(1514,1044961022799356068),(1515,18790735889),(1516,153933708443665),(1517,3547158),(1518,75264118773202451481403598),(1519,1333122671218974768),(1520,1013428677374386321),(1521,8707908163813707776172),(1522,12617996332616565317651),(1523,100067236438167),(1524,549705528586604144961552375943),(1525,9187491977934352736390),(1526,118761685950597),(1527,107598678058756990325727277),(1528,846764701413228677),(1529,262474420603564631530274086916),(1530,13134550211474074804277),(1531,423386198426787871),(1532,126457663250599),(1533,107598678076773038438522916),(1534,1387164214594281522),(1535,12544348983854369562709),(1536,487301963811353673864000347711182460829700),(1537,1333122671084838957),(1538,2150098843603716468584701136879620),(1539,846844078439378445775355019286),(1540,1842020080779714564),(1541,1819512527936544812),(1542,6247269392052798159050050571116550),(1543,153937466613789),(1544,1013398437381013534),(1545,7121262956101197283358),(1546,4464634540574929838109),(1547,860288145685758111),(1548,139104060022949),(1549,869299743725289634),(1550,6247269392052798159050050571051014),(1551,123157382897716),(1552,8302039248048468779060),(1553,123709957988512),(1554,4503148070659668846165739286274198),(1555,7121298999747663904928),(1556,138555109081153),(1557,9076843046387410395302),(1558,522464291522641942),(1559,9150598490336890331256),(1560,4280036485002005241888),(1561,74961702855362755492569208),(1562,123708950970527),(1563,1067476821644779680),(1564,9335183041156770922616),(1565,1062963875161702575),(1566,2531350),(1567,2547734),(1568,9335119980315284979874),(1569,70126147164364328347664516),(1570,123157517148214),(1571,2809878),(1572,1540340479806816311),(1573,9334903780586948034588),(1574,41210571074357361143712565876545994872),(1575,74962182511230070920511590),(1576,2150170653798582344832527269773318),(1577,233653200879686),(1578,881451091183166767883663155268),(1579,74959267587872811111186552),(1580,1396207697397170198),(1581,2535563671855448907461402672087084),(1582,74355690216367624021074070),(1583,123709555318944),(1584,74961702855361653028151416),(1585,9150598489234090483832),(1586,169337474687012),(1587,15033958525),(1588,138553498501185),(1589,549703714459914880380212297878),(1590,27918000135),(1591,609138438938087858917432672390),(1592,74961702814827057358561400),(1593,609136625549358421578226122914),(1594,574474000446782233771974582422),(1595,139102919336093),(1596,1387199400644091954),(1597,123709957595281),(1598,1139547057784029284),(1599,123708951290016),(1600,139104932896821),(1601,1477237858892283921),(1602,136904834859108),(1603,1121524412534521910),(1604,35062833733975160203436085),(1605,609138741206458775317889073286),(1606,153938137628689),(1607,136902150111284),(1608,76471679389625041353441425),(1609,51682885672982),(1610,51682885673015),(1611,5839167519),(1614,477429394961784885),(1615,30239925518358),(1616,30240126844950),(1618,422001312612823391217029673264424748728326),(1619,1139547607807819828),(1620,3375126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676425,get4 s2676425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247a64cc4eb137d 0x326e0ba816d0a0a 0xdd2651c34d184d 0x3946094cab82f2) (w 0x27041514cad81d6 0x1afe2c086be995f 0x25c631189710e1d 0xe244b88c6311a1)) (q (w 0x37c2bd862314b6 0x82c47183af1256 0x228c22786bf11b6 0x227c64b880b11ce) (w 0x120423384af10b2 0x142c5bb489f831e 0x17742e389ae92e3 0x62c1800096ef))) (q (q (w 0xe3c616489f913e 0x30b6075844f0c3e 0x13bc468892d0a59 0x12bc64a84eb09fe) (w 0x32c60c7848108ce 0x25925b4cb690cbd 0x40c7889f1962 0x39463a87fa913f)) (q (w 0x5da658c81901b2 0x190c5864cb381b2 0x227c0008886996b 0x227e338818f831e) (w 0x171c2e283eb0439 0x180c32086430a2e 0x87265bc5af0b62 0x2b6c32d8cb98b62)))) (q (q (q (w 0x32ee32b86030c86 0x34c63a80f9140d 0xc540ce81ef186a 0xb3412e897498eb) (w 0x2fea4bac21d182e 0x32f63b58bfb8aea 0x1792388c2710e21 0x62c3f44cbf845e)) (q (w 0x2f8c65f854e9983 0x2f8c117854e997f 0x196632086589987 0x30024f1c62913c5) (w 0x34a600c28b0512 0x113c35f4cc583b6 0x331e56d821c8d7f 0x24aa664c6030c86))) (q (q (w 0x332446a897501b2 0x332e3218607105e 0x9942c481ed078d 0x10ac66585d70a52) (w 0x10f428585c9012e 0x16bc561821d182e 0x196c32086430b62 0x23245de88050cae)) (q (w 0x63c22786bf105e 0x90c18a43c78c52 0x12e40c587910fd6 0x1ad434c8c6d0216) (w 0x235c178874b126e 0x31d225cc897105e 0x31b618a83290b8e 0x122424280e918a1))))) (q (q (q (q (w 0xa2c628c1b7089e 0x1aac4a688fd054e 0x62c267810b0d5a 0x110c5a84c758c46) (w 0x12d456185af1026 0x24ac604875b09ce 0x19242408c6d11aa 0x30d44178315112e)) (q (w 0x2d4646487eb033a 0x2b0c22186370a65 0x30243ad84e7096a 0x30d45a88c851256) (w 0xe4463a87eb033a 0x12e4236846f07ea 0x225c4648bbd100a 0xf1c17886bf11ae))) (q (q (w 0x63c3118649089e 0x235c3318868878f 0xf1e44f83c70d7e 0x32ea1fac18b0fb5) (w 0x12d631488110b12 0x1eac29b895b1449 0x187c4dc84b510a6 0x42a25ac8510b02)) (q (w 0x1fdc35a8c6d07ea 0x120450e8c970e96 0x214430f8811031e 0x12e61d488f687eb) (w 0x296a1fac58907e9 0x113c25a83f50f56 0x160430f884f1372 0x227c1e382d710a2)))) (q (q (q (w 0x1f5a1e3c18f06be 0x180c2a6854f0c76 0xfd62c585a9148a 0x23421e3c829078d) (w 0x139e1e384b5913e 0x1a5a331c6bf18f9 0x121448e816709fa 0x1be438088fd0e92)) (q (w 0x113c1c4838b0e1e 0x296c28a86230c92 0x10ea3ebc623089e 0xebc3eb43d587aa) (w 0x2f8c2b8858511c6 0x4c41948b0d0c06 0x236c2d488a311ce 0x216427386630d7e))) (q (q (w 0x161458b44e7878e 0x15c41d78a5a8faf 0x1f5c2a7838911c6 0x190c195823514da) (w 0xd7c2278b0d0c06 0x236c2d4818f0c46 0x139c42c86630d7e 0x212415243c7878e)) (q (w 0x14a2273c2f10b3e 0x64456446638a16 0x21263218c408d7f 0x194a44fc6ad0729) (w 0x180c5f14a1d8b6a 0x212432d4a258ca6 0x3172424c3150cae 0x30644ed4b1783de)))))) (q (q (q (q (q (w 0x8d42a949db8b6e 0x45625e811496a3 0x2c5a25ec1c30549 0x130c2324b178c5a) (w 0x22d417780bf817e 0x98c63744c38536 0x29f245ac097012a 0x101c03e4a7d8052)) (q (w 0x2fb62528bec80fb 0x294241ac5751069 0x18b456d4a518c2e 0x21861be886095b7) (w 0x13e2112c2250e71 0x18844e444f988aa 0x27262bc8bde8e73 0x2fd25eec4a717b9))) (q (q (w 0x185c5c54bdf8b02 0x241e32489069717 0x2ffa347c61f0d1d 0x162465b4bf58c3e) (w 0x26a631189a897ff 0x1d120dbc37b036d 0x96c45a47458c3a 0x79e0f38246916b)) (q (w 0x3222123c61f12ad 0x72448749578aea 0x152e2a5883a921f 0x255a41dc5731509) (w 0xe3c51049578c42 0x1f7419386f29443 0xea435a810b0316 0x187c5108a5b0e96)))) (q (q (q (w 0x205443489bb0b02 0xfd415787d6950b 0x18942c48a850b52 0x187c52d4a8588ce) (w 0x194a52dc8691376 0x162c157854f0c06 0x15ec52d85a907ea 0xb44542886b075e)) (q (w 0x296e0c7844f08ce 0x6dc46b8a1511bd 0x2ccc0ed846f0752 0x288416180ed152e) (w 0x13dc49b890111fa 0x26cc64986ad0d56 0x296c19d80eb151e 0x6de1e3818f089e))) (q (q (w 0x195c32d86431971 0x42a52dc3151367 0x32f437f4a858322 0x243e156890e9833) (w 0xb3225ac1b70969 0x30ca303c5fb0c0e 0x19c44684c338a0a 0x305c261821c9883)) (q (w 0x2c5c5c783131992 0x317614a853b0c5a 0x26b2637c8e30b0a 0x62c40587f10c92) (w 0x31d608589ad8306 0x1204510874b0d6a 0xf1c0c7844f08ce 0x31ba63ec1b7096a))))) (q (q (q (q (w 0x120424388f101b2 0x31be41e844f08ce 0x15ec2b68c51079d 0x3cc62e4c89875e) (w 0x238c3eb81d50b0a 0x1c9463784f71912 0x1aac358880b11fa 0x119c2408c75177a)) (q (w 0x63c41e88a311ce 0x16a425a8871078e 0x2ef60db8c7d11b6 0x295660b8a551849) (w 0x119c24089ad1749 0x63c33888d1078e 0x30c25d2c1b7177a 0x23f454b894b18a2))) (q (q (w 0x13dc48686ab1202 0x12045d289ad01d6 0xf1c45188e708ce 0x6dc0c78bbd0676) (w 0x171c18941b7896a 0xe8c221863b0bb6 0x14ec3eb854d03aa 0x15721e3c5a90b0a)) (q (w 0x62c08244b595ee 0x1c1638286aa921b 0x1d4a4d6c1c70551 0x24c607589310bea) (w 0x2af4321823914e5 0x25241938a830cb6 0x2bde0ce852e94e7 0x14ba180c30106cd)))) (q (q (q (w 0x232a5d2c19d1866 0x19bc0c74bbd8af2 0xff41d1418f836e 0x3096282852c836f) (w 0x27ae29d89eb0fad 0x29ee1898a7b0439 0x30c62be857711a9 0x2142628c6030cad)) (q (w 0x2b642f64c5d8b02 0x1f144a688f50892 0x42c13382710d5a 0x22b42c081c91592) (w 0x7422f6c8af1096 0xaa44cd803b0512 0x9b44a688fd055a 0x1ab435586b104d2))) (q (q (w 0x16040e4810b1592 0x3192134c8c9119a 0x1ab465d81c9129a 0x18b44c1810b11b6) (w 0x2324310826895b3 0x213a134c55715b2 0x17b413488591306 0x32ea134c62d031e)) (q (w 0x1ffc3f28c6d98da 0x296a637c62d115a 0x1f243f48abb9576 0x31b43f84c759006) (w 0x31bc63a89831016 0x18b40c181910316 0x213c0e48a0e98db 0x2b6442c4a0f9192))))))) (q (q (q (q (q (q (w 0x17dc2f48a0f1306 0x120463685ed04d2 0x2eba134c62d031e 0x17b60e4894d11ea) (w 0xa2c06f8b3f0551 0x115c06f8914941f 0x2cfe4a68b4c95b3 0x72410285ed0db1)) (q (w 0x2ea46128ac2969b 0x60c2998b39100a 0x2ea46104baf82f2 0x60c299852d0fee) (w 0x27ac1554ba982f2 0x2d7a610c5850b52 0x2aec3e04b5f818a 0x206442e89e50ff6))) (q (q (w 0x218a55dc193030a 0x17b43d64c7585a6 0x32262e385e298fb 0x17743c5839b0f11) (w 0x16a4258854d1986 0x301a3c4c53b0b0a 0x1ab4355894d11fa 0x171c45a8264980f)) (q (w 0xb341ba860b135e 0x76c133880b06a2 0x266c10280d901ca 0x17b435686d9020e) (w 0x308446d81c90b02 0x18b442c883d0902 0x324e1a78c909843 0x2cfa65bc091135d)))) (q (q (q (w 0x24c0ba4cb98afe 0xe6c2a94cbb8a16 0x34423c4cbd8b6a 0x8cc0f786069997) (w 0x181a119c3750cae 0x8ce32b82330376 0x2c5c30588b51935 0xd441198321135e)) (q (w 0x120406c80e50fee 0x195a119c8110c5a 0x314c3584bff97fe 0x30d4320885e9937) (w 0x1f940ce894f0cae 0xbd418186e8999b 0x1ce41c98946999f 0xff41d241cf839e))) (q (q (w 0x251e062877c8e73 0x32925dcc6211771 0xd0424385e908ae 0x78415c803509de) (w 0x2f1c652c2870582 0x1aac4a6890111fa 0x334647380eb0d5a 0x178a669c7b10dcd)) (q (w 0x30443ef4cd58502 0x335e0d38b6a9823 0x242e59485d51215 0xfac00780130701) (w 0x11f266cc3a10736 0x2451d8013070a 0x296a51dc3eb001e 0x2ec266dc1bb03de))))) (q (q (q (q (w 0xe361e983d1071a 0x3c2125c6810495 0x171c2cd40f18386 0x336c07284ff11ee) (w 0x12046368c6f14b6 0x166e0c787e51046 0x2ec61908bff16fd 0xae401a828701e1)) (q (w 0x27f607589fc81e3 0x25fa5f2c45717c9 0x2822636c34303ba 0xb3432b86530536) (w 0x2340544a098c0e 0x23240e485428153 0x328a637c59f0b52 0x195c32d86430b62))) (q (q (w 0x33761d284769947 0x202a4b6c96d0545 0x116c23b4cdf9946 0x338e382810499c3) (w 0x3396075828703c6 0x2dd2487c90f0e11 0x3bc0c28b7595ae 0x13bc4058ce7868a)) (q (w 0x23f45ce82a699d3 0x41435686ab129a 0x2e7614380eb031a 0x13bc17883210fe2) (w 0x10dc04580a299d7 0x2c0c35e86a300ba 0x7a41da8455199e 0x1a9424584870686)))) (q (q (q (w 0x240447e8ad70dee 0x2b6408286ab0d62 0x1f445ce830305ea 0x5e40cd819f0fe2) (w 0xa1c27788e71146 0x20f465180eb02aa 0x7a615082d88117 0x33ac04543038572)) (q (w 0xa9a045c8e319d2 0x23f424389170bd2 0xed635686ab129a 0xc843f880e5166a) (w 0x10de40584ef05e2 0x2cd435588fd13d1 0x2d1c58046a381ca 0x33a63028b0388ee))) (q (q (w 0x33ae5bf86570556 0x10dc67586a30fe1 0x412351c8e31016 0x17a447843b5876a) (w 0x1aac4a688fd183a 0x33b60c6810b0d5a 0x228c0c683b501d2 0xc843f882f111ce)) (q (w 0x33be41e89af0486 0x236c2ba85ed113d 0x33bc1fb87d10556 0x22c43886a306a2) (w 0xe52045c4ef11c6 0x28dc38087d10d66 0x21c40e481ef0546 0x12043c48b9d11b6)))))) (q (q (q (q (q (w 0x1a8e2e382a10a2a 0x227e2d4858513d5 0xe4c1d584cb0719 0x10e464183d10a42) (w 0x1a8c21b438d8b02 0xc3c4d787f10cbe 0x13bc41e82f10642 0x18840e48c06886f)) (q (w 0x1e2407288db181e 0x832265c2a10902 0x93c2d387850f1a 0x121c20a85ef0cca) (w 0x125c3da815d0916 0x1c34088894d0d8a 0x246c17687070e16 0x836143834501de))) (q (q (w 0x202c67584cb0fe1 0x93e21b84ef0a2a 0x41220ac19b1945 0xe32265c0eb19a2) (w 0x1ac435a87250ec2 0xd441fb87d1072a 0x236c56c84cb10e2 0x14542408789031a)) (q (w 0x1fc447388a30542 0x10dc127883d082a 0x2b9c33684ef0116 0x84e109870a8117) (w 0x12c2127c18d19c9 0x8321cac5150902 0x2902106c4ef02fe 0x1ab221bc44d0be6)))) (q (q (q (w 0xe5404544b18bda 0x29ec2fd86a68117 0xc6c4a08acf18a2 0x132e3098ab0872b) (w 0x1e6438688fd1545 0x1a022d3c6330f46 0x78c28c46a38726 0x1b161a28b748d4f)) (q (w 0x152c3f8817f09e2 0x5fe405896501ca 0x13c618d8c391281 0x19b442c817f15cd) (w 0x76c1ca417f8116 0x105c08486ab0dee 0x115c1c6439581d6 0x1ad448a87250ec2))) (q (q (w 0xfdc08487d10d62 0x16a42d888db069a 0x20f447388a30bc2 0x331437b4785831a) (w 0x23dc35585d70752 0x1f443218c8d0caa 0xe543c282810cbe 0x3ac34988e30b8a)) (q (w 0x13bc0c682cf10e2 0x5fc573831b09e2 0x20f442c854b0fe2 0x1782045c08b0cda) (w 0x11f20bfc5b10462 0x24007838501a2 0x16d466c83eb0026 0x13c65818652872b))))) (q (q (q (q (w 0x8363f588d70419 0x1f543c2c1850d4d 0x27045dc4789849e 0x1b1248dcb350f6b) (w 0x1ed408449eb830a 0x339c3ea87b5831a 0x3ac1438481136e 0x290410688049483)) (q (w 0x1e14402420d8f12 0x29bc4f5478592ae 0x2dfc2cf8785100e 0x26dc15c820d1762) (w 0x23f448b420d8902 0x303c07286ab1236 0x1e2616987dc8f0b 0xb4c3fc491b8f0a))) (q (q (w 0x246e24089b71236 0x246c4dbc2d310d1 0x27e43fc491b841a 0x246c5d882d310d6) (w 0x2ada106c829041a 0x177428b876b0b3e 0xdbc15285c70dfe 0x162431082f1135e)) (q (w 0xa945ff865a854b 0x243c3f542a58b02 0xa1c0f1824f0582 0x1ed43f6424f81d6) (w 0x1f64152491b91aa 0x2b5a152c1c90f6a 0x253448088fd194a 0x4143dac6ad0d56)))) (q (q (q (w 0x235c3f584ef031a 0x3ac127891b054a 0x255c419424f850e 0x2dfc651859f105e) (w 0x93c5d8819b0642 0xa9664d810a849f 0xe3414482450de1 0x1d845dc867d0402)) (q (w 0x1ad44a682ad0e4a 0x2b24100c6ad0d62 0x21b427785810216 0x18840c68a0f006a) (w 0x26dc1af82d30392 0x205233ec24f0f12 0x66c1908ca305a6 0x20a4106824f0cfa))) (q (q (w 0x93e07286c4841b 0x13bc0458185191e 0x171c4d783f68cfb 0x76c1c680d30f7a) (w 0x1c943b08be5066a 0x1ad447e8ad70dee 0x4241d486ab0d62 0x2ec43ed818d11ee)) (q (w 0x3ac34988530b12 0x323c423881110aa 0x2144277867d0fee 0x8360458829041a) (w 0x22021c6c67110fd 0xae416b467d8ce2 0x1fea362c20d0d27 0x195a37bc67113f2)))))))) (q (q (q (q (q (q (q (w 0x181c1428b2909ce 0x266a273c621059a 0x73a1e1ca610786 0x1ab4344894d11ea) (w 0x33b456c810b199e 0x15d431087df13ca 0x77c0f288751106 0x314c3a847898786)) (q (w 0x36447b848b0a3e 0x1e2452d835709ce 0x20641d783c303b6 0x18a437b867109de) (w 0x15d429b81c90116 0x147c414838c8a3f 0x83404586c515ea 0x1bde657810a8a3f))) (q (q (w 0x283c100478985fa 0x724310810b1592 0x12e406942018b02 0x336c10785c71962) (w 0x2aec10087df14b6 0x13bc40c888310ea 0x1624414838d0ce2 0x1b1457a851f0cfa)) (q (w 0x8344e7820d0116 0x17fc31a84f08403 0x27441e8420d8bf6 0x12e63208b0c871b) (w 0x2c8458c85c519b2 0x17cc25a44f18b52 0x2a3a25ac7530582 0x31642b544b18962)))) (q (q (q (w 0x13bc3da8a8e8a3f 0x2a2c481467d81d6 0x17dc25a46c58212 0xb5414844b59262) (w 0x80404586710ea7 0x80633882908117 0x30723dac01301a1 0x17b43cd491b9426)) (q (w 0x2624498c6170c66 0x22c42788d11192 0x1fac121891a93a3 0x235c1788321135e) (w 0x42a44bc897105e 0x197c1ba891b82f2 0x195c2d886431836 0x17b441788970cb6))) (q (q (w 0x1e8c3cd86b50d32 0x225e40f85830c66 0x1dac2a18ab307a1 0x1bfc29b83af040a) (w 0xa8c47186d90e46 0xbc41b88c210bda 0x16040e486210c92 0x1fc427f878493d7)) (q (w 0x197c1ba81a9125a 0x195c2d886431836 0x1edc38c89eb0cb6 0x225c41e867b11b6) (w 0xb641af808b0c92 0x243da471993a2 0x2ce43c584431476 0x1e1619083710a66))))) (q (q (q (q (w 0x1ed632d8ce90cad 0x20741e847858f0a 0x163442987ab1076 0x207642c883910a2) (w 0x6243fb8a370f79 0x7bc119810902f6 0x26bc3ed881d0b8e 0xb64190837106de)) (q (w 0x36430342339022 0x20740bc81ef0212 0x306c10e865f06ea 0x196c32b85b10c86) (w 0x267440882d90466 0x1e643d086b512be 0x20e440f86330f46 0x8ce4e8871910b2))) (q (q (w 0xa8a38cc60508ed 0x2c741e5481d970e 0x154c46783890b92 0x267415181c1197a) (w 0x18cc3d187a10d32 0x2c343018641075e 0xbc442786170b52 0x232c41589af06de)) (q (w 0x18ca41cc89f177a 0xd44655489791b2 0xb6460a88030216 0x160c31987a30d6a) (w 0x1fa4415883916d2 0x234430b85a916fe 0x10942f042d9909e 0x11f241cc43d1846)))) (q (q (q (w 0x1fd2442c553110a 0x26bc3ecc7d9182a 0x20e42f081a30b92 0x1f6241cc617087a) (w 0x20e41b9865f186a 0x30ea1b9c30f0c2e 0xc3e18789af0cbe 0xc3c41e83731021)) (q (w 0x15c44428cd9087a 0x180c302864117c6 0xb6432d8653063e 0x22c11985a916fe) (w 0x171c2c6423385ba 0x81413385e10bca 0xdce0a1891885b3 0x18cc3d186b5151d))) (q (q (w 0x262416788670fb3 0x19bc43e88c90c26 0x20e6119808b11a2 0x234441c8b4312cd) (w 0x169a41cc2330116 0x30d22d3c4ff068a 0x3bc2d3489f8346 0x304c65187f881df)) (q (w 0x1f6440a87dd182a 0xc6c2a586130afe 0x5ec48a45a7859e 0x227c40248d989fe) (w 0x15c43ec85e911b2 0x3ac21e85c90bc6 0x21a45618a7b0cbe 0x22c2d3882f0fd6)))))) (q (q (q (q (q (w 0x190c56782cf0a96 0x196c2d789410c82 0x169e41c82330636 0x93e27f817b049d) (w 0x20f41af892d19bd 0x169c3f88871049e 0x152c045831b059e 0x142c0bb45a78466)) (q (w 0x14d42fc47d9812e 0x171c316856f0c06 0xebc1d4888103de 0x17e623e83891362) (w 0xea421580970ff5 0x121c24484eb09fe 0x1fec60b87d8913f 0x172444f80d901ca))) (q (q (w 0x194c2d78a8d087a 0x1814226845b025a 0x13ca44fc2171032 0x3e460b84f38c0e) (w 0x305439e87fb03da 0x227c2fc80c7019e 0x23d447e899d05b6 0x18cc3cd87990f42)) (q (w 0x1f7c2bf8a7b0c26 0x152c337881910fe 0x169c1198839159e 0x300c08886e68bf3) (w 0x23f4156815b0f62 0x2e6c35586b10d82 0x228c27f833f01ca 0x56e2c0818b11ce)))) (q (q (q (w 0xd9c330833719a5 0x68460187d104e2 0x14bc47e82ad0e2a 0x10b435586b10d66) (w 0x239c4518aeb0212 0x17a421b489f8b02 0x19741b388f103f2 0x300c530883b1816)) (q (w 0x1b8447a88fd12be 0x1ca439187210e2e 0x1a2447183af1362 0x36406f80e9162e) (w 0x56c4058c33113e 0x5c0178a9905e2 0x90c47388a3074a 0xe2414a88870316))) (q (q (w 0xb620fcc8db0b02 0x56c35881cb055a 0x236c2c082431736 0x2c5c2c6897485b3) (w 0x17ec16c880b01e6 0x16bc221839d0ca6 0x152c3f8847d03f2 0x2b3c41e8a7b042e)) (q (w 0x17e416d8295110e 0xb6611988390b4e 0x1fc440580e511b1 0x15c1578030886f) (w 0x6840fc80f300fa 0x10dc60b8c350fb2 0x11342d382db0fe2 0x195c10b854b025a))))) (q (q (q (q (w 0x181432985af0f26 0x20f453d82d908b6 0x8cc41c8acf0bf2 0x72c1c985448063) (w 0x17a42f9815b0b02 0x13ca02bc0e511b2 0x1f641e8c1701e6 0x42c35688f500ad)) (q (w 0x7b403e880b0316 0xc406380cf114a 0x1fc453d824305b6 0x17e441e88db110e) (w 0x8cc567854b0b4e 0x181c57787288063 0x15e1d782db079e 0x16143e088810312))) (q (q (w 0x176c129827904aa 0x336421e85c90bc2 0x1f6302847d0712 0x178428582790359) (w 0x10f42e48b390a52 0x32f45368a8d08ea 0x160c53d807d056a 0x152c33788190fbe)) (q (w 0x190430185a9159e 0xc458682ab0636 0x238a03ec8390466 0x9542b8858500ae) (w 0x17242f085db04a6 0x11f41c48cd9087a 0x15c423840578c0a 0x153c35888e30712)))) (q (q (q (w 0xad408587d714da 0x1fc453d818b00ae 0xc6c03e883d110e 0x2c3415586030c82) (w 0x20e456780310b52 0x26ca018c2330a96 0x6240844057935e 0x4b617887a480fb)) (q (w 0x28ea0adc5cf0a5d 0x7e63c589190b5e 0xed2119c4430a51 0x2d1c66e425381ca) (w 0x23c432e892884ab 0x12d215ac573075e 0xb660f183af01d6 0x219a21bc0b701a1))) (q (q (w 0xb5442782d30962 0x11c604580311192 0x11d656b86ab1735 0xafc06985f71891) (w 0x240447e85890b8e 0x76c0f186ab1196 0x1fa40c586c50212 0x1a4c2a58acf14f6)) (q (w 0x20ac018833b01d6 0x12c6238808b10fa 0x257c5fe85f70569 0x1dbc3b3869911fa) (w 0x194c32b8c6f05e2 0x12d629b86210116 0xf4441d82671655 0x1b643918773040a))))))) (q (q (q (q (q (q (w 0xebc0e486510bda 0xad42fb8bb889e7 0x1d9c34c88fd12be 0x13cc32d8c6f0ede) (w 0x18840458537096a 0x232c2c48268896b 0x20ac318884f096a 0x11c443e84b110ce)) (q (w 0xb4404580311192 0x22c01884b110ce 0x11c65068a8e84d3 0x12c631082870392) (w 0x12d60c581c90f11 0xaac414860316b5 0x13ce2c585a9161a 0x9a62c0803104d2))) (q (q (w 0x22c13484f31191 0x1a8c4d842698062 0x1edc1d7856d13ea 0x220436c87230e9e) (w 0x192436385ed0cf6 0x9a425586310116 0x21140e488750062 0xc413484ab0f0a)) (q (w 0x195c58087188117 0x151615880cf0cb6 0x22e01887530115 0x9543b7860508e5) (w 0x18842cf85af17f6 0x1dac41a44738392 0xa8c23b86ff0712 0x196c32982f10c0a)))) (q (q (q (w 0x11ce25581c908e6 0x9c40ce8b730f99 0x1fb45cd8205100e 0x17b425a86ad0db2) (w 0x12ac36384730392 0x26c42268b2c88e7 0x23f44af8725056a 0x1eac08586ab0d62)) (q (w 0x1b1c2398ba910a6 0xc4134808b0956 0x11ce21e8662856b 0x6b401184270155) (w 0x175c5808a7d0a52 0x11fc21e8b3908e6 0x151456781f91232 0xd7c15a854b03f3))) (q (q (w 0x12ac10686390116 0x23c2045c03104d2 0x14a423b84eb089a 0xf441e7842d0712) (w 0x1aac35888fd0e4a 0x1e1443f8baf0216 0x83431c8c85075e 0xb540fc42b58956)) (q (w 0x83431c82b50a96 0xc4134808b0956 0x2c342fd89828117 0x29a467041f98b16) (w 0xe545d342b58c82 0xfac1c2439599b2 0x181450e800f0a8b 0xe5423b8b5f1402))))) (q (q (q (q (w 0x7e4045439599b2 0x832045c03104d2 0x15c44c185fb161a 0xc601882690116) (w 0x22e21380ab0359 0x22bc2c082d91161 0x1b1a0fcc031031e 0x7e463a4269895a)) (q (w 0x19b445b848104d2 0x28440c78031115a 0x7e60c78031115a 0x170a2b6c2cf1095) (w 0xc6c65145a78392 0x1ffc0d185a71096 0x1e8c34c882301de 0x15f43d381f90c66))) (q (q (w 0xc40c788af116e 0x169e072810681df 0x22dc31987a30d6a 0xdd22e1c18f0062) (w 0x1ffc0d1835118ca 0x72410282670b86 0x18cc3d186990dc2 0x15b40c78031116e)) (q (w 0x1e9c2be80ef10c6 0x63c45b81f9115e 0x19bc43c40ef8062 0x63c45b80ef0b87) (w 0x16c42f040ef8062 0xb54258884a8bf3 0x63c4578031031e 0xa8416b44b18062)))) (q (q (q (w 0xb6232ec2b90ca3 0x63c01888af0b02 0xcec27f84748cc7 0x23f41d48a7688eb) (w 0x76c35580d31202 0x19ee07589030212 0x1a4e3f283271999 0x171c351cacf14f5)) (q (w 0x1ffa38bc8230d8b 0x19ec23a818b0d26 0x198c45885890e2e 0x21e419d865d1096) (w 0xc40c780ef0962 0x3bc63a84b183f2 0x2fda32ec18f0062 0xf341c6466389fe))) (q (q (w 0xd945a643cd91ee 0x67427380d9079a 0x76c33187ff182e 0x16041d785370786) (w 0x296c10781c90c52 0x197443c84b50fca 0x22bc0fc84b110c6 0x3bc0c780311046)) (q (w 0x22c42c4859a86cb 0x12d4318851506ca 0x12c4431865d10f2 0xc445780ef03f2) (w 0xb4442541f9831e 0xc4258886303f2 0xb62077c0ef031e 0x9a445881f98af6)))))) (q (q (q (q (q (w 0x278c431818f0902 0x22dc07784810b16 0x63c01888ad0cda 0xb662c182d884d3) (w 0xf42105c3c70415 0x1ffc4ce81a3146a 0x185c5c58c150f42 0xc40c7858304d2)) (q (w 0xb6443184af0ada 0x1f9410588b1075e 0x208c24085a916fe 0xc445b826901de) (w 0xc445b85c3031e 0xc607784f3031e 0x1fb2077c3210829 0x8ec00e420b831a))) (q (q (w 0x180c3c1401d815a 0x9a62d48b0d0556 0x121216cc2790439 0x312a1b2c37b06fa) (w 0x1c6432b437b8eae 0xf1e11d821c86fb 0xf361d484830a3d 0x221220ac3af079d)) (q (w 0xe24536448396a2 0x3e607c82cc8963 0x6a273c34b0f39 0x7cc07c401b8396) (w 0x86c10b86a281f3 0x147e20380ac842f 0x91a2b6c57d105d 0x16041c789870bee)))) (q (q (q (w 0x255455a42478392 0x116425284988b37 0x1f3c2758cd68cbb 0x8141b082710cca) (w 0x1dbc3b386e10f5e 0x72425a8aa50fde 0x15c42c588d70c42 0xb4c31c88551106)) (q (w 0x16442ca84a905a2 0xb4c44143618c5e 0xd8446686710b2b 0x198e557863286c3) (w 0xd440ba8cb707ed 0x62440487cf0a12 0x16a45bf87ef02f6 0x41c0bc88d701b2))) (q (q (w 0x1e6c35a810b1972 0xb3c42a8b8b0f46 0x196a349c8370b1e 0x1a4c466471786e2) (w 0x19bc33688eb1106 0xd861b088e70cce 0x299a349c0fd1975 0x6a429647198b8a)) (q (w 0x21b41b088c08ea7 0x1d5e4b9846c86c3 0x1dae45c86691159 0x12123c1c1dd1809) (w 0x1e76208840f0be6 0x159c2b2805103e9 0x17ec3008a3e8f4b 0xa9c37e864e8c03))))) (q (q (q (q (w 0x1bf6183861d09c2 0xe3c4d3858118a9 0x2d7453247ab8c36 0xe444a947b78c36) (w 0x4f409347cf838e 0x1f660af80bb05c6 0x1e2c45b47ef8cae 0x14dc2cf89c49013)) (q (w 0x238c30f838f0ae6 0x18ac1d488db0ca6 0x57c199849b161a 0x20240c788c512c6) (w 0x14b4294842d0c82 0x2ad45168a849013 0x22f430f838f0ae6 0x2d2443d87c7117e))) (q (q (w 0x167c3638b0d0baa 0x22aa414c6410ca6 0x20a42ea8b490f16 0xc4414c6410ca6) (w 0x6840d185291012 0xea444b48098a5a 0x1f0c4b1815f0936 0x1e2c58688ab0f4e)) (q (w 0x2024018842d0c82 0x198a417c5290a5a 0x20de30a88bd0afa 0xf14132800d0439) (w 0xccc24d862b17f2 0x17642e7883707ce 0x57c0b18161161a 0x5e440480310246)))) (q (q (q (w 0x8f4294852d105e 0x57e32086530cae 0x57c4b18b0d106d 0x5e440480310c82) (w 0x49a0afc52d105e 0x38c55841618436 0x4f609e865682c7 0x49c24d800b0789)) (q (w 0x176632b82e30fb2 0x258a404c66f10f5 0x4f6320852d027a 0x6b409e818f106d) (w 0x2c340af852d02f2 0x20be29484490c82 0x17542e782cb0acd 0x1f640808c510cb6))) (q (q (w 0x18ac199812b0176 0xf9c22f89630bb2 0x6a40af85290c82 0xe3c43b47d98a5a) (w 0x20bc3ec88bd0afa 0x14b40bc8641161a 0x1f660c78529085a 0x176431587ef0665)) (q (w 0x57c296864107ce 0x20a209ec13d12c6 0x190432b844906e2 0x14a4296813d118a) (w 0x195a2ecc7d9031e 0xc445547d986e2 0x19bc018887a8fdf 0x131c171813a9053))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc320845b08f2 0x14b4320813d0cae 0x170a09dc5d902be 0x4f632086570642) (w 0x20a20afcb0d0f85 0x190409e84a5170a 0x2c34580413d8276 0x49c00280b908fa)) (q (w 0x49e32b82e30ca6 0x22f22e1c6170cc5 0x41a2ecc57d161a 0x2440ba87c381b2) (w 0x1e8c0c486b50f8e 0xd4c2ec8aa10b86 0x87419581270346 0x194c26382e3047a))) (q (q (w 0x1f9c426845b0cae 0x4f432088271156 0x250441441278062 0x212a093c641024e) (w 0x19bc43c89410b86 0x11243e2415f82be 0x57c0bc81890a5e 0x4f409384a50fca)) (q (w 0x2142093c13b0c82 0xb720afc9b91662 0xd5c166825b1796 0x20a60c4866285c7) (w 0x20be0de81bf0c1d 0x1ee60c881830f71 0x1ee43fd81810f81 0x20e60bd8662906f)))) (q (q (q (w 0x58241dc7f70fb6 0x19045b741618022 0x306c560821c90ef 0x128c1e28b91110b) (w 0x2c05d8125017a 0x68c0d4816110ee 0x1904317896307ce 0x196a0b0c50308be)) (q (w 0x221444bc5b1063e 0x49405e84a3078a 0xf9c43b800b0176 0x140c4b1845f0c5e) (w 0x24413d8796817b 0x2424485848c824b 0x12c1e281250abe 0xd4407e81750946))) (q (q (w 0x117c31783e70246 0x4945c280bc824b 0x140c29789630c82 0x117c3178641105e) (w 0x63c42640bd82c2 0x19043ec41259096 0x25042e1884c82c3 0x200428289be8b87)) (q (w 0x176423385c302f6 0x170a3cbc641118a 0x49c282880102f6 0xb4c46285d90f2e) (w 0x2f43f380bd0c82 0x2f663b803102c2 0x11642528bed1995 0x18ec59c83ea82c3))))) (q (q (q (q (w 0x2d040b083210352 0x444138823094a 0x176625287848b87 0x23143cbc57f1261) (w 0xb4c2ec884d117a 0x21de2838c228bb3 0x8123cbc797115d 0x9160e4899b048a)) (q (w 0x17644258797116d 0x176601882cf05a6 0x185c3cbc1790cc5 0x2aac44288b0913f) (w 0x17d40838c1d01b2 0xc7c4d7812d0486 0x196c32187e505e2 0x16d43298b2916fe))) (q (q (w 0x257c44f887710be 0x1e8c3cc86b50d32 0x2f430b85830c66 0x4b6317884b1116) (w 0x22ac09682d3116d 0xb3c2e182b906c2 0x4b62ec80bd0062 0x2fb457085070729)) (q (w 0x22164628459094a 0x141c32e8bb51745 0x11642528bed072a 0x5e461143958c5e) (w 0x23662c1888b8cc6 0x1f1c1908c931091 0x198c0bd81810fce 0xb4c44286170f2e)))) (q (q (q (w 0xe542858801109a 0x15c41344849817a 0x185c42488d89213 0xb4c4428909109a) (w 0x120a424c0bd072a 0x194c32d86030c0a 0x212466c88c30b6a 0x170c2ec812d072a)) (q (w 0x4b601880bd059e 0x17821cac38f1569 0xb4c46244838842 0x1acc3d08b8a8bb3) (w 0x2eda424c18f109a 0x15c42bf88bd0502 0x153c11b8be2910b 0xdbc4bb827a91b3))) (q (q (w 0x2314424810a84f7 0x4b40c782cf05a6 0x1a6429589a886df 0x12c440b452b8f46) (w 0x6bc13d837505e2 0x18cc3cd852b0382 0x1f1c0bc8623104e 0x22120d7c18f0312)) (q (w 0xb4c46281af0892 0x5ec3e3880106a2 0x21345bf87e70312 0xdbc096818f059e) (w 0xdbe2d488bc835f 0x32e41b744b18afe 0x167c167884d0f36 0x2a84096818f035e)))))) (q (q (q (q (q (w 0x63c167884d0962 0x63c2ec81af025a 0xd3c02b41af825a 0x2534311869e86df) (w 0x1c3a258c5ed11b6 0x12c42fb846f0712 0x236c49b894d0c46 0xb4c16788590bda)) (q (w 0x157c30344b1825a 0x14bc0ba8657083a 0x202c3f885090642 0x5e40c0818901b2) (w 0x12c4356810b020e 0x6bc16987d106de 0x1f3c06d871e86df 0x41c20680390772))) (q (q (w 0xf3c2fa85f30a6e 0x91c356872307a6 0x188c0c785ed071e 0x181c12e85e0883b) (w 0x9ec32989af06d2 0x107446d85b50cb6 0x141c24a880b0f26 0x4b429785330a12)) (q (w 0x2f461781ab1146 0x20f41b782cf10b2 0x1a4a12ec1af05a6 0x160446d427b86a2) (w 0xb4c12e857104d2 0x1f2c13d880484bb 0x198c0bc818902f6 0x2d3a134c6150fd6)))) (q (q (q (w 0x20ec41085090346 0x1e6c3d085ed133a 0x4b430a8583059e 0x185431981af04ba) (w 0x9ee096825d0b06 0x11141b4c5090a5d 0x6240bd87cb100a 0x1fac561866302f2)) (q (w 0x18542c180bd04f6 0xdbe0d7825d025a 0x196c237859f1309 0xbc420ec93711ea) (w 0x1256319883f0f36 0x6bc13d826906dd 0x9a612e8583025a 0x2f443b894f1585))) (q (q (w 0x6bc13483210352 0x23d42f6815e84f7 0x185413d8b89126e 0xb3c12e8583025a) (w 0x57e1348b7f0b3e 0x2940a680fd160d 0x4c0048c1b01aa 0x6bc23380bd07d6)) (q (w 0x16d40d4812d059e 0x195c3218b7f0b6e 0x9403d42698642 0x3f4583814f029a) (w 0x14bc21f84170946 0x181432182690a0e 0x6a432b85b50b6e 0x18bc05e832116fe))))) (q (q (q (q (w 0x1a641264269835e 0x18cc41f87a30712 0xbc418f8a250ae2 0x9742d486150cb6) (w 0x936096815f059e 0x29448f82e3135d 0x68c1a880fd02e2 0x20442c1883b0a12)) (q (w 0x18bc05e8269049a 0x97430a81af05a6 0x296096815f059e 0x2f6462857f1179) (w 0x4b6461818f10bd 0x57e20b800f0789 0x2d020d7c44314c5 0x3c00983eb0702))) (q (q (w 0x7fe22281ff10be 0x40209dc5030275 0x2272126c49f0a12 0x9a6329825d8bf6) (w 0xe0213dc031127d 0x150a171c0ff01ee 0x161c2b241cd839a 0x11da1b7c6250a76)) (q (w 0xc1425e44b199b2 0x14ae0668b2e897b 0x15fe1c183850931 0x1cf22dbc66b0e79) (w 0x63c43145d98cde 0x1414093460790ca 0x1a7e2c385508d27 0x22e238fca111159)))) (q (q (q (w 0x1a14102483b8cd6 0x16f4593468584e2 0x21e4018883a9093 0x13dc478483b85a6) (w 0x31741e9487788aa 0x2882442c84b1372 0x15aa44ec2470be6 0x2132485c1bb037e)) (q (w 0x162c19c491f8062 0x1c00885b68673 0xc442045b7801a 0x254e2d487d69263) (w 0x6fc0dd800d1705 0x3400385d892ab 0xeb41e549638022 0x16d42a943cb8822))) (q (q (w 0x6e42d485528823 0x114c2364973837e 0x15e62bc863292eb 0x22924bbc4170789) (w 0x6e419749898cda 0xf9c32341bf837e 0x86c3138bdd105e 0x254449e432f88b2)) (q (w 0x2ee24a8c1c9113a 0x26a614389a78d32 0x86c19785030c8d 0xcbe3138459105e) (w 0x6c2323c1a3145d 0x6c606c85f50a12 0x281a417c3451525 0x256c2a049b398fe))))))) (q (q (q (q (q (q (w 0xb324adc2f10be6 0x26fe31780fd06a2 0x12624e2c0fd14a9 0x11ea4e8c6270952) (w 0x140c095447b894e 0x27ae0188c2893c7 0xc447749f5910e 0x28062248be093f3)) (q (w 0x1eda506c6090a2d 0xeec38c47b7860e 0x8bc11c84ba941f 0x62c3c4422f841e) (w 0x11c614384708f13 0x28460ca82ff0ded 0x11ea50ec5ab0a99 0x109424c447b88b2))) (q (q (w 0x136026851a944b 0x285e31583bb142d 0x1e524c3c537130d 0xc1c1514a2d8a76) (w 0x28ee2c18204946f 0xcb60a5832d02a5 0x261a1ccc3ef0731 0x15405549878392)) (q (w 0x6b4118800b0136 0x50c1958161177e 0x194c32d85330c86 0xf7c5f68b0108f2) (w 0x2d0412a840507fa 0xb5c317849d0a12 0x11ba118c4590f0a 0x24dc47a881712b6)))) (q (q (q (w 0x140c199449d8c46 0x1a7e29d869e8667 0x25824adc50d19b1 0x15d429b883503c6) (w 0x2e42fd84c692c3 0x11644a283330a06 0x17c42fb8744947f 0x2986284889a9483)) (q (w 0x2d1c21b8a3f01a1 0x28fe22f84a508f2 0x23f444a8a390915 0xe6c23f4a3981d6) (w 0x111421f8a6294cb 0x29a6335884494cf 0x26a536c03110b5 0x2404554409b84c6))) (q (q (w 0x29be1d486d70936 0x2ba253bca6d1099 0x166c58f4a7b888e 0x24844dc861f0ae6) (w 0x166e42d859f0b52 0x241a490cbbf0b99 0x135c5a58b1f0712 0x241e0c6885b1342)) (q (w 0x1794647841b1241 0xab413384d90bba 0x42c0e086b11592 0x26e41fa858b0aaa) (w 0x166c4d08b4b0712 0x216c48385570af6 0x1f6c26b8467031a 0x166e00180d08837))))) (q (q (q (q (w 0x2e8440783c508f2 0x11642538627093e 0x2d1c21b84788bbb 0x129c22c86c70bba) (w 0x29b4426841b1096 0x20442e38a5a8837 0x177462885168bbb 0x106c098837b0b12)) (q (w 0x2dfa28bc85b0ce2 0x116423b8b471602 0xc841fa45dd894e 0x248642d841b120f) (w 0x11dc4cb854916fd 0x216c49084a708b2 0x248620d8a6d109a 0x273a4d0c0fd05ad))) (q (q (w 0x268c10149219242 0x1ca439186e10ed2 0x10b466a87bc8e53 0x212c4dc88851906) (w 0x134c54d83948ed3 0x1c8c39488f50992 0x35c20985bd0ed2 0x7140f1857b108e)) (q (w 0x212c30f89b90d3a 0x10bc54e40d790a2 0x80c52c8395110a 0x1b8449b88f5133a) (w 0x35c3bc87730eee 0x211c647863703c6 0x26e428b88530af6 0x2144253884b0c3e)))) (q (q (q (w 0x2114536884d1242 0x23d41148a2081af 0x1e0408586ad126e 0x19c406b42298dca) (w 0x11ac269886081af 0x1c9c4d844139442 0x132629b857b0aba 0x215439189370825)) (q (w 0xecc30f869d0396 0x104e0f184c9075a 0xd343b789d30fed 0x20442cf85b10a82) (w 0x18145128a6289a7 0x134c32a86590bc2 0x1ef40d2828106ea 0x104c4428c83085a))) (q (q (w 0x26e430f84c90752 0x6d4647884b03c6 0x19c4422837b0bba 0x2484428853701ae) (w 0x4c428b88530af6 0x29b442686270836 0x317c53140d790b6 0x1fda209c13b1462)) (q (w 0xae416b81a30a32 0x10f40d7441b82f2 0x1ef41388202835f 0x1f6c35881a7055a) (w 0x114406c89f10212 0xfb42d7822904d2 0x26e442a884714c6 0x5e409d861f0a7e)))))) (q (q (q (q (q (w 0x216c23381250826 0x8a428385288453 0x323c422813b035e 0x49425484130836) (w 0x35c427885b08ce 0x1fdc4d0895c8453 0xeb420d8c8f0452 0x26e42b984c90752)) (q (w 0x494254853f0826 0x216c06b884f08ce 0x9a628485288453 0x2efc19585cd02fd) (w 0x1abc4d2825c8657 0xd9c0018713078a 0x1ef42048271074e 0xbc419581a7028a))) (q (q (w 0x16bc329865b0c86 0xcfc294850714c6 0x323c42282690fee 0x5e40d7822903c6) (w 0x494254813b0826 0x14fc2ab885b08ce 0x1df2092c0d7109e 0x2fb416b80ff01ee)) (q (w 0x12ac42687850462 0x213c092884b0062 0x49629f885b01ae 0x18e2114c17b0a31) (w 0x189c25482318b16 0x4944288a7704d3 0x14ca092c0d7109e 0x12a4363432b834e)))) (q (q (q (w 0x214c018884d0827 0x216c06b884f024a 0x14cc28181ae81af 0x29a406b41258a5a) (w 0x5ec07181088837 0xccc0d786470fee 0x1cc43de43338c4e 0x5e40bd81890fee)) (q (w 0xcce19980d90212 0x2772269c1a90249 0x1fdc3638853068a 0x1aac48081250346) (w 0x323c26987db0666 0x323a092c4a90836 0x214c092884d03f2 0xcce48f8770824b))) (q (q (w 0x106e31780fd0941 0x134e2ed82770b99 0xdd228bc66901ad 0x2fc28846599286) (w 0x1c9e14687828e27 0x27dc07381e10e09 0x134c2f247298bee 0x145e28b885889a7)) (q (w 0xdbc2b380511365 0x1cc631285870a76 0x15942b380511331 0x1ad45478c8e80a3) (w 0x260c42588f30eaa 0x216409286250b12 0x323a3b4c517109e 0x1da642c876901d6))))) (q (q (q (q (w 0x5323becc8f10b1 0x4923c0c1191286 0x216428b884f0826 0x215605f81b2908f) (w 0x21344288c2d0ef9 0x16244c1884b108e 0x213c42c81250c4a 0x2784547477d8a2e)) (q (w 0x2472428c7db140a 0x53a442ca8f13c2 0x171c2e7894311b2 0x214442a87310a5e) (w 0x1df429d8c8f05a6 0x68c2c489831096 0x1da427584ff0fee 0x4943128847109a))) (q (q (w 0x35c3248517109e 0x2da2092c81110b2 0x11e228bc277135e 0x18ac5074769816e) (w 0x211e2d588e08efb 0x18bc251485199b2 0x10a404d485581fa 0x3f40cd81708137)) (q (w 0x4960928a6891b3 0x189c25384590931 0xf9c2818bdc923f 0x257633788589243) (w 0x9d40cf80910039 0x67e1ef87e0803b 0x2eca13ac66d10b1 0x16143be47e18502)))) (q (q (q (w 0x26660d785288efb 0x1fa4d0c1991389 0xf045bd407f8476 0x23a614088e88477) (w 0x49606b86310249 0xe0a4a3c0cb128d 0x247c14c837f016e 0x9d60928274923f)) (q (w 0x2162113c2270a8d 0x269609289a3983e 0x5ec4e2c6b30215 0x3440058a610fee) (w 0x4c41ef8811005a 0x165c4d289451682 0xf7c258881f0b06 0x49442c83e308b2))) (q (q (w 0x100c5bf8a88805b 0x49442c89a51682 0x21643b8802d0fb6 0x299c4c0402d824a) (w 0x2ac40bc81810f7a 0x10407d80470fee 0x3641f18583128e 0x1164258881f02c2)) (q (w 0xf8c1ef812510b2 0x307c4a2802d016e 0x166a016c12510b2 0x141c53140478016) (w 0x213c4cc859b8a06 0x4c451f802d04ea 0x216a408c275109e 0x119c3338999027a)))))))) (q (q (q (q (q (q (w 0x213c2cd88110fb6 0x49442c802d04ea 0x129c25289a2805b 0x247c15d402d805a) (w 0x4f622c84a7168e 0xa601484050745 0x5b213ac40d0f39 0xa6c08c82cd0abe)) (q (w 0x1ef603e87bc8f3b 0x1022408c50515e5 0x1a0a035c39d00d6 0x13921cec0db01c2) (w 0x1a2a1ebc4e907ae 0x98416644e58596 0x13a631681ef1452 0x2c29d8b650f29))) (q (q (w 0x310c2a8468b88c2 0x1429d84c3055e 0xabe230845d0c0a 0xabc163868b0acd) (w 0x281a157c53b0c5a 0x159c166842101ee 0x183c174800b0f2a 0x18b429d8295055e)) (q (w 0x11861598bac81ef 0x144407b84e5018e 0x3de29d862d055e 0x14ec0f78b130439) (w 0x2f52157c0f70022 0x2dc274821d0566 0x14ec07b8011052a 0x153c11e82b6816f)))) (q (q (q (w 0x310444344e583a6 0x2dc2728c728d17 0x18b400880f7055e 0x23ba05bc2950a76) (w 0x119452e40f78692 0x16b41f382b7043a 0x7542a78a07175a 0x199c34542af8006)) (q (w 0xc4c66486568d17 0x7cc3ca804f09d2 0x14ec5c782950c5a 0x1cdc0c7875c903f) (w 0x254a40fc0b7103e 0x199c452484f8372 0x22224a2c759123f 0xb3c34549478cde))) (q (q (w 0x213e42788408d17 0x28a42e58a070f29 0x2eb415b831303de 0x14ec40f800303aa) (w 0x213c07b881f852a 0xe0a07bc2cf0d16 0x28a40dd81f3055e 0x14ec31685670aca)) (q (w 0x1392157c0b7052a 0xa5429d81d3175a 0x15342e7852889cb 0x119425f83e30746) (w 0x12bc07b82e90c1e 0x1e5402782d1059a 0xa5429d862d03e6 0x247a345c2af016e))))) (q (q (q (q (w 0x1a2c4c0c75905a2 0x139410e881f016e 0x2425f85288d17 0xb942e285cf0c1e) (w 0xe7c15b80f7095e 0x15442a78bad05a2 0x18b410e868b03aa 0x139415782950a76)) (q (w 0x1e540278a0681ef 0x3dc0f785cb09d2 0x3de15782950a76 0x213c16886671079) (w 0x3a07bc0f7055f 0x183c22d8cd9143a 0x281c02782cd05d2 0x2c4c10e82950ac6))) (q (q (w 0x3dc4aa853b15b6 0x2512027c5c50c5a 0xe02172c1f303aa 0xb9225fc551058a) (w 0x7cc25f85a905a2 0x14ec05b804f0ad6 0x153431680f712aa 0x15ac0f984bf157e)) (q (w 0x255405b853b009e 0x12fa027c62d01ee 0x15940f9838303aa 0x255405b853b0ace) (w 0x1d9207bc62d01ee 0x13c07b41f38cd2 0x74c6648980809f 0x183c05b84bf03aa)))) (q (q (q (w 0x14ec14a804f08b2 0x82207bc2af0c5a 0x22104c62d0782 0xabe1c0839f0b8a) (w 0x15340ea85a91301 0x8744b782af0aa2 0x159448581ef09ca 0x2dc14a862d0ad6)) (q (w 0x14ec027820901ee 0x244b78cc6855f 0xe0c0ea8551073e 0x2dc14a862d09ca) (w 0xeec29d820901ee 0x2d1205bc04f055e 0x2dc00381b9037e 0x14ec027820901ee))) (q (q (w 0xe7c208404f8b0a 0xada05bc1d50012 0x3e207bc1d3064a 0x60c3ea40f98c5a) (w 0x22dc0c788c48373 0x1aa4228846e837f 0x142420d41d38e3a 0xb960d08cba855f)) (q (w 0x1c62208c61f15a1 0x117c4f1441b8b0a 0x13962558476897f 0x28aa274c62f1599) (w 0x187c1ca45518afa 0x7fe21f81fe872b 0x105225ec61d0979 0xd4446c44158af6)))))) (q (q (q (q (q (w 0x1a2e0cc8a548ac7 0x261a26cc57b09b1 0xd943d846a98aea 0x1afe13886be86cb) (w 0x2ac20e7c621039d 0x185433147198c2e 0x1ec630a8ab08e3b 0x294a379c90b0de5)) (q (w 0x15dc472417d82fa 0x213e2bb886a903f 0x1cac196823502a5 0x250c08f84e6846b) (w 0x2de429744e78c8a 0x1442ef48d98a2a 0x242e52087b68bbf 0x207a4c0c50515ed))) (q (q (w 0x10f4561481f8cce 0x63c45749878886 0x16cc2044999917a 0x443d49a380ee) (w 0xa9a4e7c88710f2 0x29124e9c61d060e 0x177a4f0c5a914d6 0x14ec31581d5036e)) (q (w 0x6de2c288e10fae 0x2bf2139c44904e5 0x28cc0ff45df888a 0x22fa4f1c1a70a66) (w 0x27c60d3818f1466 0x14cc2efc43f0bbd 0x238a4f8c1a713e2 0x27c425489f78cde)))) (q (q (q (w 0x22024f8c18f117e 0x27c64f88a0f836a 0x27c457e85070a5d 0x63c45f81a70bbe) (w 0x177c2818cd68bbf 0x278a2efc18f117e 0x177e2ef88b1094a 0x177c4f8c031117d)) (q (w 0x14a40af89d08bbf 0x16bc50ecafd0a0e 0x50c32b865b0c0a 0x28964f884a90276) (w 0x14cc59c844315f9 0x27c4254813b144a 0x52c05d880e944b 0x12a428485251222))) (q (q (w 0x4a41e289d08177 0x100432986050176 0xf7c254813b07fe 0x32140e487108177) (w 0x5e40ce8807067e 0x18e42ef87cd0a66 0xbc44f884a90c4e 0xc9c42983211102)) (q (w 0xffe283881a8297 0x52c05d840195fa 0x28944f884a90276 0x16bc2548a1c8177) (w 0x2ec32b865b0c0a 0x2ee4f884a90276 0x6a40a5c66f1101 0x1c4605d88e3149e))))) (q (q (q (w 0x17ec1ef812904b1 0xc840a541298c0a 0x100405d88e30e22 0x214a0a5c9f10276) (w 0x185430b88b10a56 0x96605d88e313e2 0x10062218c2315f9 0x1ab2388c9f11152)) (q (w 0x30c4542838f093a 0x2a0c4298b0d11aa 0x22c429784010c82 0x238c0a589f1094a) (w 0x52e2ef87cd0176 0x38c55882ab1861 0x2204052832110d6 0x1c4440381810296))) (q (w 0x2ec47182590a5e 0x27da0a5c5df0f9a 0x9660d488810176 0x283a200c2f1129d) (w 0x141c2818afd0cde 0x2ec47182590296 0xbb93e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,12544308434414017486853),(13,1950114168552128517),(14,515044718680813029445344657553),(20,14228693133),(22,118211795648564),(24,2072663),(25,125356473065558),(26,1491011),(29,103374078517964625997496327),(30,15237325877750203006983),(35,98966516703367),(38,74357498236005667501949079),(39,127008962437301),(40,74357719601440902302056625),(41,59847953106111429574983815),(43,139101174349986),(44,116560313417877),(49,2150158270771006118234128973406212),(51,139103590424733),(53,8707822583874506072197),(62,153933574225937),(63,918838238302544004),(68,463926291654434864),(69,37056449636267300702109819199862964360),(77,131402243891334),(82,139103321989303),(84,62870046294216368882516103),(90,15237379927543069720595),(91,76473007717344430653874309),(93,1139537164662710374),(94,1117018066275606614),(95,117661972979867),(96,968373436358566035),(105,1071984270166769830),(107,136901278269492),(118,1396163717401862163),(119,1139516819469754525),(120,51509734987502575441508606129532452868),(121,9150409306713055330424),(122,9150553421901131186296),(123,9335083925129450070164),(124,8523251546600273862791),(134,8301904127413720400020),(135,389300641935207681905832873525591345864708),(138,10404391531424638009371),(142,9076770979996205637767),(146,16711581748),(147,9335065933273679994964),(148,9261301474976778084557),(149,9076798002144061571207),(150,9335034403677772824780),(151,65893393982529255817584773),(154,14905446623357811671084),(157,1139534415481471191),(158,1121518367436087458),(164,66195625320336024197562508),(173,1076490618170753184),(175,1035947775090065607),(176,8302003224199252115602),(177,4464634540572782362655),(178,8227964015537009361036),(179,1531287651356467285),(190,47189744013587044282383003897085272081),(191,1139541561568633005),(195,1062977070777794597),(199,16979255381),(207,123160269267102),(215,1013429776953016372),(216,59487516888390889538912365582802534423),(217,5111776354931606614421562975297691),(218,139101979811997),(219,589330793846625478553500041397),(220,711654507393851420),(223,1139547059529613432),(230,881448370804924729788666847237),(231,13135468946347813937157),(232,262474118076966323544475885574),(233,6896828913090020444258576336715842),(235,98967590576260),(236,125355869642884),(243,108210298305266000844955695),(244,16644489269),(245,89471357805428340108328966),(249,1008886589873487997),(250,100067236438150),(251,126455515504774),(252,6912925751),(253,391859900516810783),(254,30831298194880434066735108),(255,8302016736099591921748),(256,1139547607808778337),(259,869283249305419806),(260,8560329705974398378119),(261,1035913683048079393),(262,1139547611500150997),(264,1135012671898681500),(265,170976138731542),(267,16980074677),(268,1121523314164293729),(270,102266259734690),(274,4575283464424686755886),(275,881448370804924729786653712429),(276,30239120154653),(278,126034501461787381667758092),(279,127558785278117),(280,136905708314840),(281,123709958062285),(282,76169410996184595848994964),(285,8523368657784918950023),(290,1333122671084740655),(291,55531914567733),(292,13208364209916567371863),(293,6003850765039109418190511309635588),(294,40878324964733532166222064296324644998),(295,47832447049757),(296,126941269622481847775969294),(297,3468379732013882802207),(298,1026939476592181452),(302,1130522268155822230),(308,136904567431383),(313,8301823051074750234764),(314,108211478896886720404004943),(317,136347495702615),(328,1139547607808778304),(329,89471284018450945624293380),(332,1121518367436087431),(334,959367336615452819),(335,100067639189659),(337,169328817643556),(338,57179973926944),(341,16980418748),(342,3481897),(343,1013428127954034847),(346,9335101965918990434517),(349,136903627808916),(354,8560320698775009263749),(364,837766849014022289),(368,864796144500588702),(369,7932987261437885997188),(370,8301967182756440096913),(371,549703412597448901392638066830),(373,103915929772164),(374,232751467765222564116929134614),(377,14905446628856040955950),(381,107598678058758090038738980),(384,96716463925149484414402589),(385,16643448885),(389,869298644079460514),(391,76473265890690621108625570),(392,851279847053607069),(393,1139514621721690274),(394,1139514621251829917),(395,8560320698774472663204),(405,1013428677374091409),(406,623979814880775734392358338700),(407,76171514150221969146683555),(408,1135011022027219100),(409,117659824758836),(412,9187509997279993299076),(420,16913006713),(422,869299742987010207),(428,1842008532686258180),(429,136352327770232),(432,7181353014),(434,14648255077280829849604),(436,1013428127618302111),(439,1121527164602982598),(441,76473265926722716393808029),(443,80273342496835),(445,1139514613868953628),(446,1139529467276329148),(447,1121518367436087446),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,468418346409525270),(458,13134568226422474448981),(460,11953940565911451246596),(462,1787965338030366724),(465,116561924366468),(466,125358017388676),(467,125358554259588),(474,3468379732013882802198),(476,12027736550504854511622),(478,74357129229057803783684231),(479,188022327394323),(481,463926292795269158),(482,126457663250566),(483,851282595832676493),(485,108210962388052657274740804),(486,51512574883901990418802218112551149618),(490,7059110475257423684873332975697936),(491,12839492374438441811996),(492,14942295089804420415504),(493,1783483730447704081),(494,15053020595190753755202),(496,923326993851793540),(498,932334193106534532),(500,986377388634980484),(501,119860593524899),(506,1139547610292060348),(507,869299194304913553),(508,37480722217145821701881900),(509,15385147562957692182545),(511,123709555400911),(512,16980222013),(520,1603340298196131925),(521,136904701649111),(522,180326819881028),(525,1108012517295775942),(526,1032518464258596021014119489604),(539,810733704968315012),(549,170427993604127),(560,8560320698774942294165),(561,468400752075997206),(562,981902380739747986),(564,7859209291242790887558),(565,186923151433796),(568,522465389222207524),(569,123709555335327),(570,47833118335007),(573,1121514519011033236),(577,1062963875161890992),(582,7932955736241568268438),(584,138550679707702),(586,626434234164558816624396238901),(587,3514711),(589,999917878962077846),(592,9076811516241478590614),(600,8449590689239293116622),(602,55529699713053),(604,16980418779),(605,1062977070844739758),(606,1387177408264028205),(607,9076811514592278274183),(609,5071174397523272421231499501068471),(612,463926291654541350),(613,544992736294731798),(617,8707908164362255843521),(620,162734633574436),(626,1121520016569286852),(627,66195809909387146512580765),(628,7932955736241568268447),(630,262472608284849956897687650308),(632,9335174024613211054177),(633,16980582629),(636,188022595969055),(648,1108009767241474203),(651,1139536612759576738),(652,30239120162847),(653,74357498236005667501949062),(654,436896998315434006),(655,71636529581036133147615374),(661,1013428127954018461),(668,25233924197),(670,1013431976445862045),(674,65894242622850078675615876),(677,139102516584605),(680,1477247205009694790),(687,113260906021007),(688,138552692973652),(689,67103315957858958371430554),(692,118761551470739),(694,125355265302633),(700,206716307144807),(703,609133602681357510002217107588),(714,136901479456832),(715,235303609466984),(716,1860043276791988246),(717,8302039254097393516596),(718,262463237744594295481530769412),(720,13134644787616005505101),(722,32947139744644019507281964),(723,18791194655),(731,12886237309),(733,1135037413527748780),(737,626465669999405451822467039316),(742,131407076245678),(748,864771401797632121),(750,76473745596112929493098653),(755,37782916805584029322084412),(758,1878140139814559797),(764,1139541561568526509),(768,9113547359708362563741),(771,1139528367697477686),(797,139101979844796),(803,8302007728900270465183),(808,12886392885),(812,58337681351883070110957725),(814,9076811516241478590662),(815,106115355779234),(817,66528238960672),(829,71939646596699983966560288),(830,477434892654141493),(831,1135044007576961088),(832,1769950938648330244),(833,1787965337157812228),(834,31434469665966105446055953),(835,1914067227443822597),(836,1823994134176776196),(837,549700692145365843257385468049),(838,609136020532996765652402487430),(839,13134550210374361849861),(840,1751958533056086060),(841,9335065931620386021460),(842,3514653),(843,2515281263158786803703400460992540),(844,3547445),(845,262472305868950137102397882384),(846,4280108551392136192036),(847,1121523316177797284),(848,3219725),(849,139100369043618),(850,3481873),(851,56628540080159),(852,463926291520200754),(855,3449113),(857,3514649),(858,3547417),(859,3318043),(860,3416349),(861,4683326650489069047411050351887272877389692945),(862,262470492037476332793191841836),(863,57178967015441),(864,3383583),(865,1040457422433992870),(866,1139542112867885218),(867,16711999704),(868,6287809440369762425722977250328582),(872,9334903781686459678748),(873,119688268305299409180672066),(877,139101979713693),(878,130857454641328),(880,3547433),(881,11363757363134139375652),(882,14942340130748496445506),(883,1783483730447679532),(884,1819512527466643500),(885,1842030525603495980),(886,9187491976835109216406),(887,9224493560170953719986),(888,32038895664264827462058000),(889,9335160514364218851516),(890,15938536382617843548210),(891,32988905898016),(893,292764214899245087),(894,37783433354946639397535773),(897,262474420603587145679784525828),(898,1265541735216627734),(902,3547447),(903,1387247788820561973),(905,9076816015442857910427),(907,139104060186785),(908,544992733073506326),(909,3252549),(910,66527433498656),(911,123159530963028),(914,3481929),(915,262463237633895815540916764676),(916,45633423802375),(917,12080947341),(918,3318109),(919,14610298737421724516418),(920,75264413961647174977241248),(921,80273342496875),(922,1026900988382969956),(923,954843394345042004),(924,125358352932996),(926,864771401797632064),(929,15436906723),(930,37783433354946641343717405),(932,3514709),(934,2433056),(937,1013431976446140573),(939,102770058384061024948420661),(940,1134987379439861884),(942,963850593599782998),(943,819735405523927094),(945,1035908187637710950),(946,1008886589873487968),(948,972894631594483859),(949,138553499222100),(952,138550545686580),(954,180333933559878),(957,1013426478418272388),(958,127008962699471),(959,138551350796352),(960,477901378866420378787139264660),(961,262463237744594294381683556356),(962,76472970819351584565633204),(963,657604719426961424),(964,35737684967453),(965,139102919524565),(966,169328347815965),(967,15385052987364913676341),(968,6247269392052798159050050571173894),(969,1117012568181407864),(970,8560329705973257527462),(971,88518807158888),(974,40877939517238254298639882952757133456),(975,544999333565956134),(978,74357719601440902302056622),(979,125358553636981),(980,3416445),(981,107606942294677604379828306),(982,3407904),(983,3383679),(984,544992735220989974),(986,1139536064547561660),(987,4612068869479248314397),(988,86871082803233),(989,1026920778719633462),(990,10330987408378602692630),(993,2293911),(999,4280027476152476385285),(1003,129757876101284),(1004,139104999710881),(1008,869299194304897169),(1009,138553766912117),(1015,139102583947348),(1022,1139548710005153988),(1028,117660630065238),(1032,76170628674970787597508732),(1033,1139538264174731440),(1035,1878047778421571637),(1038,196266852524068),(1039,138553901129833),(1040,180326685646928),(1042,15385052987366054699085),(1044,544999333565800465),(1046,7564052382712339865754),(1047,170427993702431),(1048,58337607564905675761123487),(1050,1603338098971279413),(1051,105563720646689),(1052,544999333565816861),(1053,1121512867729432660),(1055,4464580486932766097461),(1059,127008962617540),(1060,591766774650192435390859231254),(1063,1035927977974374454),(1064,8523427206229543993549),(1066,8191322758108935544991),(1067,55531511914528),(1071,981901280825409620),(1072,32039670540121858879045636),(1079,126457663250575),(1083,188023401308247),(1090,522468140149022775),(1093,8302034746094149075048),(1094,50583239688224),(1096,53332018757661),(1098,1860038328989442086),(1099,16980123821),(1100,1787965339640979460),(1101,549710667369995814319500083332),(1102,186923755413557),(1103,88518807060533),(1104,56631627276341),(1106,1116972980930379896),(1108,1139531116677685405),(1114,74357461319992923332534415),(1121,981902380337037398),(1127,1008926177124515936),(1132,8302034746648736022556),(1136,129757876101316),(1140,1071986468787331217),(1142,1878056575655444533),(1144,1540287703718486098),(1145,1540282755446382614),(1146,3416421),(1147,423386198426517526),(1148,8523404687681584226503),(1149,1387155418501275701),(1150,3383639),(1151,262470492037476332793527459884),(1152,3383607),(1153,279253416017133590),(1154,247727118711250966),(1155,9335174023512558411933),(1156,139103590424681),(1157,4612172453921891459101),(1158,153935990202390),(1159,1400676115739500597),(1161,47834460315677),(1162,423386199231823894),(1163,1540282755446104086),(1164,1139540462594072724),(1165,2293921),(1166,1531287651155107925),(1167,1116972980930379901),(1168,9187514500331408646357),(1169,1067469668241670228),(1170,16980566252),(1171,9297884160865784561694),(1172,13208364209916567396422),(1173,56630687973398),(1174,9150310206077084893214),(1175,274854729019115366590001463342),(1176,10939760727),(1177,138003005079700),(1178,13135613061535890055204),(1179,3416405),(1180,9298230997419579277484),(1181,4280081524847844958278),(1182,1387155418165714980),(1183,138555109081185),(1184,139104999710901),(1185,869298643609600157),(1186,1135043455338201220),(1187,138551351017593),(1188,139104999612573),(1189,170428463505427),(1190,3416373),(1191,16980222140),(1192,55531041906741),(1193,139103724937380),(1194,1108013067185864867),(1195,486445391383289909),(1196,3136315825087020679204),(1197,69219231389185426411004063),(1198,136351521972276),(1199,3383655),(1200,3800484181234002878517),(1201,12886237305),(1202,1116998822607650870),(1203,123158188204128),(1204,136904701681880),(1205,1396151622304153638),(1206,163281503690788),(1207,9076816018191838306482),(1208,68010047279112320812572822),(1209,139103590449315),(1210,1531287651155091475),(1211,126457864577158),(1212,886458763938104537795170590758),(1213,2793801),(1214,9224371956382669463709),(1215,1396149973036736550),(1216,1013430326641549469),(1217,1121531562716569813),(1218,107598678076773038304157764),(1219,1026944424730042468),(1220,1116972980930379873),(1221,1531287651624853572),(1222,12544222866021097578525),(1223,186922681524277),(1224,1026926273861558336),(1225,20871118870),(1226,130857454665901),(1227,136904768676053),(1228,1139536064413335652),(1229,162734499340326),(1230,3514697),(1231,62870636653085369849487502),(1232,549710363957796167558068674705),(1233,936861435589664925),(1234,15033860148),(1235,238051045842994),(1236,238051045859381),(1237,869298093920936096),(1238,1387172460461703173),(1239,1139516821281816738),(1240,180326685524036),(1241,1013427577258508422),(1242,67102393593621030745907350),(1243,1121521664493649974),(1244,1026919676791791668),(1245,1026920776303419446),(1246,7084401004151520624668),(1247,7932969247040450379935),(1248,2531609),(1249,2531360),(1250,3514400),(1251,102770058384057175516815396),(1252,1333132017067810864),(1253,1387155418031472676),(1254,30240126795807),(1255,1117010369560707136),(1256,9187491980683735875782),(1257,1387177408264028189),(1258,1481748054784229444),(1259,53330005368863),(1260,9297978721614351212598),(1261,1139538264443338925),(1262,1396172513494884383),(1263,7674624745369370738828),(1264,1139536612960993444),(1265,8302007728896847519828),(1266,105563586043937),(1267,1265559329550417942),(1268,188023401275423),(1269,136347495620673),(1270,138551351017569),(1271,1950105371452784676),(1273,4280059003001081430038),(1274,136352327729239),(1276,136347764326487),(1277,1121513960731312182),(1278,100066162040855),(1279,9334921792243591536797),(1280,123709555220625),(1281,124825649627337670324174870),(1282,1531292598621872157),(1283,117661570228358),(1284,5132058754258650952861813956640918),(1285,1531292598487629853),(1286,9187550532977523581025),(1288,563003284097769508),(1289,18791194631),(1290,1121523316177813670),(1291,8523409190731657134287),(1292,9076811514592278274246),(1293,9150553435095270719608),(1295,9335178503470605254818),(1296,186923755413586),(1297,12544812896396356763712),(1299,33551491928950896100589612),(1302,8560329707622524969126),(1303,8302007728900270194847),(1304,1013428677844263072),(1305,1013430327178879136),(1306,123709554950225),(1307,1387177408263913501),(1308,1022612829947960112727198457911),(1309,162735841476644),(1310,2924576),(1313,138552693170293),(1314,139105000005820),(1315,138552827387990),(1316,138552693170260),(1317,138550679904310),(1318,9076843046387410083975),(1319,9335065929974206136480),(1320,1387175209710575669),(1323,32038895664264827462000656),(1325,139099899183261),(1327,6936718953624775065733),(1330,1031443076219510932),(1333,1130533264211607716),(1335,735403486688466248008510922790),(1336,1135032458745126981),(1337,9335079445719279706260),(1338,35737819201567),(1340,35062243352573865502171165),(1341,7563953288127307718796),(1342,108313439338637),(1343,13208337187768711561271),(1344,13208337187768912887863),(1345,139102919237789),(1346,18791014417),(1347,972894631594729629),(1348,105565196853300),(1350,981897982156210240),(1351,18791194679),(1352,16980475965),(1353,1396149973036711967),(1354,68916630976868551216070813),(1355,1396180210076278806),(1357,37480722203628425615786028),(1359,981897982156128310),(1360,206716307046453),(1363,1139542110049312935),(1366,869298644079050780),(1368,544999333565825046),(1370,107598678076773038438522948),(1372,16980590701),(1374,1139514071965794452),(1375,108312969494662),(1377,1026940575633997924),(1378,233653200617510),(1379,154488363417638),(1380,57177826164768),(1381,8302003224201131196575),(1383,16980025517),(1385,1040449725315408017),(1386,269902968788186869195566759980),(1387,1860038328989499447),(1389,1044962122311065775),(1390,2941209),(1391,1013431976446140575),(1393,13208337187768711561223),(1394,12544348983853698424900),(1395,16644571233),(1396,7674633752569565028492),(1398,74357719596934553157623974),(1400,1477237859160735749),(1401,1135026966690889852),(1402,105565330874422),(1404,117660629868630),(1405,1396151622304153631),(1406,1035947774888738918),(1407,963857187447693335),(1408,130307430326404),(1410,7674638256168252850309),(1412,138555311210687),(1413,549707643026093256057979797638),(1414,16980590821),(1415,107603142224867673168977988),(1416,138552827191382),(1417,1044961022799421613),(1418,138553900974177),(1419,8523220018653901873302),(1420,1121526065091354820),(1421,9076770979996407218326),(1424,1121527164602982497),(1425,37480722203628425615786021),(1426,6936846556150277352341345514569732),(1428,16980476083),(1431,123709488275604),(1432,881516070945989070249781796932),(1433,1540278906820018231),(1434,153933708501014),(1435,138553498476640),(1436,123709555335328),(1437,3088695),(1438,123709957972128),(1439,1878060425221546037),(1440,123709488275652),(1443,118761551708293),(1444,136904768684247),(1449,544994935519879221),(1450,16980271292),(1451,1387172460931538997),(1452,9076798001593970114583),(1455,118761551274131),(1456,1387212596864000050),(1457,18790719505),(1459,74357461301979076927676551),(1461,123709957603473),(1462,206716307046485),(1464,1013428677843878047),(1465,123709554950289),(1467,626468995062089370050976153762),(1468,869283245211238428),(1470,124808865546388),(1471,139104060186781),(1472,36876517584269137930526770),(1474,139104999710877),(1477,25233924149),(1478,20737630324),(1481,170427993727007),(1482,136904768757975),(1483,139104127328388),(1484,1013431975909269661),(1487,1139538264443338916),(1488,9076770979996205965462),(1490,74961702787801061480702072),(1493,12214345781),(1494,8560320698774942154901),(1500,169331569106994),(1501,423386199433150495),(1503,864795044384989340),(1504,32039855016569794759639046),(1505,959382182505652357),(1506,1022421581635739802),(1507,1396163717401862197),(1508,188022327492639),(1510,116561924366485),(1511,9076870068535266394151),(1512,1333122671084740656),(1513,9076870068535266394247),(1515,18790735889),(1516,153933708443665),(1517,3547158),(1518,9187514498681872752846),(1519,1603338098971418677),(1521,8707908163813707776172),(1523,100067236438167),(1524,549705528586604144961552375943),(1525,9187491977934352736390),(1526,123709488275589),(1527,107598678058756990325727277),(1528,846764701413228677),(1529,262474420603564631530274086916),(1530,1531292599561445461),(1533,13134604257418516668452),(1534,1387164214594281522),(1536,487301963811353673864000347708434151735300),(1537,1333122671084838957),(1540,1842020080779714564),(1542,6247269392052798159050050571116550),(1544,8301899612812734611484),(1545,7121262956101197283358),(1547,860288145685758111),(1548,11400610314489818816548),(1549,869299743725289634),(1550,6247269392052798159050050571051014),(1551,123157382897716),(1553,123709957988512),(1554,1013430327178428575),(1555,7121298999747663904928),(1557,9076843046387410395302),(1558,55531176370231),(1559,9150598490336890331256),(1561,9150598493085333971064),(1562,123708950970527),(1563,1067476821644779680),(1566,2531350),(1567,2547734),(1568,136354475212865),(1570,123157517148214),(1571,2809878),(1574,41210571074357361143712565876545994872),(1575,74962182511230070920511590),(1576,16980402364),(1578,881451091183166767883663155268),(1579,74959267587872811111186552),(1581,2535563671855448907461402672087084),(1583,123709555318944),(1584,74961702855361653028151416),(1585,9150598489234090483832),(1587,15033958525),(1588,138553498501185),(1589,549703714459914880380212297878),(1590,170427993727023),(1592,74961702814827057358561400),(1594,1121512868400496694),(1595,139102919336093),(1596,1387199400644091954),(1597,123709957595281),(1598,1139467887107809312),(1600,139104932896821),(1603,1121524412534521910),(1604,1044962121103048879),(1605,609138741206458775317889073286),(1607,136902150111284),(1608,76471679389625041353441425),(1610,51682885673015),(1611,5839167519),(1612,9150598488138068525151),(1614,477429394961784885),(1615,30239925518358),(1616,30240126844950),(1619,1139547607807819828),(1620,3375126),(1622,7121262956101197553687),(1625,8191210140077751648279),(1626,16980418747),(1628,1878067572315562037),(1631,8707908163813708005556),(1632,1008892084880941089),(1633,8707908163813707776177),(1642,1071984268623224977),(1643,123709957578897),(1644,1031444175731146949),(1645,1139537711600033949),(1649,247725469846470678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676425 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23720a5c0ff0919 0x2cca12cc1c904d2 0xf3647e8a39079a 0x2f4224ec6ed1019) (w 0x1b1c47245df8b02 0x2b5c3558a8e8e23 0x203e275833b0f9b 0xb9a40dc1f90e21)) (q (w 0x13450a808d03e2 0x6441d487d30a36 0x125c0848b3302f2 0x3ac1af82b90d66) (w 0xb9e2c3853b0c4a 0x424615817917d1 0x2ccc50387550d6a 0x28542b383a90842))) (q (q (w 0xb9c38582c303b6 0xae4240853b0b0e 0x1894075833b06be 0x2372173c475101a) (w 0x113c47282e7185a 0x206c25588b903f2 0x17d44ac42e7901e 0x38c24e4475848e)) (q (w 0x2484579449d81b2 0x12ac3638c5f1462 0x1d5417388c68eab 0x23940f189028eab) (w 0x231c22c849d0d8e 0x5e4255833b05ce 0x364481449d8eaa 0x28bc28481790936)))) (q (q (q (w 0x29d421683a9101a 0x29c40f183d30992 0x9a4472857111ba 0xcec25486c7172a) (w 0x127445c82e7118e 0x74e0e983b8893b 0x231a1dcc99d0939 0x203224ec2e70826)) (q (w 0x277416182bd0362 0x127447281e30af6 0xcec1dc870b0eee 0x6c617388c70952) (w 0x38c406892716e1 0x116425842e78a2a 0xab412c84d88773 0xa1c17382c10e12))) (q (q (w 0x231c25482d510b6 0x78c0d8888903f2 0xb9e16a80d684b3 0xf3224ec2590e21) (w 0x30fc35585870a76 0xa1c4a8810711ba 0xb9c22780eb0c4a 0x12a425588c71172)) (q (w 0x222412c88e5093a 0xb4406b41b18362 0x24aa06bc1b110e6 0x103c5e04259889e) (w 0x11bc47883d102ce 0x1ac449b88fd0e4a 0x15ec22786ad0d56 0x275420a4167875e))))) (q (q (q (q (w 0x13f45e043cd889e 0x247447884b7081f 0x1c8c390893711fa 0xf5448e449d889e) (w 0x113c242874f126e 0x103a1eac3af0c46 0xf441ea840f89ee 0x37c1d7857b093a)) (q (w 0xf341c5825901d2 0x2224542818b0c46 0x302439f875b05a6 0x59c08583cd0722) (w 0x239412c80df01d2 0x21cc28a88a711d6 0x188c25488c70362 0x32fa0b3c4ab1172))) (q (q (w 0x11244c08af30b56 0x59c29d85870542 0xb2c34543d581ae 0x18a42e289950ace) (w 0x20341ea843f0a16 0x62c0c187d30fe6 0x6c443988410322 0x35c0b3853b0b0e)) (q (w 0x10fe33f887287ab 0x67437784c5025d 0x54411a80bf0a22 0xa143f982f10056) (w 0xaa43c482a303ae 0x2c640e0872b0472 0x24dc23783890d3e 0xf5408586ad129a)))) (q (q (q (w 0x59c29d843f06be 0x113c0d888730c52 0x188c15084a9118e 0x4be25588b901ae) (w 0x237453881c908e9 0x22e422780d7025e 0x35e25484ab118e 0x91c3a585f513dd)) (q (w 0x24d2097c1c9113a 0x20420b3c93711ea 0x14b459c880d088a 0x5e40c187d30a66) (w 0x216c0e48ac90d7e 0x19fc46e858105a2 0x8d60d8887301ae 0x1f4c3f981a716e5))) (q (q (w 0x8d442d8271096a 0x35c33f88dd05a2 0x35c11881b110e6 0x35e0d888730c52) (w 0x1f4a0d8c3451019 0x447742358326 0x31a41eac0d7048f 0xf5427788d288eb)) (q (w 0xb4c43943d5992a 0x11d4444824707aa 0x121c2f48632848f 0x9921eac8fd0f42) (w 0x16140f880d30096 0x11442298bc08097 0x21820f8c46b08da 0x17cc394840d0d1e)))))) (q (q (q (q (q (w 0x1c9451088211362 0x1ac426f893711ea 0x62c085888d0d5a 0x14a23ac38f0b02) (w 0x76c06c87c70752 0x2a144d88a4d1002 0x1d7457d896b057e 0x30c38686b50e4a)) (q (w 0x2af43a587470192 0x17d42f981c11442 0xe542a08547117e 0x31441c7861f0b02) (w 0x1f9c193865b0b3e 0x4bc42688c108ea 0x114434b40538676 0x11ac510840d07e2))) (q (q (w 0x26743a488211362 0x219423a80530eda 0x18dc168863510f6 0x230444788c705aa) (w 0x4bc4268515071e 0x14e23384af095a 0x10341f8c4dd0d35 0x20844d8846b17ea)) (q (w 0x1ad44ce8749150a 0x12161c7876f0eda 0x11ac51085f318a9 0xe3c30f8581093b) (w 0x223c4608515090a 0xfc626683f0896f 0x16841f983630bcd 0x19400d4363871e)))) (q (q (q (w 0x10ec39d86a10d02 0x219406e83f106c6 0x62c01c840d05a2 0x2a1460188211362) (w 0x1b84392810b020e 0x16043a587470d6a 0x4bc42684af071e 0x12b428a8053090a)) (q (w 0x12dc44788c108ce 0x6e0298467095a 0x12bc00d82d510f5 0x6e233812f109a) (w 0x14e59c8a4f1185 0x2a140bc8b730f8d 0xcc45d801b0216 0x1ad429f812f109a))) (q (q (w 0x103421a869680cb 0x288441089b108a2 0x1ab435889370e4a 0x14541c7810b111a) (w 0x2524320805286c7 0x223c1b1817907e7 0xc9c098801b1182 0xd8e463812f109a)) (q (w 0x1f1c0d3832707e5 0x6c097884d06c6 0x30940294363918e 0x1c740bc817b1002) (w 0x160418d82d5118a 0xcc45d83630fce 0x231c00d812f109a 0xb4446240538a7e))))) (q (q (q (q (w 0x11d43d1886516da 0x1f9c029887b00ca 0x230401988bb06c6 0x4bc42685810a7e) (w 0x1d2c3b7849c80a7 0xe3c2c0861f00ca 0x28d4410406580a6 0xfce16a88c486c7)) (q (w 0xd8c4ce87a116da 0x11ac27087e70352 0x22ec029838f0b02 0x4bc426853f0066) (w 0x6e032887b0036 0x24dc3cd853907e5 0x2134032887b0036 0x101c2dd401b825e))) (q (q (w 0x9fc16c4053847e 0x2fc14f860e80cb 0x8fe2c183d0817f 0x1dc213fc06d13bd) (w 0x4944ae429f814a 0x49414f885885b3 0x216460f82d9108a 0x2a2442c429f824a)) (q (w 0x38c3fb42d9824a 0x14bc0bc81a30f62 0x49442c89a505b2 0x1f6a1b1c29f1086) (w 0x6d42de88e90f7a 0x17c442d86650b5e 0xd140718a930cce 0x13ac284859b0fee)))) (q (q (q (w 0x1c3435a87af06c6 0x212c5b687a30f32 0x210c16c89a5005a 0xccc0928859053e) (w 0xcca016c12510b2 0x269409288590a06 0x1854093885a853f 0x269409288590c22)) (q (w 0x190458689b885b3 0x26940928859024e 0x1e844ce83d30ee2 0x6bc14f82d90c66) (w 0x21644d2802d085a 0x160c42c402d824a 0x41a016c02d024a 0x604558412581ce))) (q (q (w 0x6be211886e824f 0x22ea14fc64505dd 0xc2c01642d98cda 0x277459d85788617) (w 0xbc45c68a508667 0xaac05288650c2e 0x14e44d387a286c7 0x21941438363117a)) (q (w 0x15bc2c64363814a 0x10f461185e3083e 0x26ac61388c304c2 0x16bc2fd864104ee) (w 0xaac62886a3042e 0xc6c413865b1282 0x6e00d88aa842f 0xd8c0168631042d))))))) (q (q (q (q (q (q (w 0x199c43d88bb118e 0x2f210bc66f0cda 0x2f6318831b0556 0x2f401682131725) (w 0x200407181a90fce 0x29443282170346 0x84e0718718817b 0xaac45e8613024d)) (q (w 0x5e4109802d0636 0x200407181ab0f8e 0x29443282170346 0x8b205ec2d9017a) (w 0x2fbc0e2826f00be 0x291a02fc8f50b46 0x85e4048213817a 0x18ca116c31b0059))) (q (q (w 0x1acc48087a1152e 0xb66330826f8d56 0xc6e29d85851625 0x22e21b1c4a51465) (w 0x50457443f389ae 0x5ce048819902e6 0x2b0a203c66b10fd 0x2a3220fc50f0a1a)) (q (w 0xa3c393443b90a2 0x15a45a3873c851f 0x63c3348246890b 0x231c12388b8893b) (w 0x131616a802c896f 0x12ea277c03110e5 0xdac1a683530b5a 0x14e62e88cc28977)))) (q (q (q (w 0x151e4e989c116c5 0x28da2cdc6691175 0x25f22ddc59f1832 0x109c0b645e78a0a) (w 0xb3c01645e982e2 0x18d633384b6859f 0x19fe3f380010fc9 0x197a340ca1f0059)) (q (w 0x1a5e0cd82770f02 0x136e26a84db0fc9 0x2f2350c66d166d 0xc445d40bd8062) (w 0x1c4601888bc8d7f 0x1e9238cc4ab1889 0x354107800b1916 0x14ec312802b03ae))) (q (q (w 0x161c29d8bad0b0e 0x14ec24084610e32 0x20b2005c7190b0e 0xe241d1888d02f2) (w 0x75c17582390a9a 0x135402c80d50172 0x2eb443382b30056 0x218c00588650952)) (q (w 0x2e2c3853b0e32 0x1361e0804d0475 0x2172028c0510bc5 0x13cc43980598cd6) (w 0x47c0d4814c8173 0x87454f87dd061a 0x167c2d685ab0e8a 0xbc3bd40d5902a))))) (q (q (q (q (w 0x15342a785e5023f 0x17142e3853901aa 0x18f416a8c8f0016 0x12a4432844f0a76) (w 0x13cc43984ab10c6 0x142005c58712d2 0x2c028c7310a4e 0x161c29d86250172)) (q (w 0x2e4b488670952 0x179205cc97b08d5 0x330c01783a307fa 0x13cc24840d58a9a) (w 0x13cc444400b8016 0x19c400582d30cd2 0xace254813a8473 0x234a175c39f0011))) (q (q (w 0x63c45d430d81ae 0xf06335887c873f 0x13cc18682d30956 0x1fec64b887a8923) (w 0xcb238cc66b10f2 0x113c48587df1822 0x554016887910f6 0x130e32284c28e43)) (q (w 0x12a438c866b0e41 0x16b4395802b0782 0x2c6434f83390b3e 0xc3429d82d3009e) (w 0x32fa015c49109e6 0x1cc208fc54f023e 0x149e25485270b9e 0x15ac00482c70985)))) (q (q (q (w 0x1cc44d98211084a 0x14ec312832d0a5e 0xcb6001804f0b0e 0x1fec43d84ff04a5) (w 0xbc4108819d0cd6 0x1f7a108c179005a 0x21e43fd887b1226 0x159c16581770cd6)) (q (w 0xbac20d85c50846 0x1c4c2c3864505d2 0x28520bbc6250a76 0x119416383e717d6) (w 0x5440bb86ef05de 0x13cc19685230422 0x1414d8bcd0052 0x149c2d583a30006))) (q (q (w 0x47c2d6821d0e26 0x161c4aa8adb009e 0xf04312853b0952 0xc3416984910056) (w 0x8e4005896909e6 0x18844dd846e8017 0x26ec4c28869005a 0xae434802d0c42)) (q (w 0x1ab208fc4450a65 0x54630f810b083a 0x14f20bbc0fb0475 0x4bc45542118a12) (w 0x4bc43c4239917a 0x2534151425390fe 0x4bc3f542cb8392 0xbae09788dc85d3)))))) (q (q (q (q (q (w 0xb2196c9c31771 0xc446940338066 0x1196335830c883b 0x4bc45644918062) (w 0x124445d89970987 0x219c2c482d310fa 0xb2293c00b1192 0x219c293853d85a2)) (q (w 0x2cf403a81648a4f 0x1d62f3819d0012 0x94a0b2c83b1155 0x4bc45e456b8cd6) (w 0x1bbe19f86848b9f 0x1c6616a812f0059 0x218c005886900b2 0x16244c1860701ae))) (q (q (w 0x16245ca85270c4a 0x15ac01647218a4e 0x16244c182d305a2 0x8e22b5c00b0c4a) (w 0x35a393c02d0062 0x2c5ca87270ad6 0x162416886251306 0x35a293c5270e42)) (q (w 0x4bc402456b8cd6 0x1c9e33485268e43 0x13ba395c6710a4d 0x1c6457a44ef8e4e) (w 0x218c005852710d2 0x1b1c2778865094e 0x129c395825289df 0xb4401682d30d8e)))) (q (q (q (w 0x27ea005c00b09de 0x27b429380310ce2 0x149c27782d30016 0xeec069400b8e4e) (w 0x31423c42d18b8a 0xce2277cb470e7a 0x1c9e00185278746 0x1164395c4a708ed)) (q (w 0xe7e1cf88ac8e77 0xb0a39fc4ab0d8d 0xae401a82bf051e 0x314410c8c2a851f) (w 0x189419086f314b6 0xc5c34f42198b12 0x1bce19d800a862f 0x2bfa3a2c2630159))) (q (q (w 0x242a2474781d6 0x1d5624888ba8a8b 0x5e460884ff1229 0x6e00d88bc8eb7) (w 0x208208fc1a7023d 0x138444241a7885a 0xae431280508edb 0x1462c3853b0016)) (q (w 0xc5e2c3853b062d 0x76c3048b591205 0x22aa069c0d30aca 0x21e445684a90922) (w 0x30b443f44918d8e 0x26f43ad814c8ee3 0x874389876d0fbe 0xc6c02884610b8e))))) (q (q (q (q (w 0x206443e87710a76 0x1204075844f0cd6 0x18942c486c70016 0x146248861b005a) (w 0x118643e84a910f5 0x14636380510cd6 0x34a389c4f30035 0x2b4c28787c90322)) (q (w 0xb440ed8a751006 0x2a0c46788f90b8a 0x232423a87e90db6 0x1c4c25488cd09e6) (w 0xc3401882910de6 0x2c312858900a2 0x14624886c7005a 0x12ac43e84a70ea9))) (q (q (w 0xb416a86c700a2 0x34e338877e80a3 0x34a148c511053d 0xb41008051098a) (w 0x1512028c4c500a2 0xcd465940d3801e 0x2e4c4bf82c11002 0x6341964201850e)) (q (w 0xa1c07787e7053f 0xc445e88270016 0x2e4c4008af900a2 0x124602880310016) (w 0x124445d84ab0471 0x2ee2248c0510062 0xa1c2488707129a 0x14401888bd0016)))) (q (q (q (w 0x12e625c812c8923 0x12b42918731084a 0x12e424845238922 0x10845e782008973) (w 0x10a410044238846 0x108c50a856503b6 0xbc447d86f91202 0xae431280bf0cae)) (q (w 0x22ac2c3853b0016 0x2fe02882a10062 0xb5c4e681a31001 0x8742e5873102f2) (w 0x148c25c80bf0c86 0x276c413800b0572 0x124425685870a76 0x2fe02882a10062))) (q (q (w 0x276c05f85b517c5 0x14415085870a76 0x13c445d40bf8922 0xc424880bf0956) (w 0x129c254871e817f 0x208c10c4201817e 0x86414f87e48433 0xa1c45688af0402)) (q (w 0x129c254800b00a2 0x1b22100c4f3017e 0x114c39488fb05ea 0x24dc48082a9131a) (w 0x42c35686ab129a 0xd40c6812f11ae 0x86631182870572 0x107c4ff8be70945)))))))) (q (q (q (q (q (q (q (w 0x23e416885c5141a 0x20140da88a91586 0x2c15c86250fd6 0x13cc05f84a70952) (w 0x8644eb812f0b12 0x14410084f30016 0xa7e09788c88433 0x2fc25480510432)) (q (w 0xae416b820109e6 0x1b1c02882a10016 0x6ac0ff8532817f 0x1e0c44c8c9e83ff) (w 0xa1c15c80350dce 0x8660d18b708403 0xb460718c3f1725 0x222416bc6710619))) (q (q (w 0xa1c4e189d28847 0x12460c680510016 0x22441c4869f14e1 0x2714380893d0382) (w 0x2c0c684911172 0x2dc2256c051017e 0x22b445587ff0952 0xa7c37687208973)) (q (w 0x1bf42cf8b190b9e 0x11ac2f7844d0712 0x5e425c84e10f6e 0x41c08580d901c6) (w 0x274c38087490d66 0xa1c05f84ad061a 0x22ea256c00b00a2 0x12b436384ab094e)))) (q (q (q (w 0x2fc24888c68973 0x129c36344918972 0x2d1a248c4ad0922 0x2412256c459094e) (w 0x8ec40680d9030a 0x11e4062875902ee 0x129c05f800b00a2 0x22e225cc4ad08b2)) (q (w 0x14405f82eb85d6 0x3543eb44f18972 0x66c1ba834d0b5a 0x250c4eb8539101a) (w 0x144150800b0b8e 0x14ec05f84b91082 0x27b42788b210b0e 0x12e633480bf0fe6))) (q (q (w 0x14415080d50a9d 0x1f8206ac5870a76 0x171c2d68943069a 0x250c41844f181aa) (w 0x12e2291c5c70b5a 0x2dc440244b98922 0x2e4c402453981c6 0x41c355890116e2)) (q (w 0x144005812f0a72 0xa7c17481a90952 0x13c43d2453980a2 0x18940b88b0b06a6) (w 0x161c29d800b0572 0x1f3c0fe86f486a7 0x3542e8852283fb 0xeec249835289e3))))) (q (q (q (q (w 0x6cc278836f17a6 0x200c31e81fd089a 0x36407180dd01ce 0x1a6435981071236) (w 0xd431285570e02 0x2c14382a10572 0x119c05f830d0c3a 0x20ac2c3853b0a7e)) (q (w 0x14e402887e912d2 0x5260cd81488367 0x233c0a482d11005 0x149c001851b0776) (w 0x2eb434f83170052 0x24f447d81c105e2 0xae431287e90366 0x14423382a10016))) (q (q (w 0x52629c85870a76 0x5240d9c4a912d1 0x2d7c3b241498a72 0x129c22c84ad009a) (w 0x161c0d988ad0fd2 0x2c15c86250a76 0x2e4c401404d8292 0x1d9437c81771202)) (q (w 0x12b423c80c51772 0x1fa446484a708b2 0x2c0288287115a 0x136209804d0292) (w 0x2fc062cc670619 0x124425c804d0826 0x13439f801a809b 0x322c2d587268293)))) (q (q (q (w 0x14ec2c3873101aa 0x18940d4873f0292 0x144150800b0572 0x356248804d0fce) (w 0x21ec05f866b118d 0x2c4206ac04d01aa 0x13406a88bb017e 0x35613385de809b)) (q (w 0x115c05a81590229 0x11c40e380f106ca 0x23f437386e90d6e 0x240416081dd178e) (w 0x274a05ac28701d6 0x23ac33e40f1987a 0x13405f8051061a 0x45633480bf8016))) (q (q (w 0x22cc2278bdb0de9 0x164c46685891306 0x2c07582870c4a 0x13402880bf0c3a) (w 0x134547800a8293 0x187425e80b482b3 0x2f1c1a0828713a6 0x1ab4355894d1202)) (q (w 0x524005805102b2 0x13405f863d022a 0x13663388888017 0xb2028c6271431) (w 0x13cc3c240b58632 0x49a05fc2d50956 0x2c1402a411581c6 0x14ac01640af815e)))))) (q (q (q (q (q (w 0x336066802c8293 0xb20acc8170d59 0xadc01641778646 0x34615080d08367) (w 0xb2064c0c90059 0x31c01640c38186 0x7f6158802c818f 0xb2067c0cf0059)) (q (w 0xa5c0164295852a 0x7560ea802c852f 0x75a158c2a105b9 0xc9c01641d78542) (w 0xb56192802c856f 0xb216ec9490059 0xc4c01643118622 0xc5e15083308627))) (q (q (w 0xb218cc9650059 0x3040164323950e 0xc9654a802c8183 0xb2193c6db0059) (w 0x2ab401643318ad2 0xd9655e802c86a7 0xb21b7caa70059 0x2504016410d821a)) (q (w 0x115e567802c8827 0xb2238ca830059 0x11a401644918a96 0x124e5e1802c88d3) (w 0xb2256c2a1177d 0xa8450444b994e6 0x146e150878489e3 0xce2291c6a30059)))) (q (q (q (w 0xa842e143398542 0x10de15084368a4f 0xb20b0c2a102c1 0x3dc01640b7816e) (w 0x11e150804681ef 0xb2027c04f0059 0x121401641b7836e 0xc6e18d802c890b)) (q (w 0xb2015c2a10055 0x85c462402d8d8a 0x22dc00588b08543 0x14e60e182a28a57) (w 0x151615182431819 0xa1c1608c6d0b39 0x15a62f9855a8a97 0x22fc26c81c113c1))) (q (q (w 0xa1c5dc88bd0016 0xab4262835f13f6 0x8bc0eb45878e12 0x2c00b89e10b16) (w 0x27ec1438bb9117a 0x2912117c4c506be 0x152a2c4c58b0ffa 0x223c46082f50b0e)) (q (w 0x1e3400588bf03c6 0x8bc262835f13f6 0x15a62b4846c845f 0x167c4ab85891179) (w 0xd7c4fd84c50cb6 0x161e190800b117e 0xa1c3548c811179 0xe241af89fb098a))))) (q (q (q (q (w 0x1b222c4c00b117e 0xbc4117459d8682 0x253438788bc845f 0x27ec2628707121e) (w 0x162400588bf06be 0x1f9c11782a28b6b 0xd0436485890b0e 0x223c46080dd12fe)) (q (w 0xa1c2da82c101ce 0x2c45f81e3098a 0x1362117c35f13f6 0x8bc2c3c6ff055a) (w 0xd0406e80e70d92 0x23042da897f0582 0x78c2628287111e 0x2c45f835f13f6))) (q (q (w 0x2c2c388be845f 0x39c2ce835f13f6 0x24044bf82c101ba 0xa1c44788c10df2) (w 0xd7c4fd81e3098a 0xaa2160c00b117e 0x78c143897f0b3a 0xdd2154c0e701ba)) (q (w 0xab4101826716c2 0x162c25d82a90e12 0x78c44788271182 0x2c45f857b0c3a) (w 0x274c3f387470336 0xa1c11788c70582 0x8be1af89fb098a 0x3282154c8a11179)))) (q (q (q (w 0x27ec154822f03c6 0x131400588bf06be 0x25fc1a0854a845f 0x1364154c1c70386) (w 0x1be437f8901055a 0x83610686388583 0x152e295818f117d 0xc2a1dcc4a50771)) (q (w 0x24044ee401d803a 0x16765a384368b13 0x2cf22dac66b11c9 0x17d453f45c3833a) (w 0x1e64386895f057a 0x228426245cb8f46 0x338a2e7c00b1162 0x22b40718287030a))) (q (q (w 0x173c4578269098a 0x173e00588b103c6 0x2d022f7c22d0555 0x189632d8bed172e) (w 0x203446382af10e5 0x91a157c8b911a6 0x1da42bf4247831e 0x116409584a11032)) (q (w 0x4ae5f6862b094a 0x26741e783891681 0x221c2c18b8b0f42 0x36424f83a90016) (w 0x127e3158459094a 0x1ad459a811f0fbd 0x2a8409387a30f82 0x140c54685090ff6))))))) (q (q (q (q (q (q (w 0x185c22c84a5142e 0x49e24f800b110e 0x221c2be843b10fd 0x140c093843b8016) (w 0x49e22c84a5142e 0x36443f817b0995 0x52411d8cd90fbe 0x10ec093848508ee)) (q (w 0x285c28485030ff6 0x2c4438459094a 0x9e42f041278256 0x199429185af0b7a) (w 0x111415f8b930be2 0x1e643e0870d0f5e 0x18cc4448bd90f46 0x38c40c866704de))) (q (q (w 0x160c443412b868a 0x204c444423b8016 0x76c3cf866704ce 0x10ee00588870f2a) (w 0x41c0e080e10495 0xe241c885ab0aaa 0xea42a883cf10fe 0x82439e80b30876)) (q (w 0x1b8435a855710ea 0x18cc3d0899d0f46 0x2a3411d812b10ba 0x141c28487fb0a06) (w 0x49c43c861509d6 0x2222059c00b110e 0x264433385411572 0x180c29a853b10fe)))) (q (q (q (w 0x1854319879b11ea 0x92a242c00b110e 0x41c0e080e101b6 0x21fc1c485ab0aaa) (w 0xea400b8551079e 0x155c43a843b0166 0x26743d186e10d6a 0x217424286330f42)) (q (w 0x1fec2818a8d0256 0x221c30a84eb0a12 0x21e4283823b0016 0x38408340b3824e) (w 0x20842a8840d03a6 0x2cc2c2887f1322 0x155c240888310ea 0x1fec2818a8d07da))) (q (q (w 0x24dc3d186b50a12 0x18cc3d0899d0f36 0x21e430a85070476 0x2ce0058887024e) (w 0x1fc2095c1e30b95 0x24dc3ab41d38cfe 0x21ea11dc623129a 0x19c445d443b845e)) (q (w 0x8bc10988c4890b 0x132e0188216893f 0x21922a0c0311189 0x23122bfc9fd0e8e) (w 0x116c06945cb84f6 0x78c62740d388ba 0x77c60e445b83b6 0x21421880a288bb))))) (q (q (q (q (w 0x1a406481528147 0xe240e089c680d3 0xf122a7c54d0a9e 0x189c2548051097e) (w 0x14a4094815e80a3 0xf72094c6050932 0x1420afc4fb0a02 0x89a028c00b07ce)) (q (w 0x10342a842278456 0x63c109422b87a6 0x13ee05e854087cf 0xaaa24fc031093d) (w 0x1f621b8cb3906e2 0xf7c1b882550c0a 0x12942a043719672 0x129405e83710956))) (q (q (w 0x7e411740bd86e2 0x2b7a117c0bd037e 0x24f21b8c4a90a0e 0x9a40f445518552) (w 0x2012117c22f0572 0x236c1b885f185a2 0x8be05e822f1332 0x22fc1688371100d)) (q (w 0x14ac181818f0016 0x14aa117c0bd045e 0x8bc05e812f1142 0x2f43188302817b) (w 0x1e4c0058afc817b 0xdc65ca88da845f 0x217a32bc5030f25 0x19f62218987025e)))) (q (q (q (w 0x2f442f812f1585 0x16bc38b85328cff 0x9a405f867d0cfe 0x127c18184a90566) (w 0x104446b40bd817a 0xc0e61b865a817f 0x1e9c0d1851706e9 0xcd41a286330ffe)) (q (w 0x41c359826f0f42 0x131445b85831046 0x1e9a208c0bd045a 0x127e2c186330bde) (w 0xdd401685f90699 0x81426c82671162 0x1e8c37085831046 0xc0c42f843d093e))) (q (q (w 0x1a4c11681a30a12 0x22dc20880e30ffe 0x17e605e87ef098a 0x17942f0802d0b19) (w 0xb61a6836b0b62 0x99c16f87830405 0x7140168375184e 0x17bc45785f90396)) (q (w 0x22cc15c8035087a 0x217c06e85831046 0x127c3d186e10d26 0x68c11685090606) (w 0x22dc20880e30ffe 0xb605e87ef098a 0xaac12a84ab09f5 0x8b432d86250b5e)))))) (q (q (q (q (q (w 0xb405e84130c0a 0xb7e1c78150805b 0x127e0bc841191b6 0x1e4c20b80f50945) (w 0x14bc2fd86050192 0xb7425c84710606 0x62440587f10a12 0x8b424f84110302)) (q (w 0x2f42f74303898a 0xb426287d10606 0x24241b84303817a 0x147a1b8c5710b02) (w 0x141c1ae879304be 0xdac617852f0a12 0x196c64886410c86 0x131441e822d0826))) (q (q (w 0xae41b883030356 0xe3c598425f817a 0xaac2d78ac30607 0x196c2cf84130c82) (w 0x24dc05e8615045a 0xb45b6879b11ea 0x222a1aec25f0b06 0x160c1ae83718a0e)) (q (w 0x97e016825f0c2a 0x97c1f384c5037d 0xb605e802d08ce 0x22a12fc4cb037d) (w 0x8c299852908e6 0x2c042eb85d51186 0x11fc48c8a7d0806 0x124416a81fd0f16)))) (q (q (q (w 0x12ac10687b50ca2 0x152a045c031118a 0x6fc00d800b03f2 0x22e01682b90116) (w 0x34c23e435d8996 0x7b41ab848c87cf 0x15cc1ca41ed81fe 0x10464ec8862872b)) (q (w 0xfce26d83f30fe5 0x11ce431800110c9 0x11f62f585f713e5 0x22e27986310115) (w 0x14f44c184f30471 0x8e604588650c52 0x40c06c82e109e1 0x2dcc25681790342))) (q (q (w 0x9c43e384490656 0x1b644cd85df03b6 0x1ed417882cb0d5a 0x22f400d84ab0a7a) (w 0x29443d82390b16 0x121404588650c52 0x22e3a684d88037 0xa8400dc01b0875)) (q (w 0x15dc0958b6c8473 0x7244b685de8257 0x143c28688ce8543 0x5c40468c5685c3) (w 0x9f4120417182ea 0x6e60c581b88657 0x12160ca81831005 0x234224fc1951981))))) (q (q (q (q (w 0x10c05444b98cde 0x2a60c1880a8087 0x19bc265c18b0fe1 0x19bc41e44db8a7a) (w 0x1a2c0bb806889e3 0x10c452417782e2 0x1bc574831100d2 0xa5416681771866)) (q (w 0x5a40a740438892 0x305c188806d04fe 0x872036c44906ae 0x9fc300806f15d2) (w 0x5c404680431866 0x112403488a501e6 0x1bc619404380da 0xc440b9809104e6))) (q (q (w 0x30c0a640698892 0x1b40348043022e 0x14f40bc866f0fa2 0x14f4278819109b6) (w 0x10e0ca853d0972 0x14f4021866f0151 0x1a633687648087 0x1b6281850707d5)) (q (w 0x1cd401982870d51 0x9a419783a6822f 0x5e4565414d8016 0x5441c86630fea) (w 0x1cd41d389a90292 0x26741e9842d0f46 0xe2430886330f42 0x19240a688a50b06)))) (q (q (q (w 0x191c16d414f8702 0xe6c036849b0202 0x42a080c2b9094a 0x2b941f6869b0142) (w 0x272408087370746 0xea40a786c30ec6 0xf4c1e7842d081a 0x1ad43708937133a)) (q (w 0x18cc3d1879b0f42 0x53445286110b06 0x6ec1c483770e66 0x40632485150702) (w 0x7e4419800b123d 0x25120a7c75d0702 0x2afc1c38b9f04d2 0x15c4308866282d3))) (q (q (w 0x5c613488a502d2 0x196c15a85270459 0x540c481711082 0x120450087530f0e) (w 0x129423381690a92 0x258c1c0839b00da 0x5c613488a50702 0x2a1423784510d35)) (q (w 0x294016875e82e7 0x2f5c4df87f482ef 0x1d6408083f1102a 0x11ac0b9873d02ee) (w 0x26741e983cf081a 0x1e6c3d086b5126e 0x18545b683ed0f46 0x15c40b887370746))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc13488a502d2 0x6ec0de838906ee 0x247a080c5150702 0x5361c08649029a) (w 0x7f20b4c66f1149 0x2cbc62f814302c2 0x12940a688410f6a 0xe0408083a7074a)) (q (w 0x199c169883c8203 0x1d641c0814f102a 0xe042db810102ee 0xe04080875d1262) (w 0x5362e685da8203 0x20620a7c10100d1 0x45c40a82d30cee 0x1d8c08087650712))) (q (q (w 0xe040a7883d0016 0x178436c80d4822f 0xbc40fe85cd0f1e 0x2c0423c863b07be) (w 0x45c42083a50e72 0x116439a82150712 0x53c41e84a70016 0x15d43ae83a70702)) (q (w 0x53c41e800b0ec6 0x14f208bc7350702 0x1c8c40a88f5106a 0x2c3b1841503f2) (w 0x45c39a83810712 0x58433988a482c3 0x4043b280310eb2 0x4040f94117822e)))) (q (q (q (w 0x2afc08b8b9f0eb2 0x40608b858b070e 0x406080814f1149 0x65439d86631149) (w 0x2d043b280330c42 0x25cc39a84811032 0x1cd42ba81178202 0x1d720a7c10112e6)) (q (w 0x15b408b41618062 0x53c419800b114a 0x45e080897302c2 0xb74193806d0251) (w 0x14f43af8475002a 0x2c31384a90566 0xcc3b28963107a 0x25cc39a8733025e))) (q (q (w 0x91c3ae88190202 0x1b63ac81170e6e 0x11ec35985971149 0x40431080d10216) (w 0xc43ae80330262 0x63408089730e6a 0x1cd42c081770eca 0x2ba068c10112e6)) (q (w 0x2292057c4410852 0x178c2b8863716a6 0x167c1f58441015e 0x2dfc0d2837d0c82) (w 0xc840da8b850922 0x1cd414080d1002a 0x2be411810112e6 0x42c35685810bd9))))) (q (q (q (q (w 0x34400a8491022f 0x4044b987350326 0x1e1c41181770eca 0x560368759015e) (w 0x5433687191079 0x1d9408089730e6a 0x563ac806d02ee 0x1a63ac817700d1)) (q (w 0x1e4c080873b02c1 0xf841f283e900d2 0x2292034c759002a 0xc43ac406d8cf2) (w 0xe14395806c815f 0x1cf45a08765002a 0x2bc3ae810100d2 0x1d940bb85d880d3))) (q (q (w 0x1cd2036c7590cda 0x1b43c98339025e 0x1a439b8101070e 0x541f283e107d2) (w 0x12a412689d080db 0x189c29e80330eca 0xfa409683850706 0x541f283e10eb2)) (q (w 0x1b40348737048e 0x346018801a815f 0x9ea00ac0110029 0x281412341298cda) (w 0x53e28482e0825b 0x139a0b0c00b17b9 0x187437141718436 0x5de1ef885082e7)))) (q (q (q (w 0x12a0cac5810489 0x163c2d2404b8b8e 0x6ee2c8892e834b 0x7fa0dec58f15a9) (w 0x2d400e41f38276 0x7fe1aa879c803b 0x91a02fc61900bd 0x15f411542158eda)) (q (w 0x91c30d846c8437 0x2bc4c4422b889e 0x1d9401685d8848b 0x2bc4528759048a) (w 0x2be0578168848b 0x1d7c05782cf0e79 0x1d62057c06d048a 0x22942ec806d0bde))) (q (q (w 0x4042d4854d0b16 0x1b60578759070e 0x5a645280af8cce 0x2292122c66900d9) (w 0x19ac036424d8cea 0xce40b442738e7a 0x40413dc12f0e6a 0x22843af427f870e)) (q (w 0x724508873d05a6 0x13943b283390e6a 0x404036800b0ec6 0x9fc39b8459070e) (w 0x1d7a15ac16904ff 0x2c169876303f2 0xb7615a875d02d2 0x2fcc381863f1701)))))) (q (q (q (q (q (w 0x1c8c3a783bf15e2 0x9b41d783c30a6e 0x162c39a82cb0542 0x17fc22686390ae2) (w 0xddc00584e50ec6 0xad43ae861d0e66 0xb7439e806d05fe 0xb7439e824d0202)) (q (w 0x12ac0b4406d80da 0x9143b2406d80da 0x9ec39b406d80da 0x1b61c3810100da) (w 0x1b445284c504e5 0x1782057c0af0203 0x2f6c3d1405380a6 0x23bc16c810682d3))) (q (q (w 0x91646380eb061a 0x41c35586b307a9 0x19bc493424d918e 0x9ce06b88ef0a2a) (w 0x237213dc1890e39 0x157c09781f70836 0x26fc0ba825b0092 0x23bc1a48351059e)) (q (w 0x3f4139862f01ae 0x183428a8481055e 0x9ce40688730a12 0x2372002c00500a9) (w 0x2a843cd8b3f0b56 0xc2c4a342af8b3e 0x23bc42082ef055e 0x5ac29742af81ae)))) (q (q (q (w 0x7c0358933055e 0x12dc00280690046 0xa6c60b808d0342 0x164208091043a) (w 0x14140918645098d 0x87400280d315e6 0x24c04884b71082 0x34c11e806a800b)) (q (w 0x1a614a84930366 0xa24381803b0495 0x266c0e485f70516 0x154c17888dd17fa) (w 0x231c45388eb0482 0x16e41f3403b843e 0xec2cf8b3f11ba 0x1e64370869911fa))) (q (q (w 0x1a455087a30f36 0x84011801f16fa 0x2c425b82b9002e 0x23bc058800500aa) (w 0x2b4049808d01ae 0x25d434440058342 0x7e11d87ac802f 0x2b9a010c5bf1251)) (q (w 0x141c32b403b86be 0x1a6254852c80ab 0x1ffa049c4a907fd 0x15520b5c8ab0a12) (w 0x5da10fc5ab0736 0x15ec471423d87c6 0x9062558583047a 0xc62046c08d03ed))))) (q (q (q (q (w 0xa6e25588e303f2 0x9e01381d7059d 0x51c09f8bc5184d 0x2df401280790352) (w 0x9660d80270aa6 0x14d45b18add0ab1 0x17843f885530b7a 0x9413e8077046e)) (q (w 0x9043e884430812 0x7e443883af107a 0xe6c5a088c511c6 0x7da012c5ab0956) (w 0xdd402382cd062e 0x2df414082cf086e 0x2942a985fd0c16 0x75c14d40278356))) (q (q (w 0x1bc0388c1b004e 0x94222806b0812 0x20f40fc88710b56 0x238c1cd8b41118a) (w 0x27ac46240258956 0x94443839b1682 0x96c2b740258956 0x2c401f80ac804f)) (q (w 0x9611e8024807f 0xda2035c0cb01e5 0x1c628a880d124e 0x292203bc50918d5) (w 0x49c44040018002 0x2fcc01b824a80f3 0x2ee40e781070516 0x23d434c86b50392)))) (q (q (q (w 0x1e8c370899b0f36 0x3ce3468b1a8163 0x7b2093cc6711a5 0x11c2898a5b1652) (w 0x11e45d083a50806 0xc07f829908ee 0x2d242c584590c4e 0x32c08040ff8f16)) (q (w 0x3ca080c2bb16be 0x11458d40f388b2 0xbdc5ab40418082 0xedc4f38a12808b) (w 0xaac464413f81d2 0x5ec0b141478c26 0x22b20b1c4910fd2 0x17bc46481631442))) (q (q (w 0x1c3449b82bf0bee 0x51c31987a30f36 0x58e116834501c6 0xd341fb88290f91) (w 0x1fa4116882b0b62 0x105c24141cf8922 0x8b40e7865a83db 0x58c401822d028e)) (q (w 0x73e116894e828f 0x1264467865f03d9 0x17ec30286410c86 0x232211ec82b0caa) (w 0x8f42cf85a90606 0x24dc47a81cf029e 0x12cc30a8b6d0f36 0x58c4018147115a))))))) (q (q (q (q (q (q (w 0x51e35f8631045a 0xd341fb8b630f91 0x2944178865b0b62 0x2e4c40180ef0fd2) (w 0x1e8c38686b50d32 0x160c41581471542 0x41c01b8202828f 0x1e3414486f1183a)) (q (w 0xbc44d782a70486 0x1a645b187c907ee 0x2a843d186b50dc2 0x224c1a880ef0fd2) (w 0x185c1af882b119a 0x200c30b8838806f 0x32e44644037806e 0x1fa45bf859f0b52))) (q (q (w 0x219c550879b006e 0x219c1678583028e 0xde4b386a1028e 0x56003800d0029) (w 0xe5417d83cb1645 0x2ddc15541478a6e 0x58e28b85850b52 0xda0e7c4190945)) (q (w 0x78c4bc40378cda 0x1e644af87a30e1a 0x3c00980ae847b 0xa0c2f040098012) (w 0x218a007c5cd02fe 0x4e43c802d014a 0x1c3c1788389107d 0x89c1fc417f8556)))) (q (q (q (w 0xe5423584510796 0x2644511853711da 0x257c4ce817f10fe 0x1e8434c893711ea) (w 0x2a843d1879b0f32 0x15dc43a86150c92 0x2dac28487fa844f 0x198c3e0817902f6)) (q (w 0x85c155837b04f6 0xdc00986150062 0x15dc38e42418cde 0xa0e01b866f0026) (w 0x2a340bd837b129d 0x14bc28485030ff6 0x85c01b828302f2 0xe52141c66f0062))) (q (q (w 0xf4c2cf872311ea 0x110c54686410ca6 0x19bc0098283085a 0x176a141c577006e) (w 0x1e6c5b642898b1a 0xa242cf839511ea 0x2644141843d0b92 0x89c291824110fe)) (q (w 0x5431888810aee 0xdc33780130c92 0x167c54888ec844f 0x23d40bf802b10d2) (w 0x1e8c3cd8699126e 0xdc454f402b9542 0x104c1168641129e 0xb4052884f0056))))) (q (q (q (q (w 0x18540188217044e 0x5fe01b866f0026 0x276c017c02f03ad 0x161429d895311c2) (w 0x15f424a41d78b52 0x18540eb887f1322 0x19bc01b801302fe 0x16a402781b683af)) (q (w 0x10b43cb852e836f 0x18cc3d0899d07a6 0x6dc43f89910afa 0x2cc0eb85230b8e) (w 0x4c30a8649002a 0x85c0bf80370cde 0x9c21540b38062 0x2a7c283843d0776))) (q (q (w 0x180c32085c7129e 0xac2098523045a 0xb405281630f76 0x4c32480150166) (w 0x5fc31580370cde 0x2aa013c031042e 0xcc40d680af0082 0x173413184ad04ae)) (q (w 0x249428481430512 0x1ce41198c5f080a 0xffc66c82551602 0x2cbc22c86310c4a) (w 0x129409d8b4117da 0xdc0188217004e 0x155c33780788057 0xc410b80270056)))) (q (q (q (w 0x185c414402b806e 0x160c312822d0da2 0x119c0f987bf06be 0xb40528027094a) (w 0xdc01882170056 0xae22487d2804f 0x21ca03cc0270691 0x2032045c8e50116)) (q (w 0x2ce47288730666 0x185c47281690af1 0x23940fc887282c7 0x5fe075824c82d3) (w 0x19620dbc1a91679 0x10f400441d78352 0x110c2d985e083e7 0x1c006806c844f))) (q (q (w 0x9c40f422d8022 0x93601386348483 0x7a212bc0271491 0x317c00442638c62) (w 0x86625282188507 0x1f4a144c0271495 0x1f4a08ac80d022a 0xdd41a9827b18f6)) (q (w 0x112c1338927101a 0x145447281e31392 0x1c3412b835f006e 0x290c31987a30dc2) (w 0x98c1208289004e 0xeb453f428b80f2 0xa2e333828a8537 0xa3437480190d11)))))) (q (q (q (q (q (w 0xe42e082210bee 0x8f44e482bd0586 0x23940f184d90256 0x1e6c49b86e111d6) (w 0x18cc3d1870d1296 0xd414583350cce 0x9040138a4304ae 0x6c405940198512)) (q (w 0xa240138a430cce 0xdc12680190a12 0x38c137807c8033 0x8a44064039868a) (w 0x85c0a482190fe6 0xdc472816903c6 0x98c00c8289004e 0x151200cc66700f2))) (q (q (w 0xa043f081d705e2 0x6040bd87d30fe6 0x232059c22d01c2 0x183413989bf0122) (w 0x14240ba81af10aa 0x3640bc80b3101a 0x1e401381630cc6 0x12041b086170482)) (q (w 0xdc00c82b9049a 0x24dc4c787a30d32 0x199c12b8b8b0f36 0x267c21485cc811b) (w 0x1f4c3f9844911d2 0x198c1b6818102f6 0x20345ef88dd0b5a 0x904013803711ca)))) (q (q (q (w 0x2e2c3cd88f50c2e 0xd4460d834f04ae 0x64046834b0cbe 0x236333822d00f2) (w 0x129451883630505 0x177c0e383988257 0x42c38d80a11476 0xfbc13a872f0d36)) (q (w 0xebc43b8415047e 0x267444f812b042e 0x1ad437088fd12be 0x2a843d187990f42) (w 0x145445388eb11ca 0x119c1208027006e 0x26b4592408d811a 0x28647885f708aa))) (q (q (w 0x62046c6670119 0x6603c808d059e 0x236612850b0011 0x14240ba8c7b0131) (w 0x23ac45380b3101a 0xac2f240b381b2 0x203432f85ad0302 0x2cc1a8834b1836)) (q (w 0x41c1318adb0412 0x1df43d186b50d32 0x2e2c33185850a76 0x9342c1889f05d6) (w 0x185c00c8079006e 0x5fa015c027045a 0xdc28a80b3848a 0x85a0b1c217004e))))) (q (q (q (q (w 0x2e2c3d186b50b4e 0xdc015889f0256 0x32c03a417f8b06 0x182c304806d059a) (w 0x22d404b80950c06 0x75c2e381ef04ca 0xd44316822d053a 0x87c162807e80db)) (q (w 0x112400285850a76 0xa8c3e988dd0382 0x1fcc5b1878d0162 0x229c1ba82f100da) (w 0x1a6435a812b11d6 0x1643983510f46 0x14ec3eb85d10acd 0x23740e081db0b0a))) (q (q (w 0x99c06a8a3b0406 0x18b40bf880d000a 0x1e8c0b186e110e6 0x160c44f8b8b0256) (w 0x1e401380370056 0x2182002c6670032 0x59c10d88250396 0x29c4410812508de)) (q (w 0x23743f188eb0b06 0x2cc10b402b926e 0x9c2c180370a2a 0x1e6c015825680eb) (w 0x1e844ce87a30d6a 0x1d40958a430c66 0x160c01382cf0512 0xae03c8005006e)))) (q (q (q (w 0xd3440680e3020d 0xc6c00a835306ea 0x5ec224807080ff 0x1fc13d86630fa6) (w 0x95c00c835f0056 0x290c31987a30d6a 0xb3c14480750256 0x1401b8583004e)) (q (w 0x36403b401980f2 0x9ec3f98119020e 0x9f432f87d3022a 0x1e8c35a80190502) (w 0x4ac52182570c66 0xdc167828900ea 0x5403c80050b06 0x141674015804e))) (q (q (w 0xe4144400580f2 0x249c3f987d3000a 0x145400a81a90356 0xdc03c835f004e) (w 0x2ba002c6670b06 0x1e0088007001a 0x6ca006c25b03ed 0x25ba008c0c914be)) (q (w 0x1240064015852e 0x6614384bc801b 0x22013c0fb0779 0x5b4287814114f6) (w 0xca41ab80911342 0x22a40cc80fd062a 0x4642f4402b800e 0x22a40da8c270012)))))))) (q (q (q (q (q (q (w 0xde003819b0642 0xe621b804701e5 0x1e4a024c5cd0db9 0x20d2038c77d02ee) (w 0x256a03ac1c9103a 0x1c446d40778a1e 0xbc2a640718b02 0xbe5868603173e)) (q (w 0x1c25380ff0201 0xaec5a3803880f3 0x2c01cc459094e 0x276c10e407f8c4e) (w 0x2c3425686030c86 0x1fc45783f50b16 0xe445c4091800e 0xe6313800b0122))) (q (q (w 0xba048c58b132d 0x1892017c58b0b52 0x256597812b0286 0x1d204bc8c9115e) (w 0x2d1c1c483a50802 0xbc22c873b094e 0x2c60038a5b041e 0x8cc0c886ef02d5)) (q (w 0x24c4f180090f8a 0x22b417980510952 0x12042ba80b11166 0xbc04b81c90486) (w 0x2c60038a5b041e 0x2c4059c0bb1195 0x19241eb872d0016 0x19c423281310ce2)))) (q (q (q (w 0x2ee017829e8163 0x32e0038a5b041e 0x97406c81590205 0xe241d38003078a) (w 0x14cc0bc81450812 0x253c221865305e2 0x24c15980090b5e 0x119c06582690952)) (q (w 0x2c433880038016 0x16ac574814c8163 0x32e0cc844700de 0x2c633880b108c9) (w 0x12b42048643078d 0x110c4a783890ca6 0xe400480750b5e 0xd7c00382b30126))) (q (q (w 0xe603f87e505fa 0xc3403f852b115a 0x180c4ed40d58cd6 0x16c446486530b16) (w 0xc34079c0bb025e 0x89a07fc7e909c2 0x190c10e85cd00ca 0x253c32984ad001e)) (q (w 0x24c00485af0886 0x3e00382b30016 0x19ac07f830d06be 0x196058867101aa) (w 0x6742e18c230011 0xd7c15840b18a12 0x4ec1ff800881ab 0x19406a40ff8466))))) (q (q (q (q (w 0x4062ce847880cb 0x45643c80790ca1 0x167c29589571245 0xb4c5bf85dd10c6) (w 0x162c0328649022a 0x1fc3f241419692 0x17c443441418282 0x50c0da841e8287)) (q (w 0x94c169812f0fd6 0x162c032814108ce 0xa1c19641419692 0x22b44578863031a) (w 0x51426b80ba828b 0x1fc12982d3112e 0x2d242c581410262 0xb4c02640bb80ca))) (q (q (w 0x23944b088dc8283 0x2584433414590e6 0x51433488cb1192 0x67c07d8b1b0752) (w 0x9fc0a08231074a 0x2d1c03f8b5f0712 0x189c00584590e76 0x3ee05d80650ed6)) (q (w 0x50643e84d51111 0x51617584d5053d 0x2ec07d84670462 0xbc12940bb8c4e) (w 0x135c3ef8a5b041e 0x3ee003887d10f2 0x106421286370bc5 0x9dc0da8c770012)))) (q (q (q (w 0xba20a6c00700ae 0x63463e415989ae 0x14ac45787e50af6 0x129c017814d02b2) (w 0x3cc456414d912e 0x19407d814d02c7 0x21e20a6c0bb094e 0x129c2b041418282)) (q (w 0xff40c3808a82d7 0x16ac06584d3046a 0x2034286850f0012 0x162c169841113ae) (w 0xfcc0b584d505d6 0x24f2045c4a70016 0xff42aa81c10b0e 0x53c28785ab09a6))) (q (q (w 0xb4c43382d11006 0x22b409788c90b16 0x504005808b1196 0x19405d84a7029a) (w 0x22bc4508c748117 0x1c07740bb8a56 0x32c09781428197 0x32e44b802f05a6)) (q (w 0x2ec065815901e5 0x19407d8897005e 0x2ee003808b027a 0x2b12065c1e30581) (w 0xaa41ba870904ce 0xbc40cd84bb01e7 0xa9c2bd880d1396 0xa1c4eb81e30196)))))) (q (q (q (w 0x135420888eb11ca 0x1c01a862307e6 0x12ec17880f281f7 0x200c10388fb1396) (w 0x78c16880cb0fd2 0x219c2bd84e1050e 0x3ec46688cb061a 0x2c2c582d3006a)) (q (w 0x5043b58145000e 0x194045813d0176 0xc1429c408b800e 0x3ce51e88348177) (w 0x422033c067110d 0x1ad420c841716b2 0x2fec2c6876f0bc6 0x336c57640fb8aae))) (q (w 0x6142e480fb11c6 0x6d432f880b0f26 0x18bc22c805701de 0x167c1908c5118ee) (w 0x236c5c2864316fe 0x236c31081c9000e 0x19444388d100ce 0xaf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138552693170263),(1,76473745537534240647454773),(2,121),(3,163),(4,14631420108),(5,2040039),(6,15436406927),(7,76473745582602129201397813),(8,6936777500419930759220),(9,1139534415010627648),(10,9076816018191838306356),(11,1002834194795884269148148121604),(12,1387177408398270509),(13,139104932773974),(14,515044718680813022298518986804),(15,414377898989232160),(16,13208337187768912961606),(18,8449622214986440482936),(19,74357129229057803783757959),(20,14228693133),(21,76472491041857935965921425),(22,139103321989175),(23,1139547610291732533),(24,2072663),(25,125350835830836),(26,1491011),(27,76472491059876182766100630),(28,42041886243827276943686525151343026229),(29,16643792961),(30,15237325877750203006983),(31,7674638256168252833927),(32,9076770979996406718599),(33,100609676443681),(34,1387177412491960373),(35,85771907293237),(36,8560325191378983583918),(37,8523427190833897922695),(38,138553499058240),(39,127008962437172),(40,136904298946775),(41,9298230995219213844621),(42,9150598493086072537208),(43,42041865958941795316639907124427333685),(44,105565331103798),(47,1032479775533247791200620224529),(49,2150158270771006118234128973406212),(50,968339896823980085),(52,1121520017173307552),(53,614082641537667584993763958904),(54,38386022450352986691247521608903139381),(56,74961924193771993206554729),(58,463926291520258101),(59,8449613206687674048671),(60,5132066191571215694373819710898229),(62,153933574225937),(63,1121514519010705461),(68,463926291654434864),(69,9187487473229441507381),(70,8302039254647149166751),(72,136904567349461),(73,136904298913999),(74,1139534415213011101),(75,76472970774283145114812500),(77,131402243891334),(80,465557455578703525724233764153251749969973),(81,10035384578062824906764),(82,139103321989303),(84,1116979577060073505),(87,9798992004),(88,1013429777355497629),(89,1139537160098857056),(90,106115556941876),(91,76473007717344430653481012),(92,180875837481028),(93,169333179719725),(94,1139534413735321653),(95,1603406818850963541),(96,968361341596360756),(97,86321663205428),(98,1135044010328981600),(99,117107988783156),(100,86321663090740),(101,11400565275742282637365),(102,117108525670452),(103,117107988668468),(104,16980582614),(105,117112150016204),(106,16643530805),(107,138555177050236),(118,1396163717401862163),(120,562979093835128854),(121,463926291520200736),(122,9150553421901131186296),(123,9335083923479846879284),(124,8523251546600273862791),(127,1139534415682797783),(128,7969952822022347350069),(134,8301904114219379490868),(135,389300641935207681905832873525591345864708),(138,42041886241351398193429966042184548405),(139,139094999343136),(142,9076770979996205637767),(143,1013428677172764817),(146,18790932487),(147,138553499058272),(148,16643792983),(149,123709488275616),(150,186922815889437),(151,6778691637),(154,14905446623357811671084),(157,1139534415481471191),(159,56630687973383),(163,32705069114395362032949608435188488958415347417154),(164,1013428127953821748),(165,7932955736241568268423),(167,1004420928095117408),(168,76471494534826902380118048),(173,1076490618170753184),(175,15053020597939398524959),(176,1121518367436087502),(177,9335174020763778547765),(178,1121513969188003924),(179,1878058225996832804),(180,1135033562149388375),(184,8080543201829485658269),(185,1387177408666705956),(187,1040457422635442381),(190,47189744013587044282383003897085272081),(199,16979255381),(202,162734499340335),(210,4021840609816753848364),(211,180333933535317),(215,15436669071),(217,846774597487591476),(219,1013431975707943069),(220,86871888109601),(221,33551455035463848864268334),(222,32946918338680239438708780),(223,1139547059529613432),(230,881448370804924729788666847237),(231,74356870952122223957688470),(232,262474118076966323544475885574),(233,1117010369560412188),(234,125905155432500),(235,68009198652316040866054301),(236,125355869642884),(243,108210298305266000844955695),(244,16644489269),(245,89471357805428340108328966),(246,129756265242800),(248,102762974789300724207042566),(249,123709689569484),(250,100067236438150),(252,6912925751),(253,391859900516810783),(254,12684795956),(255,4989982850318530796942535959953552),(256,262460819782265594581669265412),(261,1035913683048079393),(262,9335174025162899783893),(264,1013428677843869853),(265,117660697174102),(266,522465391235489821),(268,1013428127954116767),(270,102266259734690),(271,1044961021927202980),(274,4575283464424686755886),(277,186923151450197),(279,981897982155620454),(284,16980295766),(285,1878051627853119541),(291,8322211925),(292,13208364209916567371863),(293,6003850765039109418190511309635588),(294,14363033721),(295,47832447049757),(296,126941269622481847775969294),(297,1026937276158443573),(298,1026939476592181452),(300,56630687997974),(303,139104865665236),(308,136904567431383),(314,108211478896886720404004943),(327,93695662009130803884376068),(328,609134811717835086471494066354),(329,89471284018450945624293380),(330,12282388532),(331,12550823988),(332,1121518367436087431),(333,13208337187768711634999),(336,55529364168752),(338,57179973926944),(341,16980418748),(342,3481897),(345,1139547610023682263),(347,139100905775156),(354,8560320698775009263749),(357,229254952878133),(359,12953509940),(360,3691421727),(362,139100905906228),(363,138555176222785),(367,9334899235208362106912),(369,7932987261437885997188),(370,8301967182756440096913),(371,136902150684724),(372,1026906482652127260),(374,232751467765222564116929134614),(384,96716463925149484414402589),(389,869298643609600052),(390,138555176222816),(391,76473265890690621108625570),(393,1139514621251829812),(395,1135011021691519029),(397,127008962355252),(401,972894631594532916),(402,68916630976868549806759988),(403,139101979516980),(405,8707732500884695056524),(406,55528894382112),(422,869299742987010207),(428,1842008532686258180),(429,136352327770232),(430,1139536065151549495),(432,7181353014),(433,1013430327111753888),(434,1139514070824812596),(436,1013428127618302111),(439,1139542110049198132),(441,76473265926722716393808029),(447,1121518367436087446),(454,468418346409525270),(458,1603340847884836949),(462,1787965338030366724),(463,1139533865390080096),(466,125358017388676),(474,3468379732013882802198),(476,8449622215536330580174),(480,123158188236896),(486,522474187462975556),(492,14942295089804420415504),(493,1783483730447704081),(494,15053020595190753755202),(506,1139547610292060348),(507,869299194304913553),(509,15385147562957692182545),(511,123709555400911),(515,125357211492452),(519,32040039493021579400593414),(525,1108012517295775942),(526,123153624596567),(529,138555176779900),(541,136903559659584),(543,1135044003617046582),(549,170427993604127),(555,16979959860),(557,74962182511230067832971303),(558,51177630859707705304161907528784125958),(560,9187455935386055524416),(561,468400752075997206),(562,138555175993409),(564,7859209280796557885492),(565,186923151433796),(568,139102919041076),(569,963886880704634934),(573,1121514519011033236),(574,414377898385080342),(578,123155906043937),(582,7932955736241568268438),(584,139102516387892),(587,3514711),(590,6510272597),(591,123155771826209),(592,9076811516241478590614),(600,8449590689239293116622),(602,55529699713053),(603,138552828133500),(606,1387177408264028205),(607,9076811514592278274183),(609,1008922871542317109),(610,16711688244),(612,463926291654541350),(613,1116978477548445729),(617,8707908164362255843521),(620,162734633574436),(626,1121520016569286852),(628,7932955736241568268447),(630,262472608284849956897687650308),(631,65289853518026861104382016),(633,16980582629),(636,188022595969055),(648,1108009767241474203),(651,1139536612759576738),(652,30239120162847),(653,76472970819351584565633077),(654,436896998315434006),(657,139099899183156),(661,116556286443604),(670,16711606324),(672,139104865665144),(675,562979093835128849),(679,6896781907640951416353293104488501),(680,767615915556138682766235967526),(687,113260906021007),(689,67103315957858958371430554),(692,7261944472396919591311501802774566),(693,138555177050177),(703,117659959279639),(708,1860043275114045471),(714,136901479456832),(716,1860043276791988246),(717,123159664631894),(720,13134644787616005505101),(730,138553900974145),(733,586821361833241758855023853597),(737,1013431975707664541),(741,136353804124257),(742,131407076245678),(743,75263565325831590744875039),(750,76473745596112929493098653),(751,162734499340336),(755,9224385467181551575197),(756,7637807818416556556438),(759,139103590424628),(771,1139528367697477686),(786,1139534415213011132),(808,12886392885),(814,9076811516241478590662),(815,106115355779234),(829,71939646596699983966560288),(832,9335178503470135394356),(833,1787965337157812228),(834,31434469665966105446055953),(835,1914067227443822597),(839,13134550210374361849861),(840,1751958533056086060),(842,3514653),(843,7121240438657044947092),(844,3547445),(845,262472305868950137102397882384),(846,4280108551392136192036),(850,3481873),(851,56628540080159),(852,463926291520200754),(855,3449113),(857,3514649),(858,3547417),(860,3416349),(861,4683326650489069047411050351887272877389692945),(862,262470492037476332793191841836),(864,3383583),(873,119688268305299409180672066),(880,3547433),(882,14942340130748496445506),(885,1842030525603495980),(888,32038895664264827462058000),(891,32988905898016),(893,292764214899245087),(897,262474420603587145679784525828),(898,1265541735216627734),(902,3547447),(903,1387247788820561973),(904,139103523487844),(908,136902150496341),(914,3481929),(924,125358352932996),(925,136903627808964),(929,15436906723),(930,72240992360238508785410188),(937,1013431976446140573),(954,180333933559878),(958,127008962699471),(959,138551350796352),(965,139102919524565),(966,169328347815965),(968,6247269392052798159050050571173894),(969,1117012568181407864),(980,3416445),(981,107606942294677604379828306),(983,3383679),(986,1139536064547561660),(987,4612068869479248314397),(988,86871082803233),(993,2293911),(998,51682885484599),(1003,129757876101284),(1040,180326685646928),(1046,7564052382712339865754),(1047,170427993702431),(1051,105563720646689),(1059,127008962617540),(1060,591766774650192435390859231254),(1066,8191322758108935544991),(1067,55531511914528),(1072,32039670540121858879045636),(1083,188023401308247),(1094,50583239688224),(1096,53332018757661),(1098,1860038328989442086),(1099,16980123821),(1101,549710667369995814319500083332),(1104,56631627276341),(1106,1116972980930379896),(1108,1139531116677685405),(1132,8302034746648736022556),(1140,1071986468787331217),(1144,1540287703718486098),(1145,1540282755446382614),(1146,3416421),(1147,423386198426517526),(1150,3383639),(1151,262470492037476332793527459884),(1152,3383607),(1153,279253416017133590),(1155,9335174023512558411933),(1157,4612172453921891459101),(1158,153935990202390),(1162,423386199231823894),(1163,1540282755446104086),(1164,1139540462594072724),(1170,16980566252),(1174,9150310206077084893214),(1179,3416405),(1180,9298230997419579277484),(1181,4280081524847844958278),(1183,138555109081185),(1190,3416373),(1191,16980222140),(1199,3383655),(1208,68010047279112320812572822),(1211,126457864577158),(1217,1121531562716569813),(1219,1026944424730042468),(1221,1531287651624853572),(1225,20871118870),(1227,136904768676053),(1229,162734499340326),(1233,936861435589664925),(1237,869298093920936096),(1238,1387172460461703173),(1242,67102393593621030745907350),(1243,1121521664493649974),(1245,1026920776303419446),(1247,7932969247040450379935),(1253,1387155418031472676),(1255,1117010369560707136),(1257,1387177408264028189),(1262,1396172513494884383),(1264,1139536612960993444),(1265,8302007728896847519828),(1266,105563586043937),(1268,188023401275423),(1270,138551351017569),(1274,136352327729239),(1276,136347764326487),(1280,123709555220625),(1281,124825649627337670324174870),(1285,1531292598487629853),(1291,8523409190731657134287),(1292,9076811514592278274246),(1293,9150553435095270719608),(1296,186923755413586),(1299,33551491928950896100589612),(1302,8560329707622524969126),(1303,8302007728900270194847),(1304,1013428677844263072),(1307,1387177408263913501),(1310,2924576),(1314,139105000005820),(1323,32038895664264827462000656),(1330,1031443076219510932),(1333,1130533264211607716),(1335,735403486688466248008510922790),(1338,35737819201567),(1340,35062243352573865502171165),(1342,108313439338637),(1344,13208337187768912887863),(1346,18791014417),(1357,37480722203628425615786028),(1370,107598678076773038438522948),(1379,154488363417638),(1380,57177826164768),(1387,1860038328989499447),(1389,1044962122311065775),(1393,13208337187768711561223),(1395,16644571233),(1396,7674633752569565028492),(1400,1477237859160735749),(1408,130307430326404),(1412,138555311210687),(1414,16980590821),(1415,107603142224867673168977988),(1418,138553900974177),(1419,8523220018653901873302),(1426,6936846556150277352341345514569732),(1431,123709488275604),(1439,1878060425221546037),(1440,123709488275652),(1443,118761551708293),(1450,16980271292),(1457,18790719505),(1459,74357461301979076927676551),(1465,123709554950289),(1468,869283245211238428),(1481,170427993727007),(1482,136904768757975),(1484,1013431975909269661),(1490,74961702787801061480702072),(1493,12214345781),(1501,423386199433150495),(1508,188022327492639),(1510,116561924366485),(1513,9076870068535266394247),(1515,18790735889),(1516,153933708443665),(1526,123709488275589),(1528,846764701413228677),(1529,262474420603564631530274086916),(1536,487301963811353673864000347708434151735300),(1544,8301899612812734611484),(1545,7121262956101197283358),(1547,860288145685758111),(1549,869299743725289634),(1557,9076843046387410395302),(1559,9150598490336890331256),(1561,9150598493085333971064),(1562,123708950970527),(1567,2547734),(1568,136354475212865),(1571,2809878),(1574,41210571074357361143712565876545994872),(1581,2535563671855448907461402672087084),(1583,123709555318944),(1584,74961702855361653028151416),(1585,9150598489234090483832),(1587,15033958525),(1592,74961702814827057358561400),(1594,1121512868400496694),(1596,1387199400644091954),(1597,123709957595281),(1603,1121524412534521910),(1604,1044962121103048879),(1611,5839167519),(1612,9150598488138068525151),(1614,477429394961784885),(1615,30239925518358),(1619,1139547607807819828),(1620,3375126),(1622,7121262956101197553687),(1626,16980418747),(1642,1071984268623224977),(1643,123709957578897),(1644,1031444175731146949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676425 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb8c0f681cf061d 0x1c3c32083a119b2 0xaac2d48517161a 0x2534003862f08b2) (w 0x194443810b0d5a 0x19c08b88da80cf 0x234402b87f1031a 0x7b425140578116)) (q (w 0xe8466c807701ea 0x2c3438789250c82 0x1c22c85a90a2e 0x22c02b81e880cf) (w 0x253409982a680af 0x38c1a2870705da 0x236a03bc2871726 0x1fc419082ab025e))) (q (q (w 0x234402b88b709ae 0x24fc032808b110e 0x21c202bc08b11a2 0xee2045c02d014a) (w 0x128a077c5030a0e 0x46c2fd816f035e 0xf4a07dc45f0bce 0x11c44d41338722)) (q (w 0x11645a384790202 0x16ec2694047800e 0x149446d858d0392 0x1874471804701de) (w 0x4ac3f8808b11de 0x11a080c4a507fe 0xe4c3434047894a 0x36c070824b00ba)))) (q (q (q (w 0x1ab436c86ff0206 0x236c0e482cb146e 0x140c077807700e2 0x4042ab804709d6) (w 0xffc40581790fa2 0x129410c812b1402 0x1fc42708307116e 0x22c477861d1146)) (q (w 0x11e02b8065110e 0x1c608d856303d1 0x1de513834704a1 0x77c135839d08c5) (w 0xf441d686d30d7a 0x1c9405d80450266 0x42c35686b1129a 0x1e4c038880b0302))) (q (q (w 0x335c216843d0fa2 0x228c47381b71732 0x22dc26e84cd0c3a 0x23bc02381a90256) (w 0x194443857b0116 0x21c01e40db80ae 0xeb40e38bf301c2 0x316c37b82a70f22)) (q (w 0x289c33283470c9a 0x25343d780bb008a 0x239c08586ad0d56 0x1374266861d1146) (w 0x1d142e6403d8c7a 0x1f44474828100de 0x110c2d5803d0302 0x141c28480551016))))) (q (q (q (q (w 0x23bc47180db09d6 0x22dc09788db0116 0x221c02381a90256 0x153a01ec05700ca) (w 0x253449b821d0b5a 0x42c56d86ad02e2 0x202c168818110e2 0x335c3c987d100e2)) (q (w 0x22c477861d036e 0x236c3be853b0b0a 0x6a409588b7025e 0x24dc2a74087800e) (w 0x60408586ad129a 0x16ac2f282810fa2 0x142402a880b0886 0xf42c2853b010e))) (q (q (w 0x4ac45b812f11b6 0x23bc30e80470352 0x15c03288870116 0x1f5427087fe807b) (w 0x4c38c8c86808f 0x189c01680a50c72 0x173c63a40878952 0x35c2948509008e)) (q (w 0x6a403f8065010e 0x14400484430a66 0xf402b84a90126 0x11c27082e8808f) (w 0x6a403f808701ae 0x110c299826900ca 0x12a404980510012 0x94a023c057007a)))) (q (q (q (w 0x253c2d7800f06e6 0x24221853304d2 0x296254809300a2 0x1cec1c4864d00e9) (w 0x94c005888110fe 0x9a402380a501ae 0xf60328057007a 0xda023c18d003d)) (q (w 0xde0f4835101fa 0x42c356894d00cd 0x76c4df887080af 0xcb44cd8285050e) (w 0x1ac4156805711b6 0x44c03140578216 0x1bdc09b8139038e 0x1ab44a6878d0d72))) (q (q (w 0x8942ef40638216 0x236c2c08b3f032a 0x18c17882f50556 0x1484219842f0872) (w 0xf402b880b09ea 0xab435688a311ce 0x42c35a87610d62 0x278202bc649031a)) (q (w 0xe2417885f718f2 0x224411d846d11b6 0x15c45b8623025e 0x1ab449b894d007a) (w 0x221c49f818d0216 0x234401d88d10fe2 0x55c1ed80a680af 0x44402e8103073a)))))) (q (q (q (q (q (w 0x236c0c2811680c7 0xc8401b82ab1016 0x24fc443805711a2 0xde468803b11a2) (w 0x12941b18c2f0a65 0x2e409940578356 0x2f5c3e840658722 0x1834006848c80cf)) (q (w 0x8ea006c1af10aa 0x1c10e407585e2 0x2e6003834c814f 0xc4a06dc0070615) (w 0x1c34040e1800e 0x446003865e8203 0x306a08bc00708d1 0x1c60b4133800e))) (q (q (w 0x5060038522827b 0x720a1c0070d2d 0x1c0eb401d800e 0x2b404d88e8800f) (w 0x1404087403f807e 0x1840d281bd068e 0x114327811300ba 0x1b0409b81390176)) (q (w 0x1aac35c894d0f52 0xc1c30e81030d5a 0x3bc250405d8c7a 0xf429f805d01b2) (w 0x22c47788a311ce 0x86440581e90c5e 0x1fc402b87d102f2 0xdc443812b0352)))) (q (q (q (w 0x4e404f806280bb 0x1a943598695026e 0xa8451b86ff0e02 0x236a030c3070392) (w 0x1f443f8806100ba 0x15c40581790352 0x239c01e82190256 0x221c04588ef1146)) (q (w 0x11241b4405d806e 0x5e40bd87d11016 0x8ec356810b16c6 0x22c477803d060e) (w 0x17445b8037110e 0x1e4c3be800c80c3 0x3f403885c302ea 0x236c0f4850906a2))) (q (q (w 0x6a402e88b7025e 0xdc44380610fe2 0x15c43ba8b9880c7 0x128c2d683a90aaa) (w 0x18bc1ba82c90266 0x79403b40718352 0x218435e88e30102 0x5c43c9840b0efa)) (q (w 0x1c4133811104ee 0x113445188e7036e 0x20403b407188a2 0x218435e82670e06) (w 0x1614051837511c6 0x268c2aa805b0266 0x15422185ab0812 0x11444e581c100e2))))) (q (q (q (q (w 0x11b417885f708a6 0x1a9439280bb008a 0xe2c4a689370476 0x1ac435783890722) (w 0x604033888d0d5a 0x228c473803d013a 0x7a404588ef0c3a 0x17445b812f11b6)) (q (w 0x221c03087f10352 0x16e031880b006e 0x6a42d5806f007d 0x335a01fc2810892) (w 0x16c3e8803f00aa 0x4bc46d8037110e 0x1843f8805d116e 0x3bc07f403780c6))) (q (q (w 0x7c45b403f894a 0xde06a803680ab 0x3607e800d02e9 0x148422983b309d9) (w 0x1c943b0846d07a2 0x1ab435886b5126e 0x194446810b0716 0x7c42f98ae280b7)) (q (w 0x10bc49b895f08da 0x16c1e486ad0d56 0x154202dc88d0216 0x17634c870d03c6) (w 0x15a2030c0e703e1 0x1740f1874b0ef2 0x62c00f40638c46 0x374100401f85fa)))) (q (q (q (w 0x170400c8045135a 0x78c03180cb193e 0x22ba00cc61d050e 0xae401a88d700c6) (w 0x2204169886a80cb 0x82c19640678016 0x1bc2ee8b1480df 0xa1c2c5800b11aa)) (q (w 0x1c62ee807e80df 0x19a4450803711ba 0x1be01b858b00de 0x2c46a812f1161) (w 0x1d2c2df806080ef 0x188c02e8065193e 0xd414388d7115e 0x18645081e30572))) (q (q (w 0x15c401e806f00ee 0xda032c0370b16 0x19a421f406f80e2 0xdc2c5806f00e3) (w 0xab44cd406f80ca 0xe4c11186b117e6 0x1bdc564810b065a 0x31d2040c1c901e6)) (q (w 0x1bc04dc9b7025e 0x19601b858b00ca 0xbc419080470fd9 0x2c5400588b107ea) (w 0xc7c01740478016 0x1be4cb88b907ea 0x1742df874b03e1 0x15ec15c803500c6))))))) (q (q (q (q (q (q (w 0x78c1438c9f01ce 0x1d43b9405d8c46 0x164c475855b07ea 0x15ec037805d0b22) (w 0x19a44cb804703c6 0x1dc2bd8060808f 0x1c2023c997008e 0x16c0c687dd120e)) (q (w 0x21ac431857b0c46 0x26c00582d3006a 0x1944cb804706c2 0x11e01b803d0902) (w 0x1fa030c8a11191 0x219a031c12b0352 0xb4c03188cb00c2 0x6445740638016))) (q (q (w 0xd404380d711ae 0x1dc15c80611142 0x18626188c88033 0x15c400cc0190135) (w 0x219a031c58b00c6 0x232c46688ad00ba 0x196005826905a6 0x19403b857b0031)) (q (w 0xf40238063132e 0x27940404019806e 0x11e2bd888310ea 0x21fc02381150efd) (w 0x6428a800b1102 0xdc048803708ce 0x1dfc01583f4808f 0x64c4f287fb0f82)))) (q (q (q (w 0x17402d885d030a 0x11c12988790c46 0x15ec4418875007a 0xdc00580191102) (w 0x183c584814a8057 0x13bc354811d050a 0x29403f84e50712 0x21fc12984590ca2)) (q (w 0x21f402882690e86 0x64440802b08c2 0xdc313800b0902 0xae1c8888c8033) (w 0x19c4062826902c5 0x11e134835f0122 0x1fb202dc6710031 0x17646a80b3096a))) (q (q (w 0x119c46480970071 0x1e43f440638c92 0x25401c4065806e 0x17403184b500ca) (w 0x194432484670016 0xdc232803706be 0x16c00c8037008e 0x7c00187ea8073)) (q (w 0xbc43424003915e 0x1ee4004833f129e 0x8441ff87c50ffe 0x3a00fc7e513c6) (w 0x724097801f0262 0x1445ca85710006 0x11c1af80610952 0xdc02d803908ca))))) (q (q (q (q (w 0x172c001c019007a 0x664fc88c4801f 0x943c9401f8006 0x9453240378962) (w 0x1aac2fb85988073 0x11e0018540807b 0x16e1ef843d1749 0x2314078803d020d)) (q (w 0x10d4513403d8006 0x11405d887707a2 0x253447e8a030e4a 0x41c35686ab0d62) (w 0x1862bd861d075e 0x163449c85371091 0x14cc275802511b6 0xebc0aa88d9174a))) (q (q (w 0x18e471857b0fe2 0x231445180610fa1 0x18647788e30006 0x11241fb831d00c5) (w 0xf43f880610502 0x231201ec87106a2 0xf4001806183f2 0x221c09488d1125a)) (q (w 0x238c02388ef02aa 0x179201ec003118a 0x56c2b240478892 0xea42c2853b0fae) (w 0x72424484eb11b6 0x28dc2fb89170382 0x231401888ef13a6 0x23f4356894d0006)))) (q (q (q (w 0x1ac0ff40638d56 0xa04088814300b6 0x196316800300da 0x1943f88063020d) (w 0x234449681e90c5a 0x554443803d001e 0xc28e88c4807b 0x23f464c88f280c7)) (q (w 0x234449681070d56 0x231401e88b700c6 0x7fa01ec00302aa 0xa0408881190bd2) (w 0x3002031c19b06a2 0x17d40e381c312be 0x2d8c2a386f70d56 0x1ae183857b0312))) (q (q (w 0xfdc2c683170091 0x280461980250502 0x1ac3e882e518f6 0x23bc47388a30fe2) (w 0x231447183af0116 0x6dc62640498006 0x257c01080a080d7 0x1dbc3b3869911fa)) (q (w 0x724269859f0a86 0x9446d858d0a6e 0x30cc1f6844318be 0x12402d806b09d6) (w 0x228c47183af0af6 0x187400188c511ce 0x30ca010c08b11de 0x2642c28175043e)))))) (q (q (q (q (q (w 0x72407c8b1711b6 0x151c37b82850382 0x12618387d10312 0x1b541e983ab07b1) (w 0x92c0f5839315e2 0x28dc37f82ad0e4a 0x9446d81c90b02 0x31ec5008c3307da)) (q (w 0x1fc461a8049013a 0x23bc010855700ca 0x3c468892d0116 0x3a406c81551146) (w 0x3ac438835101be 0x221c00188c5007a 0x188c26a893a8043 0xc46283af048e))) (q (q (w 0x1a6422e855c8093 0x8ec3a585f50ee6 0xc1c270812d0f6e 0x196123844f0c46) (w 0x1943f88c6100d5 0x234449689710af6 0x228c47183af0092 0x3a406c815511ce)) (q (w 0xf4075887106a2 0x12bc45b8887118a 0x11a024c0030042 0x167c0c487d10502) (w 0xc1c270890b00aa 0x231445b8247089e 0x18c00340478006 0x127446880470fe2)))) (q (q (q (w 0x236c2c2853b15b6 0x22dc024862d025e 0x3ac43883510042 0xc462803d01b2) (w 0x32240034021910e 0xd1456b8ca8807b 0x21c4023c4ff01ca 0xc46280211016)) (q (w 0x39462389e88093 0xc46280211016 0x13fc1da405591c6 0x202c072817b060e) (w 0x23bc00188c50042 0x221c00788d10116 0x2b6c163800680c7 0x1e2c2853b145a))) (q (q (w 0x1c46d85810b41 0x121c4d68b250be6 0x23d447e891709f2 0x1aac1d483ab129a) (w 0x228c08488f70d5a 0x23bc30e80e511ce 0x221c00788d10116 0x18c3f880550092)) (q (w 0x2314010880b09fe 0x16b409940078006 0xf62c2803d0bca 0x6541d884bd03a1) (w 0x5cc24589171336 0x1ac44a688fd055a 0x1ae0e486ad0d56 0x112401e88db020e))))) (q (q (q (q (w 0x13fc00381810fa2 0x8440580e511ce 0x22c4778003118a 0xae4443800f11a2) (w 0x1fc402a85570092 0x106c01b400780c6 0xea445b88db089a 0x23dc5dd806b122a)) (q (w 0x5c40c08bd909fe 0xa0408882770fa2 0x18b403187f1000e 0x12415c80550aae) (w 0x8440580e511ce 0x22c4778003118a 0x1e443800f11a2 0x1e003866b003d))) (q (q (w 0x3e088836b1369 0x7e00580eb10d5 0x86003800301a1 0x19ac01ec01b118d) (w 0x1c001843a8093 0x18e62f808c80ab 0xc003804900a9 0x156031852c8093)) (q (w 0xba031c02108c9 0x3440b4402f912e 0x124003800b0006 0x2f4435406b8cd2) (w 0x1c00588cb1102 0x12ac017851a80db 0x7e442e88670c0e 0x124003800300da)))) (q (q (q (w 0x317c0468752805f 0x2de440387ed0956 0x327402380f11162 0x2204435801f050e) (w 0xbc0b488df1196 0x1c005804900d6 0x12ac6098530803f 0x218c27584ff085a)) (q (w 0x15ec12c88f7071a 0x11e0fc8867075e 0x1b4a02ac4ab00a9 0x23f44af822b04ea) (w 0x1ab43558683126e 0xf3408582a50722 0x32b42bf805510c6 0xc02380df01d2))) (q (q (w 0xebc2bd861d006a 0x1240fc886710da 0x2dcc3df4047800e 0x12ac02a87f90302) (w 0x10c4369406d82f2 0x24dc392822b07a2 0x23c4037c74f0ea2 0x1a0c3658197081e)) (q (w 0x4fc06f839100ca 0x113c12c83cd192e 0x219c023806d10c6 0x7e41d7885d10da) (w 0x5a430e801f0af6 0x2c0248035005e 0x7e5d5806b000e 0x1c00f82b900cd)))))))) (q (q (q (q (q (q (q (w 0x16d2023c671005f 0x232c4c1858b00ba 0x18a4005802f008e 0x1a023c007003e) (w 0x1dfc02ec01f05a6 0x15ec04040218042 0x20da033c88310ea 0x19c0bc805516e6)) (q (w 0x260c255858b10fe 0x18a4010805d10fa 0x11e0238007003e 0x1a02ac4470011) (w 0x11c02ec67100c6 0x863388020808f 0x4e0c78013073d 0x289c1ee85930491))) (q (q (w 0x11405d887704ea 0x1aac4a688fd12be 0x1874152810b0d5a 0x65a022c3af0af6) (w 0x103c03288f100de 0x1b2c07283af0af6 0xe441ac80450d06 0x96406f844f027e)) (q (w 0xde430e83cd0716 0xbc0b283cd0b2a 0x12dc30e801f000e 0xc02480210026) (w 0x1f7a001c05d008e 0x143c013400782f6 0xe00280028027 0x2200fc8a90161)))) (q (q (q (w 0x129407f402182ee 0x11622181f2805f 0x1fb2006c5090019 0x13a2023c8e50166) (w 0x84c43d4049827a 0x56001801480bb 0x222400282d711dd 0x1417388ee80c7)) (q (w 0x2342031c0630006 0x18c0028ae7007e 0xc2f7403f8122 0xfe031803f00cb) (w 0x6601f80050031 0xb4c0b440638846 0x6401e80630016 0xfc0684063807e))) (q (q (w 0x19ac00cc0630032 0x18e3348018807f 0x8628585050041 0x19e00181d50589) (w 0xb0c15f81dd0269 0x202c0bc851880d7 0x221c0f182190256 0x18c46880190cd6)) (q (w 0x2862036c005118a 0xdc23c84bf022e 0x1b4471862b142e 0x116403188d1094a) (w 0xde0018005118a 0x178c26085c50011 0x1ec140844919ae 0x2d40d4810d02a6))))) (q (q (q (q (w 0x1614033803f110e 0x7e4471853b0636 0x18c4688039006e 0xe600180cd000a) (w 0x229405381110095 0x1e4c26381210246 0x8429d858500ce 0x17fc2fd831b0172)) (q (w 0x741fb40218006 0x317a00ec7d10892 0xea422d4025804a 0x19ec33088f7112a) (w 0xa5c148404b81d6 0x29c06987930042 0x14ec2e385c501b6 0x86001831b0172))) (q (q (w 0x62403e804b0d55 0x740fc88e301d6 0x2e433488d10042 0x221c18d824f1016) (w 0xe43f885850cd6 0x6401b81f911c6 0x24b40128003000a 0x19ac33488d1049e)) (q (w 0xdc01c87f10032 0x23fc0354019800a 0x7615c80350dca 0x221c010c003059d) (w 0x14438803f004b 0xde04880198032 0x6401b84c510f5 0x220201bc003007e)))) (q (q (q (w 0x6400581f9098a 0xde01f80370006 0xfc01b84c510b9 0x6201bc0030032) (w 0x6601b80030a7a 0xde082847d0e09 0xec4438065127d 0x329c4444039800a)) (q (w 0xe400184c50ce2 0xc26240398cd2 0xfe00181b28077 0x31a025c0030199) (w 0xc0fe40638006 0x19e00180ce80cb 0xada035c0030529 0xc16a406d8006))) (q (q (w 0x1c6001853c80df 0x38203ac00301b5 0xc19140778006 0x1ee00180c080f3) (w 0x40203fc0030649 0xc19340818006 0x2360018364810f 0xca048c00306dd)) (q (w 0xc08640338006 0x2660018456812f 0x124204dc00308e1 0xc653409d8006) (w 0x2860018116813f 0x502051c0030525 0xc0a440a58006 0x2c600180b6815b)))))) (q (q (q (q (q (w 0x13a059c00301ed 0xc18d404f8006 0x2ee00180c2816f 0x32205ac0030169) (w 0xc02140bd8006 0xe00180108087 0x7d2008c00511a1 0x3062b38bd31356)) (q (w 0x234401d84f3024d 0x1bea061c039000a 0xb6a062c803090a 0x2ba063c35f04d2) (w 0x31c06140bd817a 0xc60188238818f 0x32606380190499 0x6425b80d1037d))) (q (q (w 0x31e06380c90cd6 0x78c0718c3f0895 0x3ec02d87928193 0x170c13482c301b2) (w 0x9c3c940cb8a12 0x2bc2fe86090bce 0xa4039855314d6 0xdd405c85ad0656)) (q (w 0x136410181c104ce 0x9a42bd81e30032 0x14242e1807b016a 0xdd43e1800e804f) (w 0x240435980cb066a 0x2d401386d70dbe 0x3e28481e30aae 0x80c0c481e714ad)))) (q (q (q (w 0x1b844af810b09b2 0x282c3a587410d6a 0x239c15e85f7051a 0x28a013c57b03c6) (w 0x4941c880170d9e 0x24dc15686b308d6 0x5e38387090e16 0x1b340c4802b0145)) (q (w 0x80c11086910de2 0xa62bd81e309b2 0x4942f9829b03e1 0x24dc4af86b31416) (w 0xa436c86d70dbe 0x5c01383410686 0x24b400787f109c2 0x78c2bd80c91016))) (q (q (w 0x239c01c80350a7e 0x221c01688ef0c36 0x6400288b7018e 0x1442007c0c304d2) (w 0x6dc299882d091e 0x541178443108e 0x6a406085c7014e 0x161405b853b016a)) (q (w 0x9a4471862b0efa 0x5e1a28a78802b 0x1d41ba85d30a5d 0x161429d8c2b0ace) (w 0x9e13488e30c56 0x6240ba80d9006d 0x76c63d87d10abe 0x24b428480b9004e))))) (q (q (q (q (w 0x1fc427080171016 0x238c05b877d002a 0x23bc30d8039001e 0x22dc0638887005a) (w 0x30c1348019000a 0xc4000805c801f 0x7e443d40018032 0x5401d8060802b)) (q (w 0x56063800f0002 0x5e440800b139d 0x1f442de844919a9 0x1aac3d98bd90cca) (w 0x13fc5e48ad7092e 0x202a013c0eb068a 0x74c0d4802718c6 0x238c22782150b0a))) (q (q (w 0x186c31e88c5095e 0x64295802d096e 0x6400a80170076 0x30c063800f0002) (w 0x9a400288708003 0x3e01c800110ce 0x19ac00ac03b10b9 0x181c239887310e2)) (q (w 0x60008019001e 0x22da007c30d11dd 0x238a00bc8790076 0x2a12013c8810076) (w 0x146204029958e 0x3609e800c8057 0x17240588a1b0599 0x180c320809104c2)))) (q (q (q (w 0x1ac58682ab014a 0x11242f080010c5e 0x16a413382710fa2 0xde5e68a6a8063) (w 0x7044a78a45007e 0xc41b3820505e2 0x16a40358019067e 0xab402788e30af6)) (q (w 0x42c35987150d62 0x32018c0010086 0xaac3e8806f0342 0x36000804f04e2) (w 0x2cc040894f006d 0x704024820f00de 0x34101820503b6 0x1ac415680311016))) (q (q (w 0x16a465a810b0af6 0x6400288e311de 0x4021804f00d6 0x152006c66b0056) (w 0x32015c0ab0882 0x12da006c00100e2 0x19ac006801904be 0x92006c00100e2)) (q (w 0x1c40068001000a 0x19c05740018002 0x2ec05e400d80c6 0xe5c4c5868e8033) (w 0xc2417c86ea804b 0x1401988d08063 0x15cc0a340338002 0xf201bc95f0e4a))))))) (q (q (q (q (q (q (w 0x27c02640398b36 0xcc01d80330ce2 0x11642538078807b 0xf41e040438066) (w 0x23400980188093 0x3140e0806d16aa 0x21c004838f0d3a 0x78c02488d30136)) (q (w 0x232c313807110ce 0x22b430f80330016 0xf443e88c90086 0x19432d40138002) (w 0xdfc0a784790b5e 0x2a6a021c459094e 0x71426784df075a 0x1a7444684c9072a))) (q (q (w 0x232430f838f147a 0x40f187e91126 0x12402188ac8093 0x234c062890301b2) (w 0x232c19d81e30cd6 0x4c24f80330016 0xda009c03d10fa 0x1aac35884cf09be)) (q (w 0x1c44334037911a 0xec019803d0026 0x4e01980390066 0x120406840338252) (w 0x19a401989ed0026 0xe401d80328073 0x438888dc8067 0xcc20e80128073)))) (q (q (q (w 0xcc008401398ce 0xa2008c0130076 0x28bc0d087cb04e2 0x261c2b88a75100a) (w 0xacc2548b9503c6 0x21fc45e800511b6 0x4e0008011005a 0x2354005800511b5)) (q (w 0x236a009c0010026 0x4c434800500e2 0xe2009c00111ba 0x101a009c0130902) (w 0x4c00288db0076 0x24c00440138002 0x222014c051010e 0xa416d403394de))) (q (q (w 0xaa01cc02d0572 0x2494020808f04f2 0x2c04202800d035a 0x2cbc095825500ee) (w 0x11643128bed1682 0x2772006c0010276 0x60c19d852b1326 0x1294006403d81c6)) (q (w 0x2c3538046801b 0x10600885150fe2 0x2fc147826d0601 0x23d44808715004a) (w 0x1ab435586b3126e 0xf430f8041121a 0x5540c180e3001a 0x3c19d8039005a))))) (q (q (q (q (w 0x9600080110a2a 0xde0858a3d006d 0x1ffc1c788070c3e 0x1f540dc800d0016) (w 0xf628a800f1016 0x1f1413880330405 0x12a403481e30342 0xce28488b70a56)) (q (w 0xd9c20682710d35 0x133c26f83cf1042 0x2234392871505e2 0xe3c35886b302a2) (w 0x239c3f884cb0216 0x10e25480fe8083 0x142401780330082 0xcec01c8025007a))) (q (q (w 0x14007802d0026 0xae401a80110a2a 0xce04f8886804b 0x14007802d004a) (w 0xb7a012c0110a2a 0x1b401488b70152 0xcfc0204029812a 0x1454451880b116e)) (q (w 0xda016c0130022 0x218c3ee861f1376 0x2c038886b006a 0xa40dc800d005a) (w 0xd7c28a800f0026 0x1af2006c0010022 0x7141e788e3075a 0x1dc0b38725162e)))) (q (q (q (w 0x133c26f833d066e 0x1040a886ad0d62 0x3f41c7810b111a 0x1fc426588b700d6) (w 0x4428a88a310e2 0x7c01780430026 0x1454007800d0a12 0xec045400d8022)) (q (w 0x941b0800d0066 0x4428a8005001e 0x6e00d88c4801b 0x3c00d85810019) (w 0x1400980110a2a 0x6ea007c66b001b 0x2ad433280850106 0x23d436087af02ba))) (q (q (w 0x14a435686ab09d6 0x2d1c1c487390206 0x138c268864b1682 0xd400986190c7a) (w 0x11641a280e30572 0x6e0008011094a 0x57c0ee803102f9 0x240435d844b0a02)) (q (w 0x1aac35786b907f6 0xae401a81030d5a 0x5e400d834501c6 0x15c09587f10fa2) (w 0x4c00888e7015a 0x17dc510401b9016 0x1aac49b8901105e 0x38c084801f8d5a)))))) (q (q (q (q (q (w 0x38c00f8106804b 0x221c405801b116e 0x14009800d001e 0x1c940d388d88037) (w 0x554098810b0d62 0x1fc4270888c803f 0x3ea00fc38f003e 0x17ec00c80f516ce)) (q (w 0x46c2f3809717e2 0x68c02d800908be 0x6628485c3016a 0x624014cc7b0fa1) (w 0x22dc00f80190fe2 0x221c00d85090432 0x140098011001e 0x19ac00b4019801a))) (q (q (w 0x7e33587fa8037 0x14009801b004a 0x47c004401b8076 0x6c0bc88371462) (w 0x12a401d800d015a 0x26008801900a2 0x19ac3558589004d 0x7c07183450206)) (q (w 0x2c01d800d000a 0x1c3fd401b8032 0xec004801b0372 0x2c3c2f040078032) (w 0x2243b9826711ea 0xe2433580271502 0x1084050897708f6 0x197414c81610752)))) (q (q (q (w 0x44313800b0c32 0x5c27088568013 0x5e4004866b1822 0x1c0aa850900d2) (w 0x4c00880190076 0xd6a003c00d000a 0x1c438800d0042 0x1c402c4009800a)) (q (w 0x1c00680090076 0x1c2c08012800f 0x2314007843a800f 0x762003c007000a) (w 0x54c001803f046e 0xb6a001c0010096 0x1834001400986be 0x40d480b500fe))) (q (q (w 0xc12787f08007 0x221c43880070022 0x36002880b0012 0x17d43a087670f55) (w 0x22dc22781fb15ae 0x202c27f8345001a 0x23bc43880070026 0x4400488870116)) (q (w 0x1f34438400d800a 0x732007c005000e 0x741ac85f50b46 0x24041ee80ed057e) (w 0x1aac0f088f507f6 0x62403e89030d5a 0xa42c0861901d6 0x3c27584fd09ee))))) (q (q (q (q (w 0x23bc45188e70026 0x3400187f10116 0x21c40088009110e 0x23fa007c005000e) (w 0x11541d583fb00be 0x245447b86ad0be6 0x1c075818900fa 0x2ba2009c0130b02)) (q (w 0xfdc03a85c700a6 0x40d184490502 0x1f443308012802f 0x238c0078335002e) (w 0x120400180610fe2 0x1c43888a311ce 0x221c006808b11de 0xe00880050012))) (q (q (w 0x340d1848118e1 0xc0088009110e 0x27d2001c007000a 0x1400380030042) (w 0x41ae86068007 0x8c01581ac800b 0xe9453e850b084e 0x11fc2d785d701a6)) (q (w 0x14cc294891908f2 0x83404c804500ca 0x12ac04e878b0f6a 0x44001856b0002) (w 0x1406b400186be 0x120400880010cd6 0x2202000c003000e 0x5400581f90076)))) (w 0x1c40008003000e 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h20 h36 h44 h59 h63 h64 h92 h110 h120 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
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
  have good : Claims4 f s2676425 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u20 (R Z1013 u4 4) 20) u28 28),(R u101 Z1935 101),(R u121 Z2938 121)⟩,⟨⟨Z305,Z4072,Z305,Z305⟩,(R u120 Z1228 120),Z2170,Z3319⟩,⟨(R Z559 u76 76),Z1514,(R u63 Z2402 63),Z3569⟩,⟨(R u12 Z782 12),(R u101 (R u65 Z1692 65) 101),(R u36 (R u20 Z2663 20) 36),Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3995,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R u57 Z2955 57)⟩,⟨⟨Z373,Z4093,Z373,Z373⟩,Z1288,Z2221,Z3373⟩,⟨Z657,Z1542,(R Z2457 u44 44),Z3652⟩,⟨Z812,Z1758,Z2770,Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u120 Z2047 120),(R u121 Z3137 121)⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2317 101),Z3460⟩,⟨Z705,(R u63 Z1566 63),Z2562,Z3707⟩,⟨Z883,Z1811,(R u63 Z2824 63),Z3903⟩⟩,⟨⟨⟨Z262,Z4052,Z262,Z262⟩,(R u85 Z1170 85),(R u121 Z2106 121),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u12 Z517 12),Z4149,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u85 Z1475 85),Z2348,Z3515⟩,⟨Z752,(R u64 Z1615 64),Z2636,Z3764⟩,⟨(R u20 Z944 20),(R u101 Z1890 101),(R (R u120 Z2909 120) u128 128),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),(R Z1957 u110 110),(R u121 Z2942 121)⟩,⟨⟨(R Z323 u5 5),Z4077,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1242 57),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),Z1520,Z2415,Z3577⟩,⟨(R u12 Z788 12),Z1712,(R u120 Z2678 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),(R u101 Z2000 101),(R u121 Z3029 121)⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,(R (R Z1312 u10 10) u28 28),Z2255,Z3401⟩,⟨(R Z666 u69 69),Z1546,(R (R Z2482 u110 110) u128 128),Z3660⟩,⟨Z819,Z1765,(R u120 Z2790 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4037,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u120 Z2057 120),Z3158⟩,⟨⟨Z502,Z4133,Z502,Z502⟩,(R u92 Z1373 92),Z2330,Z3470⟩,⟨Z718,Z1574,Z2579,Z3713⟩,⟨(R u20 Z898 20),(R u36 Z1819 36),(R u120 Z2842 120),Z3909⟩⟩,⟨⟨⟨Z284,Z4057,Z284,Z284⟩,(R u20 Z1187 20),(R Z2138 u44 44),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u12 Z521 12),Z4157,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1488 85),Z2355,Z3524⟩,⟨Z764,(R u92 Z1633 92),Z2643,Z3776⟩,⟨Z956,(R u101 Z1898 101),(R u57 Z2917 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u57 Z2947 57)⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,(R u57 Z1254 57),Z2198,Z3334⟩,⟨Z621,Z1532,(R Z2429 u127 127),Z3615⟩,⟨(R u12 Z794 12),(R u36 Z1727 36),(R u37 (R u21 Z2716 21) 37),Z3839⟩⟩,⟨⟨⟨Z87,Z4003,Z87,Z87⟩,(R u85 Z1104 85),(R u36 Z2018 36),Z3052⟩,⟨⟨Z405,Z4117,Z405,Z405⟩,(R u92 Z1326 92),(R (R Z2274 u76 76) u100 100),Z3436⟩,⟨Z671,Z1551,(R Z2486 u128 128),Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),(R u120 Z2794 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1154,(R u57 Z2070 57),Z3193⟩,⟨⟨(R Z506 u76 76),Z4138,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u92 Z1424 92),Z2339,Z3500⟩,⟨(R Z722 u110 110),Z1585,(R Z2591 u122 122),Z3721⟩,⟨Z908,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R u120 Z2889 120),Z3915⟩⟩,⟨⟨⟨Z289,Z4062,Z289,Z289⟩,(R u20 Z1199 20),(R Z2142 u10 10),(R u64 (R u63 Z3274 63) 64)⟩,⟨Z532,Z1500,Z2389,Z3545⟩,⟨Z773,(R u92 Z1644 92),Z2647,Z3784⟩,⟨Z981,(R u37 Z1907 37),(R u57 Z2925 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R u57 Z2951 57)⟩,⟨⟨(R Z349 u69 69),Z4088,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),Z2217,Z3339⟩,⟨Z647,Z1538,(R u64 Z2449 64),Z3620⟩,⟨Z805,Z1737,(R u101 (R u85 Z2742 85) 101),Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4008,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u36 Z2029 36),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4122,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,(R u37 Z2284 37),Z3452⟩,⟨(R Z697 u10 10),Z1559,Z2511,Z3689⟩,⟨(R u85 (R u65 Z862 65) 85),Z1791,Z2798,Z3897⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4047,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,(R u85 Z1166 85),(R u121 Z2093 121),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),Z2344,Z3509⟩,⟨Z740,(R Z1601 u127 127),(R Z2615 u59 59),Z3747⟩,⟨(R Z932 u84 84),(R u37 Z1879 37),(R u120 Z2901 120),Z3942⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4068,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 Z1218 120),(R (R Z2166 u110 110) u122 122),(R u64 Z3283 64)⟩,⟨Z555,Z1510,Z2395,Z3563⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R u20 Z2656 20),Z3792⟩,⟨(R u20 Z990 20),(R u37 Z1913 37),(R (R u57 Z2929 57) u59 59),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3972,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u20 (R Z1014 u4 4) 20) u28 28),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z308,Z4073,Z308,Z308⟩,(R Z1229 u84 84),Z2188,Z3321⟩,⟨(R (R u12 (R (R Z586 u4 4) u10 10) 12) u28 28),Z1517,Z2409,Z3570⟩,⟨(R u12 Z783 12),(R u101 (R u65 Z1698 65) 101),(R u36 (R u20 Z2667 20) 36),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3996,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R u57 Z2956 57)⟩,⟨⟨(R Z375 u4 4),Z4097,(R Z375 u4 4),(R Z375 u4 4)⟩,(R (R Z1309 u10 10) u28 28),Z2222,Z3388⟩,⟨Z660,Z1543,Z2468,Z3653⟩,⟨Z813,(R Z1760 u100 100),Z2771,Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u120 Z2051 120),(R u121 Z3138 121)⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2320 101),Z3463⟩,⟨Z709,(R u63 Z1571 63),Z2563,Z3708⟩,⟨(R u20 Z894 20),(R Z1813 u100 100),(R Z2829 u56 56),Z3905⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4054,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1171 85),(R u121 Z2109 121),(R u63 Z3227 63)⟩,⟨⟨(R u12 Z518 12),Z4151,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u85 Z1481 85),Z2349,Z3517⟩,⟨Z753,(R u64 Z1622 64),Z2639,Z3773⟩,⟨(R u20 Z945 20),(R u101 Z1891 101),(R (R u120 Z2910 120) u128 128),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1057 21),Z1958,(R u121 Z2943 121)⟩,⟨⟨(R Z326 u5 5),Z4081,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1245 57),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨(R (R (R u12 (R (R Z591 u4 4) u10 10) 12) u28 28) u44 44),Z1527,Z2417,Z3578⟩,⟨(R u12 Z789 12),(R u36 Z1723 36),(R u120 Z2684 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),Z2009,(R u121 Z3039 121)⟩,⟨⟨Z402,Z4114,Z402,Z402⟩,(R (R Z1314 u10 10) u28 28),Z2261,Z3432⟩,⟨(R Z668 u69 69),Z1547,(R Z2483 u110 110),Z3661⟩,⟨Z823,(R u36 Z1770 36),(R u120 Z2791 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1141 21),(R Z2059 u100 100),(R u64 Z3172 64)⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,(R u92 Z1375 92),Z2333,Z3471⟩,⟨(R Z719 u110 110),Z1580,Z2586,Z3715⟩,⟨(R u20 Z899 20),(R (R u36 Z1839 36) u44 44),Z2851,Z3910⟩⟩,⟨⟨⟨Z286,Z4058,Z286,Z286⟩,(R u20 Z1188 20),(R (R Z2139 u10 10) u44 44),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u12 Z522 12),Z4158,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1490 85),Z2382,Z3525⟩,⟨Z765,(R u92 Z1637 92),Z2644,Z3780⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),(R u57 Z2918 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u37 Z1970 37),(R u57 Z2948 57)⟩,⟨⟨Z335,Z4085,Z335,Z335⟩,Z1256,Z2201,Z3335⟩,⟨Z622,Z1533,(R Z2432 u127 127),Z3616⟩,⟨(R u12 Z795 12),(R u36 Z1728 36),(R u37 (R u21 Z2719 21) 37),Z3840⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4004,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1106 85),(R u36 Z2022 36),(R (R (R Z3076 u28 28) u44 44) u59 59)⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,(R u92 Z1328 92),(R (R Z2275 u76 76) u100 100),Z3437⟩,⟨Z681,Z1552,(R (R Z2487 u110 110) u128 128),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),(R u120 Z2795 120),Z3885⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u85 Z1156 85),(R u57 Z2074 57),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z508 u76 76),Z4139,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u92 Z1427 92),Z2340,Z3501⟩,⟨(R Z723 u110 110),Z1587,(R Z2592 u122 122),Z3722⟩,⟨Z927,(R (R u36 (R Z1844 u4 4) 36) u44 44),(R u120 Z2895 120),Z3916⟩⟩,⟨⟨⟨Z290,Z4063,Z290,Z290⟩,(R Z1206 u56 56),(R (R Z2143 u10 10) u44 44),(R u64 Z3276 64)⟩,⟨Z550,Z1501,(R u63 Z2390 63),Z3546⟩,⟨Z774,Z1646,(R u36 Z2650 36),Z3786⟩,⟨Z982,(R u37 Z1908 37),(R u57 Z2926 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3990,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,(R u85 Z1069 85),(R u101 Z1987 101),(R u57 Z2952 57)⟩,⟨⟨(R Z352 u69 69),Z4089,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1274 121),Z2218,Z3340⟩,⟨Z648,Z1539,Z2450,Z3635⟩,⟨Z806,Z1755,(R u101 (R u85 Z2745 85) 101),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4011,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1110 85),(R Z2035 u56 56),Z3105⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1358,(R u37 Z2287 37),Z3454⟩,⟨Z698,(R u63 Z1560 63),(R u121 Z2516 121),Z3690⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,Z2804,Z3899⟩⟩,⟨⟨⟨Z247,Z4048,Z247,Z247⟩,(R u85 Z1167 85),(R u121 Z2096 121),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u12 Z513 12),Z4145,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u92 (R (R Z1445 u76 76) u84 84) 92),Z2345,Z3510⟩,⟨Z747,(R Z1603 u127 127),(R Z2616 u59 59),Z3749⟩,⟨Z936,(R u37 Z1885 37),(R (R u120 Z2906 120) u128 128),Z3944⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4069,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,(R Z2167 u122 122),(R u64 (R Z3290 u56 56) 64)⟩,⟨Z556,Z1511,(R u63 Z2398 63),Z3564⟩,⟨(R u12 Z778 12),(R u37 (R u1 Z1672 1) 37),(R u36 (R u20 Z2657 20) 36),Z3810⟩,⟨(R u20 Z993 20),Z1931,(R u121 Z2935 121),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3973,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u20 (R Z1015 u4 4) 20) u28 28),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z309,Z4074,Z309,Z309⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1518,Z2412,Z3572⟩,⟨(R u12 Z784 12),(R u101 (R u65 Z1703 65) 101),(R u120 Z2674 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3997,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R u101 Z1998 101),(R u121 Z3027 121)⟩,⟨⟨(R Z376 u4 4),Z4098,(R Z376 u4 4),(R Z376 u4 4)⟩,(R Z1310 u28 28),Z2250,Z3395⟩,⟨Z663,Z1544,Z2470,Z3656⟩,⟨Z817,(R Z1761 u100 100),(R Z2776 u56 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),Z2052,(R u121 Z3150 121)⟩,⟨⟨Z492,Z4130,Z492,Z492⟩,(R u92 Z1369 92),(R u101 Z2322 101),Z3465⟩,⟨Z711,(R u63 Z1572 63),Z2565,Z3710⟩,⟨(R u20 Z896 20),(R Z1814 u100 100),(R u120 Z2838 120),Z3907⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4055,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1180,Z2112,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u12 Z519 12),Z4152,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u85 Z1482 85),Z2352,Z3519⟩,⟨Z757,(R u64 Z1626 64),Z2641,Z3774⟩,⟨(R u20 Z946 20),(R u101 Z1894 101),(R (R u120 Z2911 120) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3979,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨Z331,Z4082,Z331,Z331⟩,(R u57 Z1248 57),(R Z2196 u59 59),Z3328⟩,⟨Z618,Z1529,Z2421,Z3579⟩,⟨(R u12 Z790 12),(R u36 Z1724 36),(R (R Z2697 u84 84) u100 100),Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1102,Z2011,(R u121 Z3040 121)⟩,⟨⟨Z403,Z4115,Z403,Z403⟩,(R u92 Z1315 92),(R (R Z2271 u76 76) u100 100),Z3433⟩,⟨(R Z669 u69 69),Z1548,(R (R Z2484 u110 110) u128 128),Z3663⟩,⟨(R Z824 u76 76),(R u36 Z1771 36),(R u120 Z2792 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),Z2064,(R u64 Z3174 64)⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,Z1393,Z2335,Z3488⟩,⟨(R Z720 u110 110),Z1582,(R Z2588 u122 122),Z3716⟩,⟨Z902,(R (R u36 (R Z1840 u4 4) 36) u44 44),(R Z2858 u127 127),Z3911⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,(R u20 Z1193 20),(R (R Z2140 u10 10) u44 44),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,(R u85 Z1493 85),(R u63 Z2385 63),Z3528⟩,⟨Z771,(R u92 Z1638 92),Z2645,Z3782⟩,⟨Z979,Z1905,(R u57 Z2923 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R u37 Z1971 37),(R u57 Z2949 57)⟩,⟨⟨Z343,Z4086,Z343,Z343⟩,(R u121 Z1265 121),Z2203,Z3337⟩,⟨(R Z642 u5 5),Z1536,Z2435,Z3618⟩,⟨(R u12 Z796 12),Z1729,(R u37 (R u21 Z2720 21) 37),Z3841⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4006,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1107 85),(R u36 Z2024 36),(R u92 Z3088 92)⟩,⟨⟨(R Z429 u10 10),Z4119,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1331,Z2276,Z3439⟩,⟨Z687,Z1553,Z2488,Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2796,Z3886⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4044,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u85 Z1157 85),(R u57 Z2076 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z509 u76 76),Z4141,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u92 Z1433 92),Z2341,Z3505⟩,⟨Z724,Z1591,(R Z2593 u122 122),Z3724⟩,⟨Z929,(R u37 Z1873 37),(R u120 Z2897 120),Z3940⟩⟩,⟨⟨⟨Z291,Z4065,Z291,Z291⟩,Z1216,Z2158,(R u64 Z3277 64)⟩,⟨Z551,Z1506,(R u63 Z2392 63),Z3559⟩,⟨Z775,(R Z1656 u128 128),(R u20 Z2651 20),Z3789⟩,⟨(R Z983 u84 84),(R u37 Z1910 37),(R u57 Z2927 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3991,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R u57 Z2953 57)⟩,⟨⟨Z353,Z4090,Z353,Z353⟩,(R u121 Z1277 121),Z2219,Z3341⟩,⟨Z651,Z1540,(R u64 Z2451 64),Z3644⟩,⟨Z807,Z1756,(R u101 (R u85 Z2746 85) 101),Z3861⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4012,(R Z113 u4 4),(R Z113 u4 4)⟩,(R u85 Z1111 85),(R u120 Z2045 120),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2291 37),Z3456⟩,⟨Z700,(R u63 Z1562 63),Z2537,Z3694⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,Z2806,Z3901⟩⟩,⟨⟨⟨Z258,Z4050,Z258,Z258⟩,(R u85 Z1168 85),(R u121 Z2100 121),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u12 Z515 12),Z4146,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u92 (R (R Z1446 u76 76) u84 84) 92),Z2346,Z3512⟩,⟨Z749,(R Z1605 u127 127),(R Z2618 u59 59),Z3756⟩,⟨(R u20 Z941 20),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2907 120) u128 128),Z3945⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4070,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1223 120),(R (R Z2168 u110 110) u122 122),Z3317⟩,⟨Z557,Z1512,(R u63 Z2399 63),Z3566⟩,⟨Z779,(R u37 (R u1 Z1677 1) 37),(R u36 Z2661 36),Z3811⟩,⟨(R (R u20 (R Z1010 u4 4) 20) u28 28),(R u101 Z1932 101),(R u121 Z2936 121),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1046 21),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨Z318,Z4076,Z318,Z318⟩,(R u57 Z1239 57),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨(R (R (R u12 (R (R Z589 u4 4) u10 10) 12) u28 28) u44 44),Z1519,Z2413,Z3574⟩,⟨Z787,(R u101 (R u65 Z1704 65) 101),Z2675,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u101 Z1999 101),(R u121 Z3028 121)⟩,⟨⟨(R Z378 u4 4),Z4099,(R Z378 u4 4),(R Z378 u4 4)⟩,(R (R Z1311 u10 10) u28 28),Z2252,Z3399⟩,⟨(R Z665 u69 69),Z1545,Z2479,Z3658⟩,⟨Z818,(R Z1762 u100 100),(R Z2777 u56 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1131 21),(R u120 Z2053 120),(R Z3155 u127 127)⟩,⟨⟨Z495,Z4131,Z495,Z495⟩,(R u92 Z1372 92),(R Z2325 u110 110),Z3467⟩,⟨Z714,(R u63 Z1573 63),Z2567,Z3712⟩,⟨(R u20 Z897 20),(R Z1815 u100 100),(R u120 Z2839 120),Z3908⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4056,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1182,Z2117,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u12 Z520 12),Z4156,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u85 Z1487 85),Z2353,Z3521⟩,⟨Z763,(R Z1627 u28 28),Z2642,Z3775⟩,⟨Z954,(R u101 Z1895 101),(R u57 Z2916 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z332,Z4083,Z332,Z332⟩,(R u57 Z1251 57),Z2197,Z3331⟩,⟨Z619,Z1530,Z2426,Z3608⟩,⟨Z793,(R u36 Z1726 36),(R u37 (R u21 Z2710 21) 37),Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u36 Z2016 36),(R u121 Z3041 121)⟩,⟨⟨Z404,Z4116,Z404,Z404⟩,(R u92 Z1325 92),(R (R Z2273 u76 76) u100 100),Z3434⟩,⟨(R Z670 u69 69),Z1549,(R (R Z2485 u110 110) u128 128),Z3665⟩,⟨Z830,(R u36 Z1773 36),(R u120 Z2793 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1145 21),(R u57 Z2067 57),Z3183⟩,⟨⟨Z505,Z4136,Z505,Z505⟩,(R u92 Z1421 92),Z2336,Z3495⟩,⟨(R Z721 u110 110),Z1584,(R Z2589 u122 122),Z3718⟩,⟨Z903,(R (R u36 (R Z1842 u4 4) 36) u44 44),(R u120 Z2888 120),Z3912⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R u20 Z1194 20),(R (R Z2141 u10 10) u44 44),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z531,Z4165,Z531,Z531⟩,Z1496,(R u63 Z2388 63),Z3539⟩,⟨Z772,(R u92 Z1643 92),Z2646,Z3783⟩,⟨Z980,(R u37 Z1906 37),(R u57 Z2924 57),Z3955⟩⟩⟩,⟨⟨⟨⟨Z35,Z3987,Z35,Z35⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R u57 Z2950 57)⟩,⟨⟨Z346,Z4087,Z346,Z346⟩,(R u121 Z1268 121),Z2211,Z3338⟩,⟨Z645,Z1537,(R u64 Z2443 64),Z3619⟩,⟨Z801,Z1732,(R u101 (R u85 Z2736 85) 101),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4007,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),Z2026,(R u92 Z3098 92)⟩,⟨⟨(R u65 Z434 65),Z4121,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1339 u122 122),(R u37 Z2278 37),Z3447⟩,⟨(R Z694 u10 10),(R u63 Z1557 63),(R u57 Z2490 57),Z3672⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2797,Z3888⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4045,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z511 u76 76),Z4142,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),Z2342,Z3508⟩,⟨Z735,Z1596,Z2594,Z3746⟩,⟨(R Z930 u84 84),(R u37 Z1875 37),(R u120 Z2898 120),Z3941⟩⟩,⟨⟨⟨Z293,Z4066,Z293,Z293⟩,(R u120 Z1217 120),(R (R Z2164 u110 110) u122 122),(R u64 Z3280 64)⟩,⟨Z554,Z1507,(R u63 Z2394 63),Z3560⟩,⟨Z776,Z1659,(R u36 Z2655 36),Z3791⟩,⟨(R Z985 u84 84),(R u37 Z1911 37),(R u57 Z2928 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3992,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R u101 Z1995 101),(R u57 Z2954 57)⟩,⟨⟨Z369,Z4092,Z369,Z369⟩,Z1282,Z2220,Z3372⟩,⟨Z654,Z1541,(R u64 Z2455 64),Z3651⟩,⟨Z811,Z1757,Z2753,Z3862⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4013,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1112 85),Z2046,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2313 101),Z3458⟩,⟨Z702,(R u63 Z1563 63),Z2541,Z3696⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,(R u63 Z2823 63),Z3902⟩⟩,⟨⟨⟨Z261,Z4051,Z261,Z261⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u12 Z516 12),Z4148,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1447,Z2347,Z3514⟩,⟨Z751,Z1606,Z2630,Z3763⟩,⟨(R u20 Z943 20),(R u101 Z1889 101),(R u120 Z2908 120),Z3946⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4071,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1224 120),(R (R Z2169 u110 110) u122 122),Z3318⟩,⟨Z558,Z1513,(R u63 Z2401 63),Z3568⟩,⟨Z781,(R u37 (R u1 Z1678 1) 37),(R u20 Z2662 20),Z3813⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 Z1934 101),(R u121 Z2937 121),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
