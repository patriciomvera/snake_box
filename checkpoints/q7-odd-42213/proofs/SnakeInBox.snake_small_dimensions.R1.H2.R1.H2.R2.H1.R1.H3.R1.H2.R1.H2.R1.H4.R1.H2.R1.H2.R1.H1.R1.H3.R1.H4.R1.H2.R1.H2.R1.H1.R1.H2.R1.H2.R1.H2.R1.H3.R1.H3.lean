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
private def s2676425 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 98967321215016) (lf 548869) (lf 548869)) (lf 11879653543) (lf 14966989007) (lf 1117028512710705334)) (node (node (lf 96217938927759) (lf 16912449603) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766697) (lf 136904298930389) (lf 3359007)) (node (lf 102815008792731) (lf 1548349) (lf 1876069) (lf 3375445)) (node (lf 864779649745649808) (lf 6778560517) (lf 15906676941) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 15101206735) (lf 114852565098911132447113276)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 68725987057749) (lf 3506473)) (node (lf 103914654638235) (lf 139101174472885) (lf 13208364209916567371814) (lf 3391845)) (node (lf 55528088969221) (lf 56630687948871) (lf 1076488969238724782) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 14698602707) (lf 991297)) (node (node (lf 3691175955) (lf 16644923512) (lf 3691175955) (lf 3691175955)) (lf 1396146124410372118) (lf 52232909938719) (lf 3473717)) (node (lf 122606352326807) (lf 4228309039) (lf 66527500754985) (lf 3482023)) (node (lf 8412526040113556504708) (lf 1477237857751433224) (lf 1007667) (lf 123155906297886))) (node (node (node (lf 92368641532036) (lf 136352327729216) (lf 92368641532036) (lf 92368641532036)) (lf 16040452263) (lf 1540282755446358038) (lf 3416479)) (node (lf 100615985488007) (lf 16711688361) (lf 53332555735073) (lf 3342663)) (node (lf 4362346525) (lf 12953559217) (lf 1117020816129425576) (lf 3416479)) (node (lf 127004935774343) (lf 7315497029) (lf 8389599349) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 15637815465) (lf 16040714439) (lf 16712016089)) (node (node (lf 113810124955783) (lf 125358553464916) (lf 113810124955783) (lf 113810124955783)) (lf 11879686289) (lf 136354476007636) (lf 3326241)) (node (lf 102815008776339) (lf 68723839311925) (lf 107598678076773038304034852) (lf 3359063)) (node (lf 417827) (lf 117111747289221) (lf 15906480301) (lf 136349106503696))) (node (node (node (lf 882795696314450053) (lf 123157382692916) (lf 882795696314450053) (lf 882795696314450053)) (lf 4094009381) (lf 123709085556881) (lf 16980590780)) (node (node (lf 434195) (lf 15772418144) (lf 434195) (lf 434195)) (lf 12282388627) (lf 68725718556701) (lf 3244331)) (node (lf 103364831715482) (lf 103915996946589) (lf 131407143297191) (lf 3359079)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 15906709681) (lf 10469859356))) (node (node (node (lf 1122313) (lf 15772074038) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1744981) (lf 8389402689)) (node (lf 5838725143) (lf 12819292327) (lf 123710025195679) (lf 3424567)) (node (lf 8191075032088930599054) (lf 106115691372719) (lf 7047258153) (lf 3539315)) (node (lf 30239321546759) (lf 12175328519692063703106) (lf 13651140117477859147826) (lf 138549069316126))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 122610110882003) (lf 3383707)) (node (lf 963870385950048390) (lf 136352328220840) (lf 123710025179297) (lf 3457353)) (node (lf 6510092321) (lf 565315) (lf 876643) (lf 3506559)) (node (lf 127005875298439) (lf 15906513101) (lf 8389566565) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 125355600674856) (lf 1597575) (lf 1597575)) (lf 876603) (lf 16040714383) (lf 8389615675)) (node (node (lf 44533509529617) (lf 136353669906516) (lf 44533509529617) (lf 44533509529617)) (lf 7084346957107568115856) (lf 14967070875) (lf 3326245)) (node (lf 837756402579759250) (lf 106115557187765) (lf 1062977070778040516) (lf 3539287)) (node (lf 1466531) (lf 954875284410613892) (lf 1957999) (lf 10940022812))) (node (node (node (lf 2617368583) (lf 15772057652) (lf 2617368583) (lf 2617368583)) (lf 11879686309) (lf 5839167571) (lf 909375)) (node (node (lf 434205) (lf 15301697636) (lf 434205) (lf 434205)) (lf 11363716799950764785700) (lf 1826911) (lf 3178801)) (node (lf 1302559) (lf 7084401006900703232156) (lf 9076843046387410583718) (lf 3539303)) (node (lf 125905692598437) (lf 1035941177349128326) (lf 1071986469257216176) (lf 10940039198))) (node (node (node (lf 2751537157) (lf 13087801408) (lf 2751537157) (lf 2751537157)) (lf 4228243471) (lf 118761551708356) (lf 3187075)) (node (lf 47830836371475) (lf 12282405033) (lf 122610245099679) (lf 3391803)) (node (lf 8191210140077751713934) (lf 105015642808479) (lf 128108608659625) (lf 3449251)) (node (lf 56628540137479) (lf 1695939) (lf 2023603) (lf 12080930868))) (node (node (node (lf 112711552966797) (lf 15301640259) (lf 112711552966797) (lf 112711552966797)) (lf 26941055115281) (lf 8191327264458147414166) (lf 3277077)) (node (lf 153933775552520) (lf 94905178124558541550665754) (lf 123709958062240) (lf 3244363)) (node (lf 123705863954589) (lf 1614019) (lf 1925347) (lf 86871082516496)) (node (lf 22542605918217) (lf 1062963875027648652) (lf 7852564533) (lf 15436374118)))) (node (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 6510223437) (lf 16846119099)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 53332555817045) (lf 3375401)) (node (lf 981886983952621714) (lf 139100906021045) (lf 1062977070777794724) (lf 3440993)) (node (lf 24741763391493) (lf 5839118407) (lf 16040911055) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 5839151123) (lf 1024121)) (node (node (lf 696373) (lf 15772467302) (lf 696373) (lf 696373)) (lf 1499191) (lf 53332690001951) (lf 3326257)) (node (lf 88521357615255) (lf 4362592311) (lf 66527500755045) (lf 3211631)) (node (lf 125906229502117) (lf 1477237857751449668) (lf 958547) (lf 105563719991326))) (node (node (node (lf 2751602697) (lf 125357211287616) (lf 2751602697) (lf 2751602697)) (lf 12819243183) (lf 14497259716) (lf 3260675)) (node (lf 47832446984199) (lf 16711606441) (lf 1843297) (lf 3522881)) (node (lf 2214846481) (lf 4362592305) (lf 16712016101) (lf 3187075)) (node (lf 100617059377319) (lf 1679437) (lf 1859795) (lf 12886237248))) (node (node (node (lf 9961593105863934074886) (lf 1925187) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702697) (lf 9076798001593970114710) (lf 3473689)) (node (lf 50029859676187) (lf 16845889723) (lf 1859683) (lf 3391821)) (node (lf 106113677893777) (lf 1613893) (lf 68726792429613) (lf 100065222246416)) (node (lf 10920940888539839889416) (lf 7449747535) (lf 16712130743) (lf 16643981347))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879653541) (lf 16040730831) (lf 2039929)) (node (node (lf 113810124972175) (lf 16913031292) (lf 113810124972175) (lf 113810124972175)) (lf 11879686313) (lf 123159866687700) (lf 3490079)) (node (lf 120407194837147) (lf 35738222026781) (lf 107598678076773038304280644) (lf 3391829)) (node (lf 1335331) (lf 55531042086981) (lf 15906676909) (lf 123154966773776))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 123709085573265) (lf 139105067180221)) (node (node (lf 14161240211) (lf 125359358771296) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 53332555702301) (lf 3522857)) (node (lf 103914654638221) (lf 106115557073053) (lf 13208337187768711561254) (lf 3457381)) (node (lf 55528894341157) (lf 56630687883271) (lf 16040960209) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 125356540198966) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 14430134419) (lf 794689)) (node (node (lf 5838659603) (lf 16912449643) (lf 5838659603) (lf 5838659603)) (lf 1396149973036613654) (lf 6376054863) (lf 3522869)) (node (lf 122606218076311) (lf 4228309023) (lf 7047274537) (lf 3359091)) (node (lf 1368103) (lf 630851) (lf 811091) (lf 125354929586206))) (node (node (node (lf 24740957921293) (lf 138551351017536) (lf 24740957921293) (lf 24740957921293)) (lf 16040583343) (lf 1540278906820018198) (lf 3482023)) (node (lf 118208171532423) (lf 105565331554472) (lf 6510223393) (lf 3375433)) (node (lf 6509830173) (lf 12953559201) (lf 1925227) (lf 3359103)) (node (lf 100617059360903) (lf 7315628109) (lf 8121131109) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 15637749897) (lf 13893165199) (lf 136905708339416)) (node (node (lf 113811198828687) (lf 126458065109076) (lf 113811198828687) (lf 113811198828687)) (lf 12953460905) (lf 6376104027) (lf 3178789)) (node (lf 120407194820755) (lf 35738221912093) (lf 130307766132933) (lf 3408215)) (node (lf 811043) (lf 125907840311429) (lf 139104127590605) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 14027432081) (lf 139105000063164)) (node (node (lf 696339) (lf 136354475212896) (lf 696339) (lf 696339)) (lf 6863008549520194945170) (lf 68725718491165) (lf 3309867)) (node (lf 846764701413228684) (lf 139100905971885) (lf 9076870068535266394310) (lf 3408231)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 15906513073) (lf 136349911810076))) (node (node (node (lf 2751537159) (lf 136351656640566) (lf 2751537159) (lf 2751537159)) (lf 7449485359) (lf 6241820741) (lf 8120967233)) (node (lf 3691175943) (lf 12282290327) (lf 123710025162959) (lf 3473719)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 8121032745) (lf 3252619)) (node (lf 56628540153895) (lf 1695949) (lf 2056439) (lf 11274616867))) (node (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 119311441748167) (lf 3211535)) (node (lf 270359) (lf 1531963) (lf 123709622460577) (lf 3490121)) (node (lf 87046201075363972919820304) (lf 581699) (lf 1007723) (lf 3539327)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 8389566549) (lf 15301640227)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 1007675)) (node (node (lf 82209907429036952849072136) (lf 138552693194836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466419) (lf 14698569883) (lf 3211559)) (node (lf 981871590655615122) (lf 106115557187741) (lf 1062977070778040484) (lf 3277149)) (node (lf 1859747) (lf 1026932878448541828) (lf 7449927759) (lf 92369446043676))) (node (node (node (lf 4764852231) (lf 136351522422836) (lf 4764852231) (lf 4764852231)) (lf 12685025453) (lf 6107603027) (lf 778303)) (node (node (lf 696349) (lf 15772450916) (lf 696349) (lf 696349)) (lf 12685058227) (lf 53332690034775) (lf 3211569)) (node (lf 86441664369572614550798358) (lf 1564735) (lf 9076870068535266164902) (lf 3178861)) (node (lf 99517145063557) (lf 1035945575395639430) (lf 130857723101360) (lf 92369580261406))) (node (node (node (lf 73733) (lf 116561118134336) (lf 73733) (lf 73733)) (lf 7449600047) (lf 14497259730) (lf 3195139)) (node (lf 47832446984211) (lf 16711606453) (lf 122609976598687) (lf 3350935)) (node (lf 1318945) (lf 864796144299327662) (lf 16712016103) (lf 3473785)) (node (lf 88858040197222780681601030) (lf 1794255) (lf 2056419) (lf 12214255651))) (node (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416572945) (lf 9076798002144061571222) (lf 3375385)) (node (lf 1269787) (lf 12685107355) (lf 123709957996704) (lf 3260747)) (node (lf 106113677910161) (lf 1630403) (lf 2056427) (lf 9663963152)) (node (lf 26940786663433) (lf 1695823) (lf 7852433461) (lf 1925155)))) (node (node (node (node (lf 73733) (lf 138549740404776) (lf 73733) (lf 73733)) (lf 1925295) (lf 5436448785) (lf 1135045110511911098)) (node (node (lf 7674638256168252833928) (lf 14362173526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 53332555816989) (lf 3408169)) (node (lf 1286173) (lf 139100906021021) (lf 1892455) (lf 3514795)) (node (lf 55528357437477) (lf 6912925767) (lf 16040911023) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 14430150867) (lf 1024097)) (node (node (lf 3557007365) (lf 136354877866086) (lf 3557007365) (lf 3557007365)) (lf 34638307581975) (lf 6510338127) (lf 3277107)) (node (lf 88521357615247) (lf 4362592303) (lf 7047274597) (lf 3244399)) (node (lf 125906229436549) (lf 1477224662940811272) (lf 958515) (lf 10603749406))) (node (node (node (lf 335881) (lf 126456722931776) (lf 335881) (lf 335881)) (lf 16040468655) (lf 1761367) (lf 3293443)) (node (lf 100615985488019) (lf 12953493673) (lf 6510338129) (lf 3547567)) (node (lf 4362346527) (lf 11806208975238779502624) (lf 15638241449) (lf 3219847)) (node (lf 96218610196615) (lf 5436448837) (lf 1859763) (lf 1335363))) (node (node (node (lf 87420906365063) (lf 1597547) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783057) (lf 123709622509781) (lf 3490073)) (node (lf 10404368998033204142098) (lf 12550824091) (lf 6913040483) (lf 3178833)) (node (lf 123705863938193) (lf 5704884293) (lf 13429720636300764741676) (lf 105562780467216)) (node (lf 10920940892388331929608) (lf 6375989319) (lf 16577781975) (lf 16644333688))))) (node (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 11342749833) (lf 14027448463) (lf 206716307144808)) (node (node (lf 113811198713999) (lf 117661971955796) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 136354006221012) (lf 3522847)) (node (lf 120407060603027) (lf 33539064504349) (lf 107598678076773038304280612) (lf 3473749)) (node (lf 303139) (lf 97926681115943859833552900) (lf 16980484301) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 14027448465) (lf 16980590828)) (node (node (lf 945853788618670227) (lf 126458870415456) (lf 945853788618670227) (lf 945853788618670227)) (lf 12148170899) (lf 68725987057693) (lf 3162411)) (node (lf 846764701413228684) (lf 139101174472877) (lf 128108608413863) (lf 3506533)) (node (lf 55528357404677) (lf 98531217821735768159698950) (lf 16040960177) (lf 125354795368476))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 14698569875) (lf 8389599329)) (node (node (lf 2080563207) (lf 16913358972) (lf 2080563207) (lf 2080563207)) (lf 11437260579116744491030) (lf 6376054815) (lf 3359031)) (node (lf 122606218076303) (lf 106115691405495) (lf 8121032805) (lf 3391859)) (node (lf 30239724216359) (lf 647235) (lf 811059) (lf 126454441230366))) (node (node (node (lf 42333143965709) (lf 14227767363) (lf 42333143965709) (lf 42333143965709)) (lf 16040452239) (lf 1540282755446259734) (lf 3514795)) (node (lf 118209782210711) (lf 136351657132200) (lf 12986944728738600452128) (lf 3408201)) (node (lf 4362346513) (lf 869299194305052832) (lf 893035) (lf 3383707)) (node (lf 127005875364007) (lf 100344827939109294114897932) (lf 8121131093) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 16040845519) (lf 2056315)) (node (node (lf 927837190414786694) (lf 14227955796) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 6241869851) (lf 3227941)) (node (lf 120409073901723) (lf 33538661785629) (lf 128108474179749) (lf 3473751)) (node (lf 1351843) (lf 125908377182341) (lf 139104127590573) (lf 86871887822876))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 15101206673) (lf 16980476092)) (node (node (lf 3557007379) (lf 138553498501216) (lf 3557007379) (lf 3557007379)) (lf 1482805) (lf 105181121531399715726917660) (lf 3326251)) (node (lf 103364630364300) (lf 139100905971869) (lf 9076870068535266394278) (lf 3457383)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 130857723298000) (lf 138548935098396))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 4228243495) (lf 12544308438262509879364) (lf 1729450434685042752)) (node (lf 5838659591) (lf 9076653868811560468630) (lf 123710025162911) (lf 3506487)) (node (lf 8191210140627843104910) (lf 106115691307167) (lf 15638257893) (lf 3375481)) (node (lf 56627600613383) (lf 1679555) (lf 2023651) (lf 11275624488))) (node (node (node (lf 95118293049477) (lf 15033172035) (lf 95118293049477) (lf 95118293049477)) (lf 26941189333009) (lf 122610110881991) (lf 3293455)) (node (lf 188425) (lf 4228358203) (lf 123709958062288) (lf 3539273)) (node (lf 88521357631633) (lf 680003) (lf 1941739) (lf 3211649)) (node (lf 1384489) (lf 13758931085) (lf 8389566517) (lf 15302156388)))) (node (node (node (node (lf 1597587) (lf 11275165736) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 1712209) (lf 16980599003)) (node (node (lf 7674638247921714299016) (lf 123159664394326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 16846119067) (lf 3227943)) (node (lf 981886983952629915) (lf 139101174472891) (lf 1044961022799544484) (lf 3342685)) (node (lf 1351717) (lf 1026937276495052932) (lf 7449927727) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 5704933395) (lf 8255168575)) (node (node (lf 434181) (lf 136354743648356) (lf 434181) (lf 434181)) (lf 12685058213) (lf 6510338139) (lf 3244337)) (node (lf 86441664369572614550765582) (lf 4362592315) (lf 9076870067985174806694) (lf 3244397)) (node (lf 125906229469349) (lf 4765294601) (lf 130857454665904) (lf 98966650126366))) (node (node (node (lf 2751602697) (lf 117660629778496) (lf 2751602697) (lf 2751602697)) (lf 7449468943) (lf 118761551708356) (lf 3227907)) (node (lf 47830836371463) (lf 12953510057) (lf 1008928926708973774) (lf 3440961)) (node (lf 2214846493) (lf 860289795624386718) (lf 15638257833) (lf 3506553)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 2056403) (lf 12215148598))) (node (node (node (lf 918828892453732493) (lf 15435874371) (lf 918828892453732493) (lf 918828892453732493)) (lf 11215908654132681342992) (lf 9076770979996205891734) (lf 3408153)) (node (lf 17044376608787) (lf 16845873339) (lf 1013431976446263456) (lf 3293515)) (node (lf 123705863954577) (lf 1728707) (lf 1941613) (lf 92368640737296)) (node (lf 10920688686960707141640) (lf 5436465223) (lf 16712130791) (lf 1335403)))) (node (node (node (node (lf 565253) (lf 100067638165556) (lf 565253) (lf 565253)) (lf 1532067) (lf 6510223377) (lf 2072701)) (node (node (lf 188435) (lf 15772336214) (lf 188435) (lf 188435)) (lf 3691405331) (lf 68725718605909) (lf 3424553)) (node (lf 4093911069) (lf 106115557138605) (lf 56631493189671) (lf 3539297)) (node (lf 29139809902597) (lf 5839052807) (lf 16040714415) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 116560447045686) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 14698586323) (lf 1024065)) (node (node (lf 10182981059645553131524) (lf 138553901154406) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 1396149973036711974) (lf 6510338079) (lf 3375413)) (node (lf 105014166282395) (lf 4362592287) (lf 57731273498665) (lf 3285391)) (node (lf 6641602578041397330052) (lf 1477237857080344584) (lf 1007715) (lf 116558836432926))) (node (node (node (lf 92918464454791) (lf 12885778496) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 52232641372183) (lf 3326211)) (node (lf 118208171532435) (lf 16711688373) (lf 53332689952801) (lf 3227973)) (node (lf 6509830175) (lf 106115691421857) (lf 136904835899561) (lf 3375485)) (node (lf 127005338443943) (lf 6241787981) (lf 1728691) (lf 1597603))) (node (node (node (lf 96216999387271) (lf 16643981379) (lf 96216999387271) (lf 96216999387271)) (lf 12953460911) (lf 136903762043093) (lf 3522841)) (node (lf 10404369013426366930962) (lf 16845856923) (lf 15504023779) (lf 3260753)) (node (lf 123708011454621) (lf 6778626117) (lf 13429788191944845393964) (lf 9664225296)) (node (lf 10920940892388331913224) (lf 7449731143) (lf 16577781943) (lf 16912449571))))) (node (node (node (node (node (lf 1204357) (lf 11274838056) (lf 1204357) (lf 1204357)) (lf 11879653513) (lf 14966972615) (lf 16712130777)) (node (node (lf 96217938911367) (lf 123159530176596) (lf 96217938911367) (lf 96217938911367)) (lf 12953460909) (lf 136354476007638) (lf 3211553)) (node (lf 120409073885339) (lf 68723570860085) (lf 107598678058756990325784612) (lf 3539285)) (node (lf 319523) (lf 125908377247941) (lf 16980484269) (lf 9664552976))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 15101206733) (lf 139105000063164)) (node (node (lf 237587) (lf 15033262176) (lf 237587) (lf 237587)) (lf 12550856883) (lf 68725718556749) (lf 3195179)) (node (lf 87971467575436) (lf 139101174472861) (lf 127008828350631) (lf 3539301)) (node (lf 55528894275589) (lf 127008023109831) (lf 15906709713) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 12214689846) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 8043744303020015894674) (lf 8389599297)) (node (node (lf 3691241495) (lf 138555109113976) (lf 3691241495) (lf 3691241495)) (lf 12282388647) (lf 123710025195735) (lf 3408183)) (node (lf 7010483411371519295630) (lf 106115691405471) (lf 66527500738601) (lf 3506547)) (node (lf 56628003282983) (lf 745539) (lf 679987) (lf 136350046027806))) (node (node (node (lf 86321394720901) (lf 14228676692) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 12617996332616565440534) (lf 3547567)) (node (lf 819742003734659206) (lf 136352328237224) (lf 123710025179345) (lf 3424585)) (node (lf 6509830161) (lf 1597507) (lf 909419) (lf 3441023)) (node (lf 127005338427527) (lf 14027432133) (lf 8121131061) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 483375) (lf 14966972559) (lf 1024123)) (node (node (lf 927837191354310790) (lf 15772319828) (lf 927837191354310790) (lf 927837191354310790)) (lf 12953460881) (lf 14967070931) (lf 3309861)) (node (lf 120409073868947) (lf 68723570810925) (lf 130307497435301) (lf 3490135)) (node (lf 1368227) (lf 1026937276964839618) (lf 9298226494919463764140) (lf 10469269532))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 90673421238059478307602444) (lf 1728595) (lf 909407)) (node (node (lf 237573) (lf 126459138850916) (lf 237573) (lf 237573)) (lf 4094074917) (lf 105181121517887267174711324) (lf 3391789)) (node (lf 103364831715468) (lf 139100905906333) (lf 8781695141208057757862) (lf 3506535)) (node (lf 99517413531813) (lf 963883583311200390) (lf 130857723297968) (lf 10603487262))) (node (node (node (lf 22541129293829) (lf 12885450816) (lf 22541129293829) (lf 22541129293829)) (lf 3154436111) (lf 119311307530437) (lf 3162371)) (node (lf 5838921751) (lf 12953510069) (lf 123710025097375) (lf 3522871)) (node (lf 8191210140627843072142) (lf 105015911309471) (lf 136904835916005) (lf 3408249)) (node (lf 56628540203047) (lf 1794253) (lf 2023635) (lf 12080021539))) (node (node (node (lf 112710479093893) (lf 15033983072) (lf 112710479093893) (lf 112710479093893)) (lf 35737416605737) (lf 9076798002144061571270) (lf 3490065)) (node (lf 270345) (lf 4094124083) (lf 1013431976446263456) (lf 3162443)) (node (lf 106113677910173) (lf 811075) (lf 1958123) (lf 85771570872336)) (node (lf 26940786663461) (lf 15906480269) (lf 7852564565) (lf 15435874339)))) (node (node (node (node (lf 873787397950718084) (lf 15771959336) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 6510223439) (lf 16980598971)) (node (node (lf 7674638256168252850316) (lf 125358687682646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 1126021967331868826) (lf 3309863)) (node (lf 981886983818403986) (lf 103916399665309) (lf 1062975421309026468) (lf 3318163)) (node (lf 29140078370853) (lf 1630279) (lf 13503516619794991923246) (lf 100066027552796))) (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 6107619411) (lf 1720442135247568958)) (node (node (lf 696325) (lf 138553766936676) (lf 696325) (lf 696325)) (lf 103366241173668) (lf 6510338135) (lf 3309873)) (node (lf 86441664369572064459407374) (lf 35738356211743) (lf 1908841) (lf 3342701)) (node (lf 125905424130181) (lf 7047012361) (lf 129757943038128) (lf 100066161770526))) (node (node (node (lf 139273) (lf 123158187999296) (lf 139273) (lf 139273)) (lf 11879702695) (lf 14295908548) (lf 3252619)) (node (lf 47832447049751) (lf 16711688375) (lf 1004422578034032798) (lf 3506497)) (node (lf 53328528793629) (lf 1581121) (lf 136904835915945) (lf 3539321)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 2056371) (lf 12885426211))) (node (node (node (lf 918828892453707908) (lf 15436636262) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 9076798002144061472918) (lf 3424537)) (node (lf 32437673631771) (lf 12819325083) (lf 123709555343520) (lf 3342667)) (node (lf 123708011454623) (lf 1859779) (lf 68726792429645) (lf 98965710602256)) (node (lf 10920940892388331929636) (lf 6376005711) (lf 16712130775) (lf 1925283)))) (node (node (node (node (lf 9463472261) (lf 105565196386356) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 12396644407632502292496) (lf 8389501021)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 92484965266054652776169490) (lf 53332555767885) (lf 3457321)) (node (lf 6241394717) (lf 106115557138589) (lf 13208364209916567371846) (lf 3375461)) (node (lf 55528894308389) (lf 6912794631) (lf 131407143362735) (lf 116558702215196))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 14295916691) (lf 991329)) (node (node (lf 1237015) (lf 16643981419) (lf 1237015) (lf 1237015)) (lf 1396149973036711958) (lf 6376087639) (lf 3391797)) (node (lf 122606352326811) (lf 4228341815) (lf 8121032807) (lf 3309935)) (node (lf 8412490009117514285188) (lf 1477237857751449608) (lf 1007699) (lf 117658348077086))) (node (node (node (lf 92368641532038) (lf 15772155968) (lf 92368641532038) (lf 92368641532038)) (lf 11745419407) (lf 1540282755446358086) (lf 3350935)) (node (lf 118209782145171) (lf 16711590057) (lf 6510321745) (lf 3211591)) (node (lf 2214830097) (lf 12953575601) (lf 16712016041) (lf 3391869)) (node (lf 127005875314855) (lf 7315529805) (lf 1126035161941164210) (lf 14227767331))) (node (node (node (lf 113809185431687) (lf 16644595832) (lf 113809185431687) (lf 113809185431687)) (lf 11879702673) (lf 136904298930391) (lf 3244315)) (node (lf 87421711769747) (lf 9224227824150620029082) (lf 8634112179769926238370) (lf 3293521)) (node (lf 123708011454609) (lf 6778691653) (lf 16980484325) (lf 116557896908816)) (node (lf 11342766245) (lf 14027448519) (lf 16577650871) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1182464c39b08bd 0x1d8439048cb8862 0x19a43848464919b 0x23460788673119f) (w 0xfb403948d38972 0x1c263b2870891ab 0xef423288d78dc6 0xb0246cc39b0a86)) (q (w 0x1cb436685230b8a 0x1c3438786630cca 0xe6c2a181cb08ca 0x19963b286c48cc7) (w 0x1d843af48db8ce6 0xd040e282bc8ebf 0x1a2c35481ab0426 0x193c32a86510cae))) (q (q (w 0x99404641ab8006 0x17442ed852c8c9f 0x1dc03f80948ca3 0x10f4229407f87ae) (w 0x118438486728d17 0x118246ec05701e2 0x175422948df8b8e 0xafa471c62511c3)) (q (w 0x239e06b88e5852a 0xada3b1c7650ec5 0x173c23b4205840a 0xa9c08b447188e2) (w 0x15fc41544778552 0x15fc44448e9906a 0x172c31248eb9126 0x218c0bb87c891db)))) (q (q (q (w 0xd3410f48ef915a 0x13ec28f4347868e 0x1f1c0bb886091e3 0x1d0c2e448f39156) (w 0x1d0438647438cd2 0x1c0a47bc72d11eb 0x133423948f98ec2 0x3ee24680fa91f7)) (q (w 0xaf2246c281043d 0xaf2127c251049e 0x15fc31642518d8a 0x1aac38b86f48d8b) (w 0x231a47ec2130792 0xc8431448ff8c76 0x84c32f86ac9203 0x240e21d84528d5b))) (q (q (w 0x18a2482c5c50a0d 0x185c10f4907865a 0x242e3b086be9213 0x21fe3fd887f002d) (w 0x14ca486c5850c59 0x18b20efc1df0bfa 0x1d94394490f8aea 0x244e30a84969223)) (q (w 0x215a355c6ab0425 0x41424b49158c82 0xa2c2da4105888a 0x161c14185b6888b) (w 0x24662fa860a922f 0x1a6a48dc3390579 0x1b5235fc6bf0ec2 0x135234ec69d0ea2))))) (q (q (q (q (w 0x53c0a384070922 0x119c333871089ab 0x18642ef491d8d9e 0x248625b845e923f) (w 0x1b22373c7510dcd 0x16d2364c7670ea2 0x1d2c32a476784ae 0x249600186a91247)) (q (w 0xc6618c832b043d 0xf2400189230de1 0x249e14a82b09247 0x24a638187610dc9) (w 0xaf2495c103092d 0xcbc10f492d852a 0x67c283492f8636 0x52417b83529263))) (q (q (w 0x197c32e4353829e 0x197e15280a48cbb 0x1c8422685c30a05 0x177a330c6610e06) (w 0x1c6c3874721854e 0x177a49ac6cd1267 0x152428349378c2a 0xdfc42c4939833e)) (q (w 0xffc2c483d69277 0x24f61b985b50b5e 0x24fe2da82350b59 0x11924a0c47d0c15) (w 0x8040f54943926a 0x24d4160494584ae 0x33c14a8465128f 0x13543dc4949896e)))) (q (q (q (w 0x135626c815302ba 0x1baa469c0c911a5 0xefc350894b8e36 0x19f6333867c929b) (w 0x253e13485750b5d 0x7e24a8c0bf01e1 0x11324a6c549129a 0x2cc3ca495386fe)) (q (w 0x195c32a800292ab 0x94633482508cab 0x97612e825706c9 0x163a32bc9290779) (w 0x19a62d785b507d2 0x16d24abc5490779 0x4040a54959882a 0x257602a80f092b7))) (q (q (w 0x257e25b84bd0f7d 0x255a48fc441123d 0xdfc415495780b6 0x1a8e33386a292c3) (w 0x87a367c6670d9d 0x199c361496383ba 0x1b0e49282128ccf 0xaf2354c6a90425)) (q (w 0x16c1de49258b8a 0x1bc637883c892cb 0x87a188c311043d 0x1e64194c329062e) (w 0x185c390496790be 0x95c100821f03d6 0x25a60c785b5127e 0x1a6a4b5c8cd0dc9)))))) (q (q (q (q (q (w 0x190c40f496d919a 0xb8416f80b912df 0x25ce3a086e892e3 0x2e44aa49758cf2) (w 0x25e605082aa92ef 0xada4bdc067025d 0x1634289497d8526 0x260606382c292ff)) (q (w 0x161449e82330c59 0x185430b83d7043e 0x24f24c1c5df127b 0xdcc16385df0ae6) (w 0x14a429285f5031e 0x24f60f283a70a4e 0x24f44c2c46b0c15 0x125a49ec5250bea))) (q (q (w 0x7ac10c82dd12f2 0x261e30a8047031e 0x1e624c4c6431009 0x18a24c5c16902c6) (w 0x177c4c382e30566 0x16bc2c283d70c2a 0x14a42fa837308da 0x7ac12b821b074e)) (q (w 0x25c449e8047031e 0x3c2159c5250a4e 0xacc305446d91b6 0x17d44c285250bea) (w 0x23e433a42b38a4a 0x25c605c8834927b 0x2616321886305ba 0x26124c3c3431301)))) (q (q (q (w 0x218a159c63b0566 0x1d0434f498585ba 0x21324c6c6790d3f 0x120c305498f9292) (w 0x149426c85f51323 0x118a159c2b30892 0x33c14a8947928e 0x265632188629327)) (q (w 0x19da4cbc15d11a5 0xa9c17f46778ea2 0x25160c789448ea3 0x266642a82d7107d) (w 0x16d24cdc0c90f6d 0x11f44cec3af07fe 0x267e023837310a6 0x267a4d0c373075d))) (q (q (w 0xacc29482570c86 0x267e29285f50c16 0x24bc179823f0661 0x1ee40a886290c4a) (w 0x13544b488d30baa 0xebc20583ff080e 0x190c42f880500b6 0x7ac16982cb0592)) (q (w 0x11c0c7839706e6 0x14942fa85270a52 0x267226ac45b133e 0x80422d899d86e6) (w 0x1494294804709aa 0x268e321885289ab 0x11c100899d1282 0x14942fa82b30a52))))) (q (q (q (q (w 0xe9c23589828403 0x13641b9888f0906 0xb1c29385290a4a 0xb1e023818f03d6) (w 0x24bc4c1c0b10f41 0xffc4b485d50c52 0x11f44d0889d104e 0x8040f582d3058e)) (q (w 0x11c0c7899f09aa 0x182c15985270a52 0xb02100c5250bea 0x11f44ce42c7852a) (w 0x67c4a644d58c16 0x25a42d7841511d6 0x2524442846b00b6 0x1354405883d104a))) (q (q (w 0xb5c4a281eb0436 0x182c10082e105ba 0x70c0c785f5072e 0x149c2948525008e) (w 0x1452100c61d0566 0x17d44a0421b871a 0x14944ce446b8a4a 0x11ac12b80470a52)) (q (w 0x11ac16981ea88d7 0x11ae023818f05be 0x11ac26ac63b1125 0x7e2235c2010566) (w 0x1352293c19f0a92 0x2282159c2010566 0x1b40974949931e 0x25d64ba80f0929b)))) (q (q (q (w 0x20324c7c05b0a4d 0x3fc052499d896e 0x25260e18948933f 0x5b44d2c0b10f59) (w 0x234c14887c9029e 0x16c0b485b5127e 0xb24165881b10c6 0x252416c81e505ae)) (q (w 0xe9c31d88351142 0xe5c20383ff0816 0x11ac10085290a4a 0xdcc4a083ae8403) (w 0x17d41598201075f 0x1b8a100c525008e 0x1d9434c42b38eca 0x1496081812888d7))) (q (q (w 0x234e17e82fb0bbd 0x118a046c25f0119 0xc42162c2c5126a 0x54c2794311863a) (w 0x14541f58512863b 0x25261bc8458927f 0xb124d3c5c50a09 0x26024d4c34301ae)) (q (w 0x11b619c80c708da 0x7ea4d5c3a70905 0x131423249ad80b6 0x170c28f49af8736) (w 0x2cc3cb49b188c6 0x153c27e85309367 0x1a409749b58bea 0x24a649483c0936f))))))) (q (q (q (q (q (q (w 0x26e622084c708dd 0x26ee23c84e908e9 0x87a4dec71b0e5d 0x1baa4dfc3130646) (w 0x23d423146eb937a 0x1d8439546e98dd2 0x26f64b583bc91eb 0xef24e0c239025d)) (q (w 0x235c1de46e98dd2 0x10c449d86e891af 0x270e27e852c8dd3 0x171438d872f0a45) (w 0xb1623182c50e1e 0x189a387c71b0e49 0x1d0439647258aea 0x1c0e47a87028e5b))) (q (q (w 0x13d247ac4cd09e9 0x13c24e2c4210996 0x11ac39449c7898e 0x1c8e3a0872288d7) (w 0x14c23a0c08104cd 0x1d324e4c1c3072e 0xde428349cb8e12 0x17842f28892939b)) (q (w 0x27462bf8626939f 0x224a4e9c6391141 0x18e442649d58c72 0x2766043814e93af) (w 0xa4edc3e909ed 0x17ec298465d8cba 0xf024eec4fd0a9a 0x18e446249df80b2)))) (q (q (q (w 0x278e1cd82c493c3 0x218a4f2c63d10c1 0x13ec29049e78c72 0x27ae17a85de93d3) (w 0x4ba36cc6db0db1 0x13ec29149ed8046 0x8ec31649ef8736 0x1c3e387867a93e3)) (q (w 0xace39482b30779 0x87a394c6391069 0x14aa4f9c325062a 0x1b6c34249f589fa) (w 0x1b6e2e985168d0b 0x27de3e280d71089 0x6fa4fcc37f116d 0x193a4fdc0230472))) (q (q (w 0x9446a464f8822 0x23601f808c91ab 0xaaa4fdc18d13f5 0x15cc30d42ab8322) (w 0x16862b785a08c37 0x13fa1d8c3730761 0xdc41c744ff86ee 0x111e1ba8446871f)) (q (w 0xe4a1c8c3710721 0xdc41ca439386e2 0x7ae0c781ea872b 0x163a1d9c3730765) (w 0x6340df458f8ada 0x6f60c681bc837f 0x25020e0c18d0381 0xbec4bc49418bee))))) (q (q (q (q (w 0x15f62b2857c92f3 0x74a2bdc5650af5 0x61c0eb41d3830e 0x7560c381d483af) (w 0xe1214fc189053d 0xdac1d2438586d2 0x6a60c281a8874b 0x6b22cbc5670b2d)) (q (w 0x1f644b341ad830a 0x27be29d89ee92cf 0x26ba49cc5f11271 0x56c23649af8192) (w 0x1fe008807e88db 0xa0d5c1850355 0x194c001465b8cb6 0xe32c80028ca7))) (q (q (w 0x84a32cc6a50425 0x1abc11742138d4e 0xa7e35d829e845f 0xf22178c6d105e1) (w 0x1bcc1e446a58dde 0x1abe37a83c88d4f 0xf921e4c6f70791 0x1d142e443e58df2)) (q (w 0x1b463a485c88d77 0x1a022e4c7470b91 0x1d8411746818eca 0xbc63b082f0845f) (w 0x1aea1f2c76107c9 0x1c6c33746bb8ec2 0x19ee38d867a8cdf 0x1962341c71b0d05)))) (q (q (q (w 0x1d6435246598eb2 0x194e3ad86528d4b 0x1a32109c75b0425 0x1d2c34a468d8e96) (w 0x1b763a586dc8d2b 0xa377c73d0df9 0x1cf435340038e7a 0x19b638b866c8d4f)) (q (w 0x196a379c7170dfd 0x1c5c357465b8e2e 0x1a4636986908d5f 0x1ae2344c6d30d11) (w 0xf4400b46b98da6 0xdd61ba801687a3 0x5a1b8c371002d 0xd9c00b46d390f6))) (q (q (w 0xdce1b9801686cf 0x5a1bbc377002d 0xf5400b43cd879a 0x1bd6404801687ab) (w 0x5a37bc873002d 0x214400b46f990ce 0x1bfe44180168dfb 0x5a38bc86b002d)) (q (w 0x21dc00b471b9076 0x1d1643780168e7b 0x5a3a3c823002d 0x541eb40178f3a) (w 0x1d263ee83d6802b 0xf5a005c00b07ad 0x1fdc3a440118022 0x13fe0c984fe87af)))))) (q (q (q (q (q (w 0x1b4a3a4c19112f1 0x1f6c1b346d38fea 0xdde0c9837686cf 0x1bda37ac7cd0de9) (w 0x1f8437c46f78fda 0x1bf63ec86fc8df3 0x1c5a37fc7ff0dfd 0x1f5438d47178fca)) (q (w 0x1cf63f8873c8e37 0x1d1a3a2c7e90e89 0x1e4400b47478fa2 0x1fe002807e802f) (w 0xac23a5c19f0a11 0x242c466819f120a 0x5443f47598be2 0x1d6e460800b0022))) (q (q (w 0x1d8619b80d7057d 0xafa3b2c5fd0a61 0xa0c198479d8d9e 0x18b431285b70c2e) (w 0x239a3eec55b0afe 0x178c44447f58686 0xf8447e47f78bca 0x14142838565044e)) (q (w 0x208e1cd882c9013 0x119421c839d0ca9 0x106c1f2483b88c2 0x15dc255837d00ca) (w 0xf962a2888880cb 0x12ae2f085e3116d 0x20aa428c42109d9 0x20aa433c5e30bce)))) (q (q (q (w 0x151445b486b8a8a 0x1b04391850490df 0x21de1bc845690e7 0x10d621a84331245) (w 0x18b431482351211 0x71c0e686c290f7 0xa1413d821e838f 0x220e0608654850b)) (q (w 0x20262e2829b1011 0x27a2482c5d508e9 0xa6c36149098396 0x248e0fc82bd0342) (w 0x185426884411255 0x110c06e80a492f3 0x1972052c0ff054a 0x12c32e49fd8196))) (q (q (w 0x30415f49ff80a2 0x714356865d0536 0x7ec0d0819b0392 0xa7415f46ad83fa) (w 0x1ab2501c0c11403 0x212a356ca0313fe 0x126422649ff859e 0x281e2e382be940b)) (q (w 0x19c2504c6170c51 0xfb403b46718006 0xadc01383929417 0x18b422b85d707d6) (w 0x148a506c43b0c52 0x284627d8a0f8396 0x1d6a509c339109d 0x196a50ac4d309a2))))) (q (q (q (q (w 0x5437e4a17814e 0xf0250cc00b0022 0xb0250dc05b06fe 0x14143f54a1d8392) (w 0x220a50fc1850316 0x16c07848838196 0x288e06382be9443 0x29c07880af13f9)) (q (w 0x16c43b83c093fb 0x1a140994a258876 0x28a60128392944f 0x28ae097845707da) (w 0x28b606e80e310fd 0x28be1b683690899 0x28c615b82a105cd 0x1cce35287330af9))) (q (q (w 0x28ce2b2822707be 0xd92399c5650e65 0x4251ac587068e 0x19643584a378752) (w 0x74284465984ea 0x1a9635286fa8d63 0x1d0237dc2270af9 0x91413a474186a2)) (q (w 0x92412382c29473 0x15dc1c186609477 0x2f633880bc947b 0x27a2338c0370a45) (w 0x1eb24f4c24b048e 0x19c251fc321063e 0x19f43ab4035806a 0x1bea338c60501e2)))) (q (q (q (w 0x25f415e46fb87be 0x195435a82750492 0x65411181ef0342 0x290627d850292fb) (w 0x1ac2521c05b03f1 0x29c25746b18342 0x1a9c32a87130156 0x30432944af8de2)) (q (w 0xe941df4a458196 0x28d651a862c948f 0x292615b85d70c51 0x29141604a4b8642) (w 0x196413a829b0d66 0x19743708a46948b 0x29361f18502948f 0x1412527c43b08ad))) (q (q (w 0x15d43124a5189f2 0x295602d83be94a7 0xb3252bc02706e1 0x4437b4a5983ca) (w 0x1d5252dc00b002a 0x5bc08c4a5d9296 0x295e0c68a5694bf 0x142250cc85f1431)) (q (w 0xf7c3304a61832a 0x15a428143df87b6 0x1cb43a94a638aca 0x109404b47538c0a) (w 0xe9c2094a658106 0x134c04184250b32 0x1a42c3824294cf 0x9ac13786aa94d3)))))))) (q (q (q (q (q (q (q (w 0x166c0f2852c94d7 0x2c008871694db 0x14aa44ec89d002a 0x1132537c4790bb2) (w 0x11c421783970cae 0x12242f7837f08e6 0x10cc22646579122 0x19ae335807894e3)) (q (w 0x29ce31f864310c1 0xf0253ac46b03f5 0x28aa53bc67912e6 0x1eac21d831f02de) (w 0x129625084a51122 0x19541cb83810779 0x2fc06080cb08f2 0x141c4b681f894f3))) (q (q (w 0x23f24b6c4fb0396 0x29e413882c10536 0x199434f897303f6 0xf244fe86730cf2) (w 0x1eac3c484a30de2 0x99c0b781730386 0x9f4045859d06ca 0xd1c10f875b048a)) (q (w 0x172c2ea86170c2a 0x18b431485850b0e 0x230445f87f90ff6 0x128e02d854910fa) (w 0x22d42a48a0d0cad 0x11ac0fc49fd80b6 0x22ec0ca81cb1212 0x27f42e885fb056e)))) (q (q (q (w 0x2fc02d88b50a92 0x7bc2dd880893fb 0x199416182bf1476 0x3c433a8673119a) (w 0x1364319862f13fa 0x16c2a4887d0ff2 0x12f43e389ff0946 0xc8425884bb096a)) (q (w 0x227c539863b118e 0x28d2404c63f116a 0xdf41e44a0d82e6 0x1a7c4b986ad0782) (w 0x3c433986790cca 0x1364319862f13fa 0x152443e88bf0ff2 0x12ec258805b116a))) (q (q (w 0x128c40484db096a 0x12d425e87c713fe 0x22d444f84b10976 0x29cc31d88c70642) (w 0xe0452344b58c7e 0xf041df80330396 0x25cc09a89871406 0x19cc33c86810cca)) (q (w 0x15241a180c701e2 0x5bc3d5403380b6 0xd1c25183650936 0x16143ad83f3142a) (w 0x161c10f827d0c2a 0x230431486170c5a 0x137c01944a38ff6 0x1d6c1f984a30f8e))))) (q (q (q (q (w 0x18b431485850c2a 0xce44f887d0ff2 0x2242251c1cb03f1 0x1c643738a1b144a) (w 0x165a25dc54909ca 0x1e431b866d0e7e 0xc40e581c50b82 0x1d8c09a8987057e)) (q (w 0x3c433986810cca 0x1f1a03cc343018e 0x1e241478079141a 0xcc25d841d082e) (w 0xc8425a82cf1096 0x1fec02d863b118e 0x18fc44f88b51182 0xcfc355403394e6))) (q (q (w 0x12d6503844c80f3 0x19d433988f90cca 0x5cc1b244bb81e2 0xff429144bd851e) (w 0x72c27d853d1212 0x136e1cb847087fb 0x19b607888db130d 0x14c42958261043d)) (q (w 0x18a42c385d30c2e 0x31c33646ad8c5a 0x248c32d80788cdb 0x7ec0fc826d0342) (w 0x28aa03cc6cf0d46 0x28b2136c31f0876 0x1364252865712f6 0x1d6a252c31f116a)))) (q (q (q (w 0x231c4bc8657921a 0xc7c2fd8a67094a 0x174415b46e784da 0xd1a252c31f094a) (w 0x1294463836514d2 0x1b9c45d896d032a 0xa3c18f88c10ff6 0x22441bf85ef0a92)) (q (w 0x492136c8b504da 0x1ac2158097028a 0xc7c02d826d142a 0x1f1c4ff8789051e) (w 0x5740b387ab10c2 0xcc0a9816302d2 0x189a019c63f113e 0x236c50141258c2e))) (q (q (w 0x9b62cd8532828b 0x19e434f835903f5 0x10ec23e845286b3 0x17461698836894b) (w 0xe4a373c0330c86 0x190c41b47198016 0x202636787308e7f 0x236e07888db0585)) (q (w 0x220c32a814501e1 0x248e2528852828b 0x3c24fec0330c86 0x1cc4354867d1106) (w 0x2812501c1a10336 0x1bec50d44338866 0x1b2c46689730a06 0x1aa414d82bd0d8e)))))) (q (q (q (q (q (w 0x25b40d081450e6a 0xdfc2a485ef09f6 0x1a6237dc8db0196 0x7ec14d825184a2) (w 0x5140cd86fb0d52 0xdfc2a4896d0342 0x51646d80cb0bde 0x292234ec69d06b5)) (q (w 0xe9c53746fb865a 0xe9c3564a058b32 0x217c3ec85f70aa6 0x25b45018908941b) (w 0xd043188a0d10b6 0x217442787d7067e 0x243450c85490bde 0x1e6431d886312f2))) (q (q (w 0x154c5024a038166 0x25f40fd4a058bee 0x1cc436786a300f2 0x5140cd85951212) (w 0x32c502885b12da 0x280c46d80bf0182 0xcb44bc890d1432 0x19b431d87b910c6)) (q (w 0x17bc42e884f0fae 0x2cc3cc88590a92 0x84c0cd850680f3 0xe9429886df09f2) (w 0x286c1de8417072e 0x19d433c88cd12e6 0x17bc19f82bb01e2 0x7140e581c30a92)))) (q (q (q (w 0xe9c50c41458392 0x241c48686ad0c2a 0x17dc2508863065a 0x84e2a9885f0fb2) (w 0x28143dc89791431 0x243425d80bf018e 0x84c31d8863065a 0x72c42d8553028a)) (q (w 0x17bc059879900f2 0x21643eb885d1276 0xcc2fb89fd0c86 0x243203cc6e700b6) (w 0x134c50c4145865a 0x84c25a42bb89a2 0x19cc42d88f90cca 0xd0c07881cb0cea))) (q (q (w 0xaec3dc80c70cda 0x1e6431d8863028a 0x216449d85ef0166 0x1b9c03c89fd0c86) (w 0x148a03cc05b0066 0x14f427d81cb14ea 0x12d64c680f08427 0x12ee143827d043d)) (q (w 0x1e601982dd00f1 0x7ec484824b1489 0x1b8c36786a31222 0x233428146df8dda) (w 0x127c50d87330dca 0xdfc2a484e10932 0x72c36f44e18bde 0x113438189088dbf))))) (q (q (q (q (w 0xe7c20984350b22 0x286c4ab8419072e 0x6840cd84e10dbe 0x299c42d84fb12da) (w 0x28641f98083084a 0x218c4bc81450576 0x213c3eb898b0c76 0x1dec0ae87b910ba)) (q (w 0xdfc2a4816702d2 0xb4c41b805b0bde 0x12940b4885910a6 0x1e6019807905ba) (w 0x14c4295826103d5 0x10662b884fe8577 0xb0a21ac63b10c5 0xc0439244e1817e))) (q (q (w 0x9fc040809689ff 0x1b9e33e89508dbf 0x1e4381c64310a9 0x25f62e784528e4b) (w 0x31c3df498d8c16 0xcc16e872493fb 0xdf42bb85028067 0xcdc15f45778bd2)) (q (w 0xfac1c94725818e 0x220c0e882c09407 0x74635586a90cb6 0xfe61fc83f50a3d) (w 0x28161b583690771 0x25c04c801f00ed 0x1de3208818803f 0x206a506c57f0c49)))) (q (q (q (w 0xdfc1de4a158c7a 0x1bd251ac39b144b 0x26744074a458016 0x13ec2ba8502948f) (w 0x29be31f880e94d3 0x291600a80111489 0x6fa53ac53f1025 0x144a286c0270a1a)) (q (w 0x232a53cc5830372 0x8042964a7b81ae 0x17bc4a94a7d8a56 0x29fe27e851292a7) (w 0x1192540c4150b65 0x13f453e4a838736 0x1972542c5f50a9e 0xf2441d80c3019a))) (q (q (w 0x23dc28f4a878de2 0x175c3124a8988ca 0x2a3647b85229517 0x240a540c5911501) (w 0x24444d84a8f88f6 0x50c09349b18e12 0x33c23141418282 0x2a4602b877c8287)) (q (w 0xdac20a842d0776 0x2a440784a9386d2 0x2a560a9817b1523 0x219254bc6650e99) (w 0xce415f4a9988a6 0x2a76058879a9537 0x124423980e70206 0x1aea54fc5f70926))))))) (q (q (q (q (q (q (w 0x2e44324aa18c1e 0x2a7a552c47d1547 0x124c5528473013e 0x219254fc5f70922) (w 0x11cc23e8aa78166 0x1254082809f0f36 0x4162fb84910926 0x1e6c554c453154d)) (q (w 0x124c23980e70206 0x41608285f70922 0x1284078893d145d 0x1eec44080c70bd6) (w 0x2cc3cd8103120e 0x21b4432805b02d2 0x201c082847f08fa 0x208416e82df109e))) (q (q (w 0x41624a8839153e 0x21b249ec63d109d 0x190c4274a9f8c76 0x12842f58a2e9557) (w 0x2ab605c88208943 0xb7c4034aaf85ba 0x1e6c08187ba9563 0xa5405887611567)) (q (w 0x2ad416f8820956b 0x5a4078805b100e 0x1c4433e86cf019e 0x2ad61b5836d0286) (w 0xc841938a9d1041 0x2ad44278629156f 0x17b45504ab5892a 0x50c385836f052a)))) (q (q (q (w 0x2aca550c36b06da 0x201a559c15d02c6 0x2ae616f80f100b6 0x220455088211566) (w 0x1c4433e80cf156a 0x21a41b5836d0286 0x2ace24084529543 0x16c27984150775)) (q (w 0xb7c55c880702a6 0x13ca55ac36906d6 0x24044404abb882a 0x33c2488ab4957b) (w 0x1c344b987110cfa 0x21b41b5836d0286 0x2e45598864956b 0x2a844368ab51042))) (q (q (w 0x201a550c8690926 0x154c2af8875141e 0x1cb41b7836b0a6e 0x20e40828aa0956b) (w 0xdb41b58142820b 0x17ac2548a2e9543 0x28be31c88808953 0x2af624a86391579)) (q (w 0x2afe082863910f9 0x2a72560c14310d1 0x2afc4408629064e 0x21f455e8821092a) (w 0x31c3dd4abd820a 0x2b0e31f886c957f 0x21c42f185450a05 0xdbc1b485750afe))))) (q (q (q (q (w 0x2b1e21684f2958b 0x21f2564c641109d 0x213c0828acb8c82 0x22c0a74105957a) (w 0x289e5138710957b 0x13c2566c38d0e31 0x289c2334acf899a 0xd9a513c36d06d6)) (q (w 0x1084568c0150016 0x13d4202814e95a7 0xdac2a583bc880b 0x8ec0de4ad586d2) (w 0x2b66193862c95af 0x2b6e1b7836b141d 0x2b4a56ec3270c51 0x143c22b4ad3884e))) (q (q (w 0xd9c051862d0a1f 0xc842f288650376 0x178c43885e11102 0xd9c1c6845695bf) (w 0x2b7c15b85dd054a 0x220443888650642 0x2b7e2f085e30bca 0xa8c1528907022d)) (q (w 0xc8408282b70bae 0x23343a78604854b 0x6cc40385470a0e 0x6541b7836906ce) (w 0xb6c4f881be95c3 0xc844388ae1000e 0x2af62678abc95c3 0xc8415286c515c1)))) (q (q (q (w 0x28ba152ca2f15be 0x1c7c5624adf864e 0x18a4316860d0e86 0xdb456f86391102) (w 0x20e414a8a9d06de 0xa9615288210bce 0x1c4256fc333057d 0xa94564479d8f3a)) (q (w 0x133c1f48acc854b 0x5c427884f708b2 0x18941798119022e 0x120422985d50c52) (w 0x289a566c36710f2 0x21b2570c0d70972 0x2b365668ae38c86 0x24c61b783691261))) (q (q (w 0x13dc26783e90015 0x2b9e1968aac95cb 0x13c2574c2f3022e 0x27b415b4ae595ca) (w 0x1b3c15f82951042 0x21a40678aa10e22 0x4640b88ae508fe 0x18b431486170672)) (q (w 0x18a2572cae910f2 0x2b9408b8aeb85fa 0x2194555886d15d2 0x21f40828839159a) (w 0x2b364278367054a 0x45c572c5d7120d 0x414566874905f6 0x4bc012845685f7)))))) (q (q (q (q (q (w 0x185c08c816f1546 0xc9c1b386290baa 0xbec08282dd1042 0x2baa17dc2a510fa) (w 0xbec566c11705e6 0x120455342fb820a 0x289a554caa9154f 0x1eec06b84c502b6)) (q (w 0x3cc554879b01fe 0x52554c3390146 0x11fc23984cb121a 0x28c43c8aa910d2) (w 0x2082554cae3013e 0x2bae16e8ae98162 0x23ea551c4811545 0x129443248fb88fe))) (q (q (w 0x213c575879a95db 0x288a577c5cb1552 0x17cc5764af1852a 0xdb457886c70d76) (w 0x239a576c29506de 0x131423387110d9e 0xd0c576886901ae 0x208457780ff0f76)) (q (w 0x1834554884f05ba 0xdb41b586290b96 0x45447d8ae28c1b 0x12944328ae70bee) (w 0x456179809f0146 0x2b9c47dc0b30f35 0x2b8c55384529553 0x2a9e55488650f36)))) (q (q (q (w 0x56c2408ae110d9 0x3fc3dd8453066e 0x21a45548865154e 0x45605180f3022a) (w 0x183408a8ab7109d 0x21f4082883905f6 0x2a7c4404115854a 0x150c56d42fb822a)) (q (w 0x5a60b4884e8c1b 0x1aea553c87915a5 0xb7441082950bda 0xdb4395863d109e) (w 0x24f2554c60f06de 0x2aa456d880705c2 0x2ade2a9860a9553 0xb7449e4ad38bea))) (q (q (w 0x119a570c821127b 0x11fc5604ae3819e 0x2b8a560c36d06d6 0x2bc2571c36d06d6) (w 0x13343dd8ae78686 0x24cc3678ae310d2 0xa542f685c90da2 0x12c4307836f06da)) (q (w 0x5f427946d195c2 0xa542f685c895db 0x1726307836f06da 0x13b2577c93315c2) (w 0x1b445778ac1154e 0xa9443e81051072 0x41617d81151102 0x456237804508e5))))) (q (q (q (q (w 0xa9644085371551 0xa9417dc55310e9 0x1e443642a59072 0x1e6556845b08fe) (w 0x18aa368c2f30c4d 0x11043688117065a 0x45441085750baa 0x1e42f789310a06)) (q (w 0x341b7836910e2 0x156440385370bee 0x13344c387ba8da3 0x2abc42749318396) (w 0x24c44368aa98c86 0x1cac36788cd0da2 0x14dc4038adb0e62 0x21942a988750abe))) (q (q (w 0x41441c82a5094a 0x1b4616f8aac854b 0x11fc1708aab10d9 0x452498c5f70c16) (w 0x2abe2fb843b08fa 0x182a560c2b30c19 0x2a943054aef8bee 0x2ac2552c8210bee)) (q (w 0x16c5604af18a86 0x2a9457882df100e 0xa9441c836906d6 0x2b064868390954b) (w 0x1e6c0f38511125e 0x2cc4ee84fd0afe 0x24c4403854910e2 0xeb400288790fb6)))) (q (q (q (w 0x2a7a498c94110ca 0x22042fb860b08fe 0x11fc30549319262 0x1b4440349dd8bee) (w 0x2bbc23e886500f2 0x15fc2894a9f89fa 0x12840ca888115e3 0x1b9435188f903f2)) (q (w 0x1e402d83bd0dda 0xdac577847d10ca 0x17dc29881c306d2 0x12861c8851480f3) (w 0x201c4ee807910d9 0x24c454f853103c2 0xa945528875075a 0x213a03cc5f7020a))) (q (q (w 0x54c0be8a27066e 0x5c427841e181ae 0x18ec551886c854b 0x1364241493195c2) (w 0x59420f83ba944f 0xb7455c884f01de 0x2cc25687130dde 0xdac5518821089a)) (q (w 0xf0c1b4836d078a 0x1c4433e80cf078e 0x1c344b9870b11f2 0xafa077c86d1542) (w 0x17cc41082dd1426 0x1c4436780ef0b76 0x24c451380cf1542 0x5a21e3c86910ca))))))))) (q (q (q (q (q (q (q (q (w 0x21c20b4cab905ba 0x1e6c49c83270d8a 0x213c1708aeb100e 0x172415f88810672) (w 0x23340b48821052a 0x1c2c49986cf0cfa 0x21b449080cf0e22 0xdb41b583c70902)) (q (w 0x5a6434836f06d2 0xf1e41c807915a6 0x1c34396860d1561 0x219455080b91042) (w 0x144a2e4c86d0902 0x109c00845f3856a 0x13c427b84910802 0x248602b80f08ddf))) (q (q (w 0x1bbc0a981751521 0x33c0a187110cfa 0x1bbe1b6887906d6 0x13dc248840109ad) (w 0x784089493189e2 0x1eec07984b10922 0x3cc54984ec81e7 0x24c40a1870d12e6)) (q (w 0x341b6836b0dde 0x21a443a85c910da 0x20e40828079078e 0x201c0e5899281e7) (w 0xdac16e82e11042 0x1e44348aab06da 0x3cc1e388751072 0xd1c4ec821e80f3)))) (q (q (q (w 0x11e2079c8790fb6 0x125408b41e18752 0x18fc43e43a98c2e 0x152c30243c780f2) (w 0x1bbe03c8aca8b93 0x1bbc427890115d1 0x41400683a90f36 0x103422288068ddf)) (q (w 0x140c00885370a8e 0x13cc43884910bc6 0x21e454986c5121a 0x15d40be836f06d2) (w 0x190442783270c5a 0x1c2c38688cd12e6 0xdb41b586ef0286 0x20e403c887d020a))) (q (q (w 0x28da222c3c710da 0x38c279847907d2 0x185c24a8119099a 0x18a400685cb0baa) (w 0x21e40be83270c5a 0x124426681128ddf 0x24c617986288227 0x3cc4c9c3250c51)) (q (w 0x3ce0718177021a 0x3cc498c9310221 0x3408983a9159a 0x11144348ac90dde) (w 0x21b4082807910fa 0x175408a40f3878e 0x276c31641058b96 0x181452e8ad48227))))) (q (q (q (q (w 0x3cc51743a98a96 0x4a203cc07910fa 0x2a52079c17d063e 0x1e6a1e3c171157e) (w 0x2e4059882101e6 0xa2c2db444590ca 0x14dc2a58807158a 0x25cc3a68a930c0a)) (q (w 0x1c2c3868709119a 0x111423d88690286 0x20e403c836d06d6 0x11165178641109e) (w 0x21c441083210d89 0x17842f185e71102 0x1116320884f088a 0x1784440857f11c5))) (q (q (w 0x2b221d4c05b0752 0x2194059879b02fa 0xb6c42743a98752 0x144c2bf88810c8e) (w 0x11141d48807036a 0x1bbe0088aa68753 0x22042bf86250c2a 0x13dc21384210c72)) (q (w 0x11141d489d990f2 0x19f41e388fa8753 0x179429f86050eae 0x27641d484fd10ea) (w 0x176454c8839088a 0x2b521d4c4450752 0x1cbc4a588fb80b6 0x156c43a88070c1a)))) (q (q (q (w 0xea641c83a90a9a 0x18124ecc6cf130d 0x15c20f49db8a8e 0xf0c1e2868f0de6) (w 0x23ec0d443c389b2 0x28141de822b0786 0x23344a585070a06 0x1514302874f0eaa)) (q (w 0xdac1d488710bc6 0xab41b783690002 0x6a60088ad08003 0x1bba092c57f0249) (w 0x6a21b7c42110f2 0x179430241a990f2 0xf0e26784ee8753 0x21921e2c4c71225))) (q (q (w 0x6a2277c001155a 0x1a2a347c4c70996 0x26a2377c4ef088a 0xd743dd82670386) (w 0x13dc27684cf081e 0xdbc0d4827d0b3a 0x18a4434858513e6 0x114c2ea843b0c4a)) (q (w 0x18e43208881109e 0xdb443c87db06d6 0x208422286ef052a 0x627788390002) (w 0xd7606b891d0fe9 0x111622885d50c49 0x17dc277c55f0c15 0x2b8c067879c8ddf)))))) (q (q (q (q (q (w 0x1bbc17146f3852a 0xd5c19c86f310d2 0x20e4000887d055a 0x5f454e46f38962) (w 0x13b427b86f3109e 0xbee56d82fa8de7 0x19f427b81531571 0x1fd657180cf0e22)) (q (w 0xbee29b891105f5 0x201c17d86731571 0x1eec16f80c702b6 0x21a42fb84cd0c16) (w 0x12c416e884f0fea 0x154c306887485f7 0x208417d84ec8feb 0x443e88390de6))) (q (q (w 0x1bce14a8a9a85f7 0x208442788fb819e 0x1eea489c2df05c2 0xdb41b584c906ba) (w 0xf1c278435d8962 0x19f441c84a90f36 0xeec37288f90dda 0xdac1b482fb082a)) (q (w 0x10f455943c780b6 0x443e83c710ca 0x18921e3c2fb06de 0x182c1b786150b4e) (w 0x21f41e3888105f6 0x125c1b743c78002 0x172c2e7807980f2 0x182a1b7c2fb078e)))) (q (q (q (w 0x72c43a85f50fea 0x1c34367872d0586 0x35c1a184670e22 0x21a40d484c90f76) (w 0xdbc258868f0802 0x21f441c836d06d6 0x20821b7c2fb0002 0x21f21aec2df06ba)) (q (w 0xdbc403800109de 0x172c03c82fa878f 0x6a203cc3c70b9e 0x21a403c840106ba) (w 0xdbc40383c70bee 0xbec000887d1072 0x220203cc2fb084e 0x219405c8821127a))) (q (q (w 0x443e80790902 0x174c118897e8353 0xc640928627043e 0x15642d685b704b6) (w 0x21e43ed8a930afe 0x187407785ef10e2 0x25cc05c88210352 0x21a443281430e1a)) (q (w 0x21f403c847f0902 0xdb41b584d90002 0xc2415840019072 0x10ac035809a80f3) (w 0x1c44367891281df 0x182a0d4c8391542 0x183443a85f502d2 0x1cb455a81a9100e))))) (q (q (q (q (w 0x20e422d8aa10e1a 0x6a619686c482d3 0x21a44a08aa910c9 0x96e000886d02d2) (w 0x96c29b82b30fe9 0x20e41b4836b00b6 0x5a44a0886884b7 0x5a612d88070abe)) (q (w 0x201c0b486d110c9 0x4561416984b6 0x16ba000c16910fa 0x16ba0b4c5b70806) (w 0x7b42b0425b8b3a 0xbee1d8846e8567 0x1442184c44108e5 0x118a1aec51515ae))) (q (q (w 0xdb41b586051396 0xf1e2588aba86df 0x140a233c5ff0599 0x1a540eb447394a6) (w 0x13be19682b68953 0x1be2306c8df0581 0x223c008800b002a 0x9de13b848c8d1f)) (q (w 0x24bc2cd82790b5d 0x17ec4d0448d8c5a 0xef2368c52d0a5e 0x7c64f7839b03e2) (w 0xf8e1f1848b0791 0x23f2390c5fd0e41 0x182a3cdc33f0682 0x9c0de47bb8902)))) (q (q (q (w 0x144c28882370fb7 0x15fc36286250ba6 0x201e19687988feb 0xf1241cc5bb057d) (w 0x179c30243c58882 0x21d646f82be90e3 0x21e63848665019e 0x1c24160803908c5)) (q (w 0x3643ab874d0d9e 0x6140c48078911f 0x23dc23240798bda 0x1f9a489c39b13de) (w 0xe6c4cb491d8c86 0xe6c291493d80b6 0x290a4cbc18b030e 0x1fe24d4c185030e))) (q (q (w 0xdfc2834a058c72 0x289e31f87f89427 0xb4c517c6410ff1 0x290e31f87e6946f) (w 0x270a529c6390ff9 0xb3c3eb49c383ca 0x15fc53f4a37946e 0x1fac3f781b51523)) (q (w 0x2a4e29b85450a7e 0x61c3028a970581 0x10b427b4a958312 0x2a4c2a587ca9533) (w 0x26a416d87ca9527 0x2a6e30287570d46 0x178c54ec6c50fd5 0x19043eb83211536))))))) (q (q (q (q (q (q (w 0x152454e4a939526 0x2a4c3fc82df0f96 0x1fbc54887ea9537 0x2a6c15a85430a92) (w 0x1fe429b82df0f96 0x62448d4a919526 0x16c0fc86990cca 0x6140c38a911237)) (q (w 0xb02548ca370fa6 0xb743eb4a9b819e 0x2a4654987f91522 0x1fe454882df0f95) (w 0x6e44bf4a919526 0x182c29b891a9527 0x1f4c0c2818708fe 0xb7c3e585f7146e))) (q (q (w 0x1f9a48dc2dd0fae 0xb743eb891b0c92 0xe4248dca910ffa 0x10c435d4a9d87d6) (w 0x1aee0c581890bd6 0x17d43f78543132d 0x183c35d87df0f76 0xb7c3e58a910ffa)) (q (w 0xb04365872d0d8e 0x1f4c48d87e3019e 0x1aee0c48187146e 0x1aec4cbc5371351) (w 0x33c16086cb0d3e 0x6240c382df0f96 0x246c3f18a370fa6 0xb7432187d68d77)))) (q (q (q (w 0x294a35dc6bb0fce 0x1aee35d87f91522 0x11e2136c1dd04d9 0xffc368491b817e) (w 0x10244d046d18a5e 0xd92529c52d146f 0x1e43e74a9184d2 0x1a8c4d440798d76)) (q (w 0x1fe42a586050eae 0x1aec3e785ed05ae 0x1f5c54fc2d50f96 0x2a52550c90b00f2) (w 0xb843e54a95819e 0x17b454a87f91352 0x33c16086cb0d3e 0x6240c386bb0f9e))) (q (q (w 0x28161708a04952b 0x1ebc3b989b7068d 0x1eec3f3815d02ce 0x9a40a985f506ca) (w 0x7d407887f90fde 0x1f2c02d854b0a86 0x1fcc0c18187140a 0x19ec54a8537030a)) (q (w 0x1b2c366878f0d3e 0xac416080b10602 0x1f5c55087d3019e 0x6140c4818700f2) (w 0x1f7c35d87cf0bda 0x265c3dd40799216 0x17e43e586490fce 0x1f5c32387f905b2))))) (q (q (q (q (w 0x1e434d87df153e 0x60c54d87d28307 0x1e43638189030e 0x6240c38a9a80f3) (w 0x1aec05c87ce8307 0x1eea03cc0790c8f 0x1f7c3b9c48112fa 0x1fd43f547af8c8e)) (q (w 0x1b2c34f89a90a92 0xb843e987cb0306 0x1e43fe86bb05ae 0x1f5c3d7891c8fe7) (w 0x175422b47af8fe6 0x1eba48ec62b0fe7 0x11ac4f7497d8ab2 0x1fac2a987ef1352))) (q (q (w 0x1ebc29b818712fa 0x15d41bc891c92fb 0xac450f85070602 0x1cc43958667119a) (w 0x1fac3f785f113de 0x6240c3855d0aae 0x1aec3e7818b030a 0x1e43fe86470fbe)) (q (w 0x1f2a0c3c7af0a6e 0x13da0c3c18712fa 0xd440a7418b8802 0x61c517440180fa) (w 0x152c16a87ca8aaf 0x1d3c0c186050fa6 0x179c35e890b0cca 0x61c3fc86bb0f9e)))) (q (q (q (w 0x175451484568307 0x18a4362890d025e 0xac405883010f1e 0x179c0c281890306) (w 0x1aec3e781870ff2 0x1e43fe86470fbe 0x5f4058878e80f3 0x290c35d87cf00f2)) (q (w 0x61c3fc85570fae 0x60e2fe89c280f3 0x1f8c32384a50fbd 0x157c4a0418580f2) (w 0x6160c28a26830f 0x16bc2db84030b41 0x100e21688f48313 0xe420c2c1850fcd))) (q (q (w 0x109c2db4557804e 0x136c29146478b0a 0x2e454787de89b7 0x1aec3e780790fc6) (w 0xc9c4864079830a 0x40c30d85de830b 0x29f230dc8d30e92 0x178c4ed46bb8bea)) (q (w 0xf8e2b283e28e93 0x1d2a136c55504d9 0x152450d474b8be2 0x19862f786608f1f) (w 0xf7a3d7c5eb1479 0x14f44b643df8bde 0x12362aa848c8f97 0x17e02f800500c1)))))) (q (q (q (q (q (w 0x18629785cd0a65 0x1eba297c53d1211 0xf741ef4533894e 0x1ebe2ac87f487bf) (w 0x141a3e7c3ed0255 0x1f4e27d819f0be2 0x1f5e03c80af142d 0x18b452485d50a1d)) (q (w 0x280a287c32d0c52 0x18b42ea8457004e 0x1f7e19689071492 0x1b0a3f1c54b14e9) (w 0x924176809d006a 0x24b416081f70562 0xa5436786a30cce 0xac2361c0790396))) (q (q (w 0x199c36181f7044a 0x1b0e0e582950d46 0x27a4129825103ed 0x94629781cb0a7a) (w 0x7401a809d0cb5 0x233433285070582 0xa542f8869b0d32 0x67c27d82b90002)) (q (w 0xd603c81cb0a7a 0xae4000801b0d85 0x1c9c1da8506813b 0xd40fc809d813a) (w 0x14f429185f10d56 0xa5412884fb0396 0x1e42978567033e 0x159c2f8809c84a7)))) (q (q (q (w 0x14f429181f90a5e 0x113204ec4fb0396 0xed6218837f1252 0x7360e6804b03f1) (w 0x4bc00381710231 0x159e4fd81bf025a 0x2922361c615120d 0x24ec2f787cb032a)) (q (w 0x25a23f3c05b10b2 0x1ab429683ff0756 0x217c3ec87e710b6 0xb7c402859d0d8a) (w 0x216a1d5c2d3106e 0x20dc1d585530fce 0x1b1416f82d3100a 0x1f7c2c3821f10a6))) (q (q (w 0x172c2e985d50c2e 0x1f6448386c50c5a 0x1b0c50c832d10be 0x7c428343ab828a) (w 0x1c1448889730e46 0x13ec21889530e02 0x2cc42941f18bde 0x1f9e1d587990e0b)) (q (w 0x215a3f5c3eb0c59 0x215421d80331566 0x13b420a83be8fdf 0x198c39784b11296) (w 0xe6c0e580cf13de 0x1fd624085d100b6 0x12dc46880cf0ba1 0xeac3fa88571316))))) (q (q (q (q (w 0x1fbc1cd88590a6e 0x154c42d85590fce 0x17462af880500b6 0x1842cd83190d59) (w 0x1994384860d0386 0x216c1cb86730bea 0x16c33188d101e2 0xeac4c5885f0fb2)) (q (w 0x33c3b98857096e 0xb4c41b894110aa 0x1c2430645d18ba2 0x174440247e78cca) (w 0x1fbe2c889588ba3 0x1e6438282df0ba1 0x30c23143ab8756 0x13c22e8c39b0872))) (q (q (w 0xbbc15e4705890a 0x249429047f585da 0x1ff612582490ff3 0x13ec28fc39b0a3d) (w 0x24764598a5a9213 0x24962c3832b0c59 0x118a494c0c308c1 0xa7416049598736)) (q (w 0x88c0d6496981a6 0x25b64e583a8835b 0x18ec450497d9196 0x26a61c98456932f) (w 0x13c24dbc6391159 0x109c279418b8316 0x272e23d84509387 0x276e1a180d70585)))) (q (q (q (w 0x130606484c108c1 0x1e425f84c311f9 0x10a4211800a91fb 0x28162ec845693f7) (w 0x285e064815b01e1 0xa0e3c079038d 0x1e4329400380f2 0x197603c865c8ca7)) (q (w 0x196a32ac0790ca9 0x1e4355465b80f2 0x1aa603c86a88d57 0x29aa41dc0791075) (w 0x1e432c4a1b80f2 0x12be03c84ae8cb3 0x220a05ec0790179 0x1e40e8488380f2))) (q (q (w 0x287e03c8a8683a3 0x75203cc0790f35 0x77a3cdc65b0d2e 0x1a5c0e941df8aaa) (w 0x67c4064a278cb6 0x4640964a2f912e 0x1d1251ec0070046 0x22a400a800b0022)) (q (w 0x290e32e83c89153 0x4ba52dc17906c9 0x1e7a09fc12d027e 0x29d605c8a6b8162) (w 0x29f6120823f025d 0x1844b1c18f12c5 0x26f64de8502950f 0x2a560518493022d)))))))) (q (q (q (q (q (q (q (w 0x8d611f823506c9 0x2a6e10a82190661 0x1d254fc24b0b2d 0x33c15f4aa18482) (w 0x3242304aa3852a 0x189c4f04aa5898a 0x2304553c56d0ae6 0x15b42b986269553)) (q (w 0x14442ab85129557 0x2ac601e89a0955b 0x14aa55ac19f03f9 0x15bc55cc52d008e) (w 0x72c4964abf8ae2 0x26060e589809587 0x144428982dd0fb5 0x15c42b682170ab2))) (q (q (w 0x2b160ac80f0842f 0x85c554c3611551 0x2abc21d82fa842f 0x85c4594ac98bee) (w 0x2b2e2e2851e842f 0x2a9a566c1cb03f5 0xc1c3554aa786c2 0x141401a8251045a)) (q (w 0x242c46689110562 0x67c0fb869b0d32 0x72c14a88c50be2 0xb744248aab1062) (w 0x158c13482d706c2 0x205c10b853d09f6 0xcfc1168252806b 0x242c14a8ac30562)))) (q (q (q (w 0x141434c89110cca 0x13ec0cf869b119a 0xd446042178a7a 0x85c0fb4035954e) (w 0xd6145803483ef 0x22e2128c2d71289 0xac22b1c0350aa6 0x67c14a81fd0d7e)) (q (w 0x2afc12846bf8be2 0x15c42b785630a5a 0xd601a88b90bea 0x1f9a128c39700c1) (w 0x33c2324563819e 0xd601a8aa88ae3 0x2a9e16085c70285 0x2aa62b685730c49))) (q (q (w 0x2aae28987db0a21 0xd4a55fc0d308c1 0x50a568c0450082 0x1b3c0678a07940e) (w 0x2b563a687090eae 0x115a4e5c43b1395 0x8b428249cd939a 0x2aa446242298452)) (q (w 0xd601a885f0c7a 0x72c0cf85f103ed 0x32446841f78a7a 0x16c0fe422d82b6) (w 0x2b6e02383b095af 0x15b42b780350b5d 0x140c4b583b8806b 0x67c2f882b08adf))))) (q (q (q (q (w 0x72c10b852695c3 0xb5c41888490be2 0x1041d8483185ba 0x157c41888169093) (w 0x156445985531172 0x18944624831806a 0x16c418885f0c7a 0x157c40b856d0ae6)) (q (w 0x12dc2b84035806a 0x15c652e83be8adb 0x29c22b9c2970561 0x20c61bf8817893a) (w 0x9be0cd826f03f9 0x267a20fc6a5083d 0xaa621f82a901b6 0x1952352c05b0781))) (q (q (w 0x197242fc6a90392 0x2a9a459c0c3019a 0x22e6067802f005a 0xcee19d83350d55) (w 0xd44608aa913c1 0x230621685b2806b 0x7ea462c1c10419 0x1132017c02f0072)) (q (w 0x1d0a1c1c383149a 0x8462b58211053e 0x1c1448684cf1489 0xd40b8832d0d86) (w 0x1a9c38984ac853f 0x1c4e02d8a348d4f 0x22cc32e802f08c5 0x8462b48210805f)))) (q (q (q (w 0xf7c531848b095d 0x1e3c1bf8953073a 0x1d3c46688f90862 0xfec05b87551296) (w 0x197441883c8895f 0xdfc25783df14c6 0x1d3c46688f90f1e 0x2dc1fd87551296)) (q (w 0xb3c43143df8156 0x252c38944af909a 0x201a389c3a90eaa 0x18e425748078642) (w 0x7f412381d6933f 0x241c3cb49e183f2 0xadc51882cf0bae 0x2cc3208603100e))) (q (q (w 0x194c34989e1032a 0x1c4c07680c3016e 0x1d5c351897d019a 0x267e320899f0752) (w 0x7e2256c6390959 0x33402584630072 0x1a4c07689e0946b 0x28d41ef865308c6)) (q (w 0x1c243ab86a30862 0x291605580b70e9a 0x279c526c8071461 0x29140ca80b30c06) (w 0xea44cf87130c82 0x2b9415b4a5d8bca 0x29c616788070f2e 0x2a9e31c82cf1099)))))) (q (q (q (q (q (w 0x2cc522819514e2 0x1c4c52e85e50752 0x213a389c641133e 0x23f24cfc001059e) (w 0x7ec0cd82490706 0x28d416185c50536 0xf7c0e4888f0096 0x1d5c35186cf0bca)) (q (w 0x50c3a788cd11f2 0x1c2406788cb0862 0x298a1efc3a90e9a 0x267c38983df06fe) (w 0x17941d4874f119a 0xb3c40143df8c82 0xf7c32088050e27 0x267e0be870491fb))) (q (q (w 0x1e4c258845b148e 0x1c2406788cb0166 0x180c22483a90e9a 0x19041ef880511fa) (w 0x216440386c487bf 0xf7c059864113ce 0xb3c2bf884291fb 0x25f406783210c5a)) (q (w 0x23f44be80cf154e 0xfdc1e448fd87be 0x22cc001821114aa 0x117406180cf06d2) (w 0x252c22583bc8007 0x117407683a90eaa 0x87c20080728423 0x8e407f81010dfa)))) (q (q (q (w 0x4bc52681290046 0x1e644318171065a 0x1f6441b87b910ae 0x23f21b4c641006a) (w 0x12fc00142118422 0xda2001c2ad019a 0x2fc25886030c72 0xf6425b80cf0192)) (q (w 0x1794108844d0006 0x1d3c47c874d0862 0x23f41d487551296 0x1f02001c0b70166) (w 0x2a42108c16f02fa 0x6e40b781fd068e 0x1edc3cb818d032a 0x12bc1678a711086))) (q (q (w 0x18e401a8357147e 0xc1d487570d46 0x32406780b307be 0x6b451a400381da) (w 0xbe348802f0cba 0x1a941ee87150959 0x1d544a5844b0916 0x17941b7802f0166)) (q (w 0x1d3438480b70156 0xab41d487570d46 0x6a446140ed8862 0xf2445887a90c72) (w 0x3b4226837b097e 0xfec059874f11f2 0x17941b7802f08c6 0x1d3438480b70156))))) (q (q (q (q (w 0xab41d487570d46 0x23f400184b70862 0x33c389400387be 0xbc3208804805f) (w 0xa7c40d402f8006 0x203c22486030c72 0x232c22d84c50f66 0xea43a68709005e)) (q (w 0x267400180b30f26 0x1d34384802f1196 0xe22d80030752 0xba2017c641103d) (w 0x1ca076c6030006 0xfbc14784bb0012 0xd94094812f0202 0x20d456c8327046a))) (q (q (w 0x1ed440e834b0422 0x2e44bb8639006a 0x3b44be80c9019e 0x267c40f40ed8006) (w 0x116c22486030c82 0x2e441489770962 0xe31f80ed0006 0x1aaa076c0b91001)) (q (w 0x12a435442358536 0xda60f48530853f 0x18b4524857514c1 0x15ac2b4874286df) (w 0xf7e34989e086f7 0x21721fdc64113cd 0x166c29a44018c82 0xa540cb81aa8897)))) (q (q (q (w 0xc9c41b41ab833e 0x1274378444d8f2e 0xc1c2b9445d894e 0x12a61938364893b) (w 0x1442256c5d30a21 0x34c50044af8a9a 0x12be27e84ae81a7 0x15a6415882d11d2)) (q (w 0x1fa10fc035043d 0xd41a3407f806a 0x15ae01a8668868f 0xca22b9c035125d) (w 0xd41884329806a 0x19a601a89be8623 0xc62348c03513e5 0xd40054319806a))) (q (q (w 0x1c4e01a887a8017 0x42142c0350509 0xd400a4011806a 0x1ab601a86ac802b) (w 0x12ea38ac0350e31 0xd413b44bb806a 0x123601a848c84ef 0x2a1a38cc03513f5)) (q (w 0xd44b1487b806a 0x1d1e0058746806b 0x22c600580150e35 0x79413f859b0e81) (w 0x23f600a86fe9167 0x2c00a80110e79 0x258e0f68002925f 0x1e32447c295111d))))))) (q (q (q (q (q (q (w 0x84610887a302ee 0x1d1e00a80110e8d 0x1124414899f12ed 0x2c00a86f4933b) (w 0x26fe27d85048deb 0xa4f0c0b91039 0x4447e49e785a2 0x14740ea48fd8016)) (q (w 0x27ce05c88288a3b 0x20aa4fdc39d08c5 0x3644fd4a018172 0x10c44b6814293f7) (w 0x9e4141821e92db 0x5c40be87b8946b 0x291e0bb87b6948b 0x87a28ec51d0e85))) (q (q (w 0x20da1a7c351069e 0x207a3a1c9e705b6 0x1d0e3a1881d05aa 0x1bd24bec0cf12f9) (w 0x4445846f58022 0x279e1a2821e9163 0x14120eac24d03a9 0x291c4204a4d8aea)) (q (w 0x1cc2118098948f 0x14720d7c1af0406 0xafc16086350682 0xadc10281ae8a3b) (w 0x44044851d0526 0x194c1e4869307b2 0x437e802b0cba 0x53a015c2db0572)))) (q (q (q (w 0xa4c04582bf0666 0x3a415b800b043e 0x140d9806f00da 0x40408180ff0056) (w 0x201c522812f0252 0x2cc05580b70f32 0x215c3ec88630f72 0x116c16d80cf12da)) (q (w 0x12c44b185e50862 0x1d3426184bf098a 0xea43ab86cf0572 0xac4ce881e8057) (w 0x116c25886390e86 0xae31f80030c06 0xac001897d0e85 0xae1a489e68007))) (q (q (w 0x16ba074c63f1051 0x3fe41588e90ab6 0x6be05580b70cb9 0x233447c84fb0705) (w 0x132426787468367 0x2e43208002840b 0xe0e2d180608007 0x117a28ec42109e5)) (q (w 0x12b231ac39b11ae 0x12b6506855b0afe 0xd923a1c33f0d51 0xb6c42e496d8976) (w 0x258c00188150c82 0x1d324bec003105e 0xdee14a860506f6 0xdec42382d50801))))) (q (q (q (q (w 0x258c001881512fa 0x21fa001c4310bca 0x27ba1bdc0e101b6 0x14c2200c95911ee) (w 0x1b941de481594a6 0x258e05987aa908f 0x208c47888f712b1 0x18f446348f7905a)) (q (w 0x267605987a292fb 0x25fa4f3c0b30f19 0x166c296497f8362 0x2976546814294a7) (w 0x195e30a84cf0cad 0x1c12530c4cf0eb5 0x231c19689070cae 0x133c28e465782e2))) (q (q (w 0x29c61f484f28e0b 0x18b430a85850eb5 0x2a362ce85b2950f 0x2a462bf855b0a25) (w 0x18d22c6c58d043d 0x33c4ac4aa78962 0xe6c1dc86e30e12 0x2a7428943b98862)) (q (w 0x2aa60d783c8953b 0x702571c3970285 0x235c4ac41c1800a 0x11ca572c82d1046) (w 0xc9c40f4ae98bde 0x40c3ad4aeb8f2a 0x2bd603088ba95e7 0x26257bc16511b9)))) (q (q (q (w 0x20e2104c20b0412 0x235a105c7110d9e 0x50a4fdc9fb073a 0x10b43bb48d791ae) (w 0x2be60a9816509e6 0xe4253bca7701e1 0x144c1f38afb836e 0x157431285d30a22)) (q (w 0x2bf6168884a8abb 0x279257fc2df0006 0x1e22580c00305b6 0x54c0bd84c511ba) (w 0x1d6c32b818b0f8e 0x231c19686c3121a 0x11244b1845b090a 0x195e06788ab0862))) (q (q (w 0x190c0018aff1602 0x2bfc16d886095ff 0x187c2814aff8006 0x2bfe16f8afe8c3f) (w 0x18f4580c2e1103d 0x2bfc41a80031066 0x16d414687769607 0xee42c88057082a)) (q (w 0x10c441688f715ca 0x33c00188330abe 0x105427c856e8773 0x9b42da8a53072e) (w 0x15cc51a80350b36 0x23de2fa855f0636 0xd610f803514a5 0x23dc31485d30c2e)))))) (q (q (q (q (q (w 0x17d424685750b0e 0x17bc05987950772 0x157c3e8882b12c2 0xc41982d9103a) (w 0xa3457b87768773 0x3fe2c8862f01fe 0x1b3c3968acb057d 0x23de4ac87110e1a)) (q (w 0x80c0db86470721 0x20b42b484fd1522 0xee428080ff11ee 0x11242af861d0862) (w 0xb6440e8339019e 0x2bfc58180031066 0x3fc321882881ff 0x2bfc4198b0115fe))) (q (q (w 0xe7452140ff8006 0x15a63678aa28773 0x13da47bc3510599 0x133c3ad8acb884e) (w 0x49a57bc4f10992 0x18ec42b4aff8206 0x190c4564b038c7a 0xe8c1d08a42960b)) (q (w 0xe8e3ce88ca8743 0x14d23cecaf30295 0x174c5484af39342 0x28d412d4b07941a) (w 0x5a218dc31b0ae6 0x15fc18d8125146a 0x121457b41698ab6 0x2c26529821e8637)))) (q (q (q (w 0xd3c16685db054e 0x185456e4b0b8bfa 0x3f607e8136961b 0x4de13685730d59) (w 0x2ba2587c175158d 0x6345484ae9919a 0x2c4e05c80fe9623 0x6aa58ac9110139)) (q (w 0x120c55b41ab833a 0x101c1ff84f2962f 0x2c6e15687ae9633 0x22ba4efc41d13bd) (w 0x2c5258ec5530ab2 0x1414393871f0d46 0x7c258ac4fb033e 0xaea0f8c82b12c2))) (q (q (w 0x59c4ae4b1f946e 0xd9413d871292bb 0x116c2248b169643 0x33c3314b1789b2) (w 0x20b440e88011647 0x2e416b84b705ba 0x20a258bcb13162e 0x9745294b2585ba)) (q (w 0x185c53e821f164f 0x18a40be8ad90ba6 0x18243e88977064e 0x100255bcab705ba) (w 0x20b440e81cb019e 0x2cae21882dd1653 0x18744bb88e915b1 0x2adc5958b2d85ba))))) (q (q (w 0x2002592c0b9164a 0x2e45928b2b85ba 0x2c5e5898b1705ae 0x144428983250fb5) (w 0x2ca44154b2593a2 0x17e42fa843105ba 0x13141a183a29653 0x2ca42808b2c965f)) (q (w 0x2e459580b9162e 0xb5c40e4b139626 0xeac40f4b1785ba 0x2c4e58980b91653) (w 0x136422d84491321 0x20b2595cb130a6e 0xb7405c8829156e 0xab79656))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,515044718053547161499015979150),(21,869299743725289634),(23,105565196853300),(25,1026920227353051177),(26,609136625549358421578226147490),(47,11275468937),(48,1071984270166769830),(50,15385147562957692182545),(59,136350716665896),(60,262470492037476332793527459884),(63,4422080338314117699579800034803847),(70,113260906021007),(78,886454532439467932373360123940),(82,968373436358566035),(94,25389877416327517323706372),(105,1396163717401862163),(116,123157382897716),(118,98967321485352),(119,7563957791726800871560),(121,1013416031178432666),(125,10404382508832086253586),(126,389329884951174371177438964367626783047694),(127,761165517469425716),(130,1130525566757953671),(137,9335065929974206136480),(138,9076798002144061571207),(146,139103590383803),(155,626472017376638409371349696669),(159,1004406081668227212),(160,1004390138615357580),(161,1540278906820018231),(162,139101979713693),(180,9335083939422497161373),(193,8781695141208258961583),(194,139101979811997),(195,136903627808937),(196,1062977070844739758),(197,123709555335328),(212,139103590326429),(213,51509734935509093791522631834990166022),(214,10773348927599706152964),(215,224855832674310),(217,1032477055450162667136184107085),(222,810742502202318980),(223,1026915284316102788),(224,1026919682631049351),(227,2150190453584585897409895756611588),(230,10920940922624901677063),(232,421967749342159459622661963987299036446724),(233,10846928735012546469894),(234,10847144917140509089798),(235,10847144912193109417990),(239,1071983718196240553),(240,74357129229057803783684231),(245,819750800968704134),(248,4624835079482595347197479866499113),(251,3800484172986658979881),(256,1121523314164293729),(258,8302039248048468779060),(260,8597119579990615269518),(261,1544798997779505174),(264,869283245211238428),(265,31133566412661804285370376),(267,89767022214937607485693993),(269,8560320698775009263749),(271,102266259734690),(276,107598678058756990325727277),(278,3468379737512246239240),(279,126034501461787381667758092),(282,14905446623357811671084),(295,1396146124410445839),(296,1071984270166507591),(297,886396201694690895436865437737),(301,1062977069301235887),(302,869298093920936096),(310,1108012515215138985),(311,89464348029149190027550728),(315,869296994543542434),(322,869296994543485073),(335,262474118076966323544475885574),(338,1013431976445862045),(340,959367336615452819),(341,837769598330101906),(345,1117020816129425449),(349,609136625549358428175966994566),(354,2109625640725028670359478737354774),(355,1396146124611698710),(376,126035017979635242799349786),(381,609136020754362200886062203014),(388,9076798003793396162710),(392,869298644079460514),(396,1139514621721690274),(397,74961702814827057358561400),(398,123709957996577),(404,851279847053607069),(413,1819512527936544812),(419,869299742987010207),(423,860288145685758111),(425,549703412597448901392638066830),(428,84930876043463644256976904),(430,70126147164355531113824388),(435,80273342496835),(436,74357498236005667501957255),(439,881489779466072368049476640836),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(445,9150409306713055330424),(449,8744801653059497803942),(450,11953940565911115702276),(455,125358554316997),(456,116561924366468),(457,125358017388676),(458,125358554259588),(464,2150190460839210870385628521054212),(465,28412966877252667945926678),(466,12027736550504854511622),(468,206716307046485),(469,1139547607808778304),(471,75264709114047156589224070),(472,126457663250566),(473,126458200121478),(474,287233524912174886024647409672),(476,2150158273491163044394182490865668),(481,8302007725051912388767),(482,1139534415481462938),(483,123705796321361),(484,15053020595190753755202),(486,923326993851793540),(488,932334193106534532),(490,986377388634980484),(491,119860593524899),(495,7951437456570546440298380358909958),(497,15053034108739421585474),(498,1026937271394050132),(508,13208337187768711651407),(509,16913006713),(510,13208332683068297371689),(512,3800484190580791099414),(513,8302007728897048961169),(514,557140121031335525053537443990),(524,15436906723),(527,262472305868950137102397882384),(537,12544308441011691626564),(538,138551350796352),(546,1139540462594072772),(547,981902380739747986),(549,9076838540037124907174),(550,9334903781686459678748),(558,119688268305299409180672066),(563,7932955736241568268438),(565,2941225),(566,292764214899236872),(568,999917878962077846),(569,881489781753175892616410841156),(571,981885336094474395),(582,9335115477814028288157),(590,11363757363134139375652),(592,70126147164364328817426564),(593,89464348038150891455676424),(594,16711868629),(596,9334921800490532733085),(597,138553766912117),(598,139103590449321),(599,129757876101316),(602,163279624388616),(605,106115355779234),(606,869299194304913553),(608,1540281106178916383),(618,138552692973652),(621,7261652348774667755353967336112166),(624,1396198901773951014),(631,1139510223473770653),(639,139104999022653),(646,1049447026616762533),(647,1139536614101786781),(654,123709957988512),(655,13208364209916567371863),(658,986391683225870493),(659,10920927384338228887560),(663,13208364209366676987945),(665,15385147564608570695757),(683,116561924366501),(686,76473745632149423026479273),(689,1860038328989442086),(691,4624946528543653260316782678548637),(692,1950106471568433205),(693,9298230997419579277484),(694,1540284404713701431),(695,287234733948715503539704086596),(696,1697914239492603912),(697,1139514621251829917),(699,13134644787616005505101),(701,1639370194458083372),(702,1639378441399271468),(710,9335119980315284979874),(711,1135037413527748780),(715,1648378493358686254),(720,131407076245678),(740,206716307144745),(744,188023401275411),(761,8707908163813707849909),(774,103374594981762691779313686),(781,5111776354931606614421562975297691),(783,881451091183166767883663155268),(794,31435871762645741942112264),(803,1139538264174731440),(807,131401304367238),(808,1071984270166614182),(809,1769950938648330244),(810,1787965337157812228),(811,614072967954219193337771630647),(812,32038895664264827462058000),(813,1823994134176776196),(814,1842008532686258180),(815,945855437886111891),(816,126034501659974905484714052),(817,3800452665381587591190),(818,3383607),(819,3547445),(820,869298643609600157),(821,14462598659849064669190),(822,247718872374042632),(823,3514641),(824,4464634540571238776840),(827,3449113),(829,3514649),(830,3547417),(832,3383583),(833,3514655),(834,3547423),(836,3350817),(837,14698610901),(838,3252517),(839,981901280825409620),(840,1139516821281816738),(842,3252519),(846,10957658747848140128288),(847,3481897),(849,3547433),(850,1477237857751433257),(851,2515281263158786803703400460992540),(852,1783483730447679532),(853,1819512527466643500),(854,76473634933671680831619234),(855,14942340130748496445506),(856,107598678076773038303813637),(860,3350833),(861,9187550532977523703905),(863,257522055762161382530610438152),(865,139102919237789),(866,16980418748),(868,3137847),(871,3547447),(872,71939646596776409890603142),(873,80273342496875),(876,3547457),(877,1130533264211607716),(878,3252549),(879,7674633752569565028492),(883,238054401114120),(884,4624864790042947868979174089867272),(885,2941257),(887,136903694934185),(888,14610298737421724516418),(889,1396151622304178198),(890,981897982156013608),(891,1026900988382969956),(892,954843394345042004),(893,139100368961693),(894,864771401797632064),(895,1134987379439861884),(897,117660629868630),(898,123708950970527),(900,3383639),(903,2924825),(905,1139514071697440930),(906,1026940575633998021),(907,963850593599782998),(908,1013429776952729733),(909,819735405523927094),(912,9224412492627606724791),(913,3481957),(914,1396151622304153631),(916,138550545686580),(918,3481959),(921,37480722203628425615786028),(926,1035908187637710950),(927,105565330874422),(928,71937838568131166416920721),(929,14610298722576773791788),(930,1008886589873487968),(931,981897982156111924),(932,206716307021865),(933,107598382910851808959569961),(936,9224227824150620070042),(937,197370458308712),(940,126034354072493372836585513),(941,1117012568181407864),(943,3416445),(944,11437373174605322534943),(945,3383679),(946,8560329705973257527462),(947,1071984268623077543),(953,136904768757973),(967,1477236208819634217),(973,252559716987521837668862312452),(974,41210571074357361143712565876545994872),(983,1139547610291798184),(989,1121531562716569813),(997,287233222680611878381157646344),(999,7564052382712339865754),(1001,107598235332395619655786537),(1003,222655534047238),(1005,887308094182588581),(1006,76473007636265341965115548),(1007,1139536064345972893),(1009,126455112474729),(1011,15237433991081509568534),(1013,139101979844796),(1015,127555160891473),(1017,16846069956),(1018,1396149423549374502),(1019,125358553636981),(1020,886458763938104537795170590758),(1022,886458763716739078921877053478),(1027,1139514621720789020),(1028,2941239),(1034,74357498236005668575559814),(1035,12544348983853698424900),(1041,1035926876180766772),(1048,12544348983854369562709),(1052,1396180210076278806),(1053,119998505593084561080893444),(1059,1873554624288948232),(1060,126457663250575),(1064,123709958062287),(1071,17613609726801645310645872814238875652),(1075,125356406153333),(1077,1026919679208005684),(1079,1135032458745421929),(1080,206716307046453),(1081,93393799696301145501483044),(1082,103374594981762692249214998),(1083,14295908421),(1084,1860038328989499447),(1085,71939646596761015184359593),(1087,1116972980930379896),(1089,1787965339640979460),(1095,13909236889828251312135),(1102,981902380337037398),(1108,1008926177124515936),(1112,981897982156128310),(1113,1040432130981879953),(1116,12618969110134265028615),(1120,1071986468787191953),(1122,4706083583113257583045430704406660),(1124,1540287703718486098),(1125,1540282755446382614),(1126,3416421),(1127,1860038328989564950),(1128,3468379737510031573000),(1129,1108009767241474203),(1130,108313439240333),(1131,31435281412782840919547912),(1132,31133308234813112372609032),(1133,2287643984012358369288),(1134,3468379744107101339665),(1135,1540282755446104086),(1136,16846094549),(1137,139104060375253),(1138,1396149973036736534),(1139,11437373172956055117855),(1140,1067452076055625780),(1141,1067469668241670228),(1142,16980566252),(1143,9297884160865784561694),(1144,13208364209916567396422),(1145,9150310206077084893214),(1146,8302007728900270194847),(1147,74355690216367624021074070),(1148,3416405),(1149,1396163717603188789),(1150,1135026966690889852),(1151,138555109081185),(1152,139104999710901),(1153,14497276117),(1154,9261373529272213880982),(1155,139104999612573),(1156,13208364209916567396439),(1157,3416373),(1158,16980222140),(1159,16980082797),(1160,3383655),(1161,3800484194429417340950),(1162,123158188204128),(1163,1139538263033618601),(1164,136904768807128),(1165,9076798001593970114583),(1166,1026940575633997924),(1167,9076816018191838306482),(1168,153933775552529),(1169,1121514517600829504),(1170,16980025517),(1171,11363716799950899028004),(1172,1540282755446358035),(1173,9224371956382669463709),(1174,1396149973036736550),(1175,1035947774888738918),(1176,9335178488075764588690),(1177,3514711),(1178,2810167),(1179,9335160511064878760114),(1180,13134536697924198768681),(1181,1026926273861558336),(1182,463924093771915295),(1183,1044961022799618212),(1184,136904768676053),(1185,1400671166997774358),(1186,100067437764742),(1187,26297162157928486757777430),(1188,14497259589),(1189,3514697),(1190,846771848440160389),(1191,130857453854769),(1192,153941761589256),(1193,1531279404817883218),(1194,98966516178996),(1195,1477236207812902953),(1196,1540287703248683030),(1197,67102393593621030745907350),(1198,1261061224729329681),(1199,117658348167263),(1200,1026919676791791668),(1201,136349911810133),(1202,1477237857080344617),(1203,7084401004151520624668),(1204,1396163716931960851),(1205,2924873),(1206,7121298999747663904928),(1207,105565196656692),(1208,138550545711189),(1209,3481929),(1210,180871810433032),(1211,12080873557),(1212,1139531116677685405),(1213,846764701413154949),(1214,138555109081153),(1215,9335097462319832473769),(1216,11437445230550092947487),(1217,117658213859381),(1218,1135044007442743360),(1219,170427993604127),(1220,105564391350312),(1221,105563586043937),(1222,136904768684245),(1223,1333121018595975206),(1224,9187586561774072807636),(1225,139104999710893),(1226,138551351017569),(1227,138552827191382),(1228,1121513960731312182),(1229,819741999438938135),(1230,123155772080213),(1231,74961702850856957379092637),(1232,117661570228358),(1233,116561118240852),(1234,138548935098421),(1235,107598678076773038303895588),(1236,1026937827123363972),(1237,8523404687681584226503),(1238,1333122667527872550),(1239,188023401275423),(1240,124825649627337670324174870),(1241,100066027806774),(1242,1121523316177813670),(1243,138553498476640),(1244,9076811514592278274246),(1245,74357239909522245437104278),(1246,287234733948715503539032981512),(1247,107598678076773038438522916),(1248,846771848775729309),(1249,123709957972128),(1250,1013428677844263072),(1251,1013430327178879136),(1252,9076843046387409543207),(1253,123709488275652),(1254,881477691019240220427899650084),(1255,138552693170293),(1256,139105000005820),(1257,138552827387990),(1258,138552693170260),(1259,138550679904310),(1260,238047958712351),(1261,1396163716931960863),(1262,136904768757975),(1263,12101532540045590077457),(1264,100067638419510),(1265,257522661221316971963724644374),(1266,136352327770232),(1267,86871888273438),(1268,13208337187768912715823),(1269,9076816013242291151026),(1270,846767450393649285),(1271,1612345298226176038),(1272,139100838797477),(1273,123157382692949),(1274,9076870068535266418886),(1275,8486322015906839584791),(1276,1135032458745126981),(1277,31435281412781740535119879),(1278,963857187447693335),(1279,1116998822607650870),(1280,125356405981269),(1281,130307430326404),(1282,15235457220),(1283,103374594950228149008785430),(1284,16980082875),(1285,887303695062114436),(1286,16980590821),(1287,108202698242201285109932073),(1288,108202698242202934377373737),(1289,107598678058756990325923876),(1290,138549739921448),(1291,1261055728781877256),(1292,981897982156210240),(1293,14905446628855839596585),(1294,11437229051169969717255),(1295,6936846556150277352341345514569732),(1296,153934379614230),(1297,1396149973036711967),(1298,12101532542245754421256),(1299,163424407381515613988601249796),(1300,125358017388685),(1301,8412674679793524146333),(1302,9150553421901131186296),(1303,8412679160296561352741),(1304,9150449855054633828516),(1305,37480722203630075017445425),(1306,102266461036706),(1307,131406002446470),(1308,11216408561937858002960),(1309,1396146124343336982),(1310,65893393982529255817584773),(1311,869298644079050780),(1312,107598678076773038438522948),(1313,262470492037476332790507159556),(1314,1013398437381013534),(1315,7121262956101197283358),(1316,139100838863012),(1317,139101174407332),(1318,107603142224867673034735652),(1319,14430150852),(1320,107602773289988398068310052),(1321,9076843046387410395302),(1322,1477237857751449641),(1323,108312969494662),(1324,74357461157846294518423702),(1325,7121298999746992775313),(1326,257522661627167870579594682406),(1327,65893578449967793822720146),(1328,74961702855362755492569208),(1329,13134604256868827963460),(1330,7637744768021773295756),(1331,1040449725315408017),(1332,107603142224867673168977988),(1333,116558702215221),(1334,9076843046387410460847),(1335,123156577591336),(1336,1067476821644779680),(1337,16644571233),(1338,14228357173),(1339,3837283092687319384072),(1340,1044961022799421613),(1341,12617996332616766644255),(1342,130303739035805),(1343,1062977070912282788),(1344,129754184147025),(1345,1540287703718486038),(1346,1121527164602982497),(1347,9335183041156770922616),(1348,272378244514564324466885181462),(1349,16980476083),(1350,1062963875161702575),(1351,15101255893),(1352,1139536614974103716),(1353,9335097462319832539309),(1354,116010960257179),(1355,3088695),(1356,123709554950289),(1357,864795044384989340),(1358,70126147164364328347664516),(1359,1648378493358686257),(1360,1067465272343003277),(1361,1396163717401862197),(1362,188022327492639),(1363,67401451830201503955058696),(1364,32039855016569795229794310),(1365,71335183677961894102401192),(1366,8707908163813708038348),(1367,1121518367436087431),(1368,117661570228361),(1369,136904298897618),(1370,89464348029142593159110664),(1371,626472924587340764839196401728),(1372,9076870068535266394247),(1373,123709957603409),(1374,68009715161149554038136982),(1375,12617996332616565317651),(1376,1139527267179266180),(1377,11437445230550093045801),(1378,1261024939570503688),(1379,123709957603473),(1380,75264118773202451481403598),(1381,123709555318944),(1382,89464348038150891925479432),(1383,1013428677843878047),(1384,549705528586604144961552375943),(1385,16711999704),(1386,1697904892972613687),(1387,1333122667527872548),(1388,139104060186781),(1389,126457663250599),(1390,139104999710877),(1391,1396220891536703510),(1392,11363649245956354228265),(1393,1540340479806816311),(1394,4665399898689308347188571814412296),(1395,170427993727007),(1396,1032518466545938241309106675780),(1397,9334903780586948034588),(1398,1013431975909269661),(1399,136904768684247),(1400,1139538264443338916),(1401,609138438938087858917432672390),(1402,74962182511230070920511590),(1403,9150598489234090483832),(1404,8302034731246983479329),(1405,8449563661043385049253),(1406,1116992224732577846),(1407,986376289995956364),(1408,1121495274603675700),(1409,15033958525),(1410,138553498501185),(1411,139103590228132),(1412,609136625549358421578226122914),(1413,574474000446782233771974582422),(1414,139102919336093),(1415,123709957595281),(1416,1139536614974103715),(1417,9335173954784692183104),(1418,287234733948724512386548408361),(1419,136902150111284),(1420,123708951290016),(1421,1139547610291699765),(1422,136904834859108),(1423,4990064567963310287404147288637574),(1424,76471679389625041353441425),(1425,463922444504588329),(1426,5132068671078698985357999112356008),(1427,609136625549358425427590635680),(1428,1139547607807819828),(1431,3210116305033713934358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676425,get4 s2676425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7455b854301d9 0x207a55bcb1305c2 0x2cae40282df0172 0xeac3d74b2d8a92) (w 0x2cb442c8b2b03da 0x1f6a55bcab71626 0x144428983250642 0x2cc605c882c965b)) (q (w 0x2cce55b85f505ba 0x2cca59ac1770f65 0x2c92599cb130a76 0x187405c882b11d2) (w 0xb742e685cb0a6e 0x2adc5898b3305c2 0x7b41d582e29627 0x2adc2fc8b131656))) (q (q (w 0x15340c28aac956f 0x2cba556c4fd0afe 0xc943f54b1381ae 0x144c01387db0722) (w 0x13f42bf854d0a22 0x10e02185308fb7 0x1444592c1bb1581 0x22d427e857f0a26)) (q (w 0xd92595c5370a92 0x151c4514b2f8d22 0x151c4004b33901e 0xc845924b379056) (w 0x15fc3ed85130a22 0x14dc3f1881109fa 0x6dc5608510964b 0x2b0627e8a910afe)))) (q (q (q (w 0x53c0a384c908ed 0x2ce605c883288ef 0x291a59dc34712d9 0x2ce259ec0cf0192) (w 0x133c2024b3f956e 0x16bc2cd8690880b 0x20b4474828b1582 0x14dc30e87d110d6)) (q (w 0x151429f8b250172 0x112459f80030a96 0x17bc466836e9583 0x13d44554b3f86fe) (w 0x54c20a84dd0962 0x1c2c078878f1196 0x121459f86750dca 0x33c02d845b0892))) (q (q (w 0x258c55688ba89bb 0x198e06784490cc6 0x12dc45588f309e1 0x22d433184b1098a) (w 0x116c224848509ba 0x137655b8ac10642 0x198e2a18b2b1175 0x27fa092c1250975)) (q (w 0xc84224866309ba 0x2b0226ecab71582 0x2adc26e881905b6 0x112416d8b2489bb) (w 0x137400185450a96 0x166450c44dd9582 0x1fac4e885af0c2a 0x2aac28882370462))))) (q (q (q (q (w 0x216c2bf84fd0a26 0x7b42a3854110b2 0x2c2c3dc46638a6e 0x2ab63ec80bf0192) (w 0xe441f3848d0fb9 0x13f45488511036e 0x14fc42c885b0afe 0x201429b87d90a8a)) (q (w 0x218400184490cc6 0x16da331cab709ba 0xb4441b47dd8b0a 0x21842a280029523) (w 0x216a560c4dd156e 0x6d428984fd0a7e 0x21642bf854b100a 0x218400185371582))) (q (q (w 0x13763318ab709ba 0xf5c10f46638c86 0x185c35d859b0b32 0x16142c385d30c2a) (w 0x2b062c3821e956f 0x174c30b8a6d0c5a 0x3844d04b2b8c52 0x79438280611616)) (q (w 0x1d6a585c57302e2 0x4a4097810300e2 0x294c12b85ae9683 0x9843b34b438b36) (w 0x1d9e10f834f059a 0x144a4dfc53d137d 0x18aa118caab0462 0x17e44c8462b8c2a)))) (q (q (q (w 0x2d160e180609323 0x10542ba83970add 0x2d26536821e968f 0x2c2a5a5c5d30c2e) (w 0xcbe2b9832f0b36 0x17e43e885531655 0x13ec48789bc9617 0x2584585882d1046)) (q (w 0x16c41585490bde 0x2c2e1cb88d0921f 0x18426280c902b6 0xcbc0f2859b0f6a) (w 0x116c2a989770ae6 0xf8a5a6c7d109ba 0x26f406684c3035e 0x2b940f884fb0c6a))) (q (q (w 0x243c5a6882d1046 0x2584410843100b6 0x20ac2a485ef1052 0xd5c33180b905c6) (w 0x1fac2ab41f189ba 0x27442e985110a26 0x7c21f1c5590afe 0x22aa0f8c0ed0f5e)) (q (w 0x7c459c45578cc6 0x18d62a68a7e83e3 0xc042ba88730561 0x243e26784ec90e7) (w 0x11822c6c6170b19 0x12c0784935926a 0x18a42c6862c93a3 0x79447b458d8ae6)))))) (q (q (q (q (q (w 0x29fe43c867291ef 0xe8c38585c515d1 0xac21d1c37f1196 0x17f447b4ae5832e) (w 0x466248811891ef 0x28e0518493088d 0xa9e153872105fe 0x22c043826515e5)) (q (w 0x1c860128a0a8927 0x1f4a505c3ef1541 0x64c58847d38a7a 0x29b62fe8a6c9543) (w 0x2b32260c4370981 0x11f456445418a82 0x17262f385c89593 0x2ada418c5ef1061))) (q (q (w 0x17bc1da4ab78aa6 0xe861b583a0876b 0x1ff2249c25f0925 0x14f458a41cf839e) (w 0x2760cf809c8ffb 0x1f7a09bc555026d 0x14ec484450f8a1e 0x85e2f882168fbf)) (q (w 0x7c23fec5f10ff9 0x122c353490985a6 0x18b430b8ac08917 0x15ce2b986a78c52) (w 0x18a448686151161 0x157413c85b69583 0x244434f809c8abb 0x172c2eb82cc959b)))) (q (q (q (w 0x29862648a6095d3 0xc62579c6431155 0x109c3f585ad0b36 0x18d428881bb0722) (w 0x1fae2bf854d09fa 0x1182404c8090a45 0x6cc49983a1097e 0xb1416186c70d9a)) (q (w 0x251a0d9c1cb0a7a 0xb160678a5d0b8a 0x228c45281cb0801 0x10c422483e315a6) (w 0x203c420832d019e 0x120c1698663133a 0x155c224845b03e2 0x100605987908743))) (q (q (w 0x292430b823b0acd 0x241c19686c30c5a 0x159c48489b28acf 0x1dba331c3a103e2) (w 0x105420d85b504fe 0x594563876e9213 0x166c4848a7702a6 0x12fc37886290632)) (q (w 0x41d184b10986 0x154c26e83390572 0xe8e1bf87a9019e 0x9bc0e2829b0d51) (w 0x1b1c34d82c3057e 0xc643118b428edf 0xe8c2e9876f167e 0x15241bf89fb0caa))))) (q (q (q (q (w 0x33c02d87a90f4a 0x10c405b80b30156 0x137419c82b90002 0xe8e20085530bea) (w 0xe8c3b7c0b30f25 0x17bc0d943a38ace 0x33c3d487a50f4e 0x10c405b80b30156)) (q (w 0x35c49a89da8367 0xe8c0d947a9898a 0x159c33183390ede 0x6ce0f884dd0742) (w 0xe8e0d482d31365 0x198e0e5854313c5 0x33c33187eb0f4d 0x100421884490166))) (q (q (w 0x6a43b784dd0672 0x6cc0f883a10746 0x7c42b383a08367 0x13ca0f8c1b312c6) (w 0x20ca1d0c17114c2 0x6a64b180b90352 0x27ca0d9c1f10366 0x20b20f8c4dd0c86)) (q (w 0x6cc07f853b15a6 0x198e33e89208747 0x10b43888af90eee 0xe5c2da814309ce) (w 0x9e4303826d0b36 0xe8c29d882d0ae6 0x1f444bb84311402 0xb644f080cf09ba)))) (q (q (q (w 0x7c40d980ff0a6e 0x23a42ae41f18172 0x163428084490c3a 0x14dc0f889770fa2) (w 0xb7c0d980b901fe 0x7c62ab80ff8366 0x212a1d1c0ff1671 0x6cc30e82d10cae)) (q (w 0xe8c0f884d901fe 0x3fc32084dc81ff 0x152c2a2881081ff 0x7c61f383908367) (w 0x87a1d1c4c909e1 0x18a226ec3191412 0x152441545578ba6 0xcbc595455d9002))) (q (q (w 0x221c3de879f065f 0x22cc2b9458d8bfa 0x1f043c187a30caf 0x1f1c19787aa9167) (w 0x5842c688b30f76 0xcbe2fe815b02ca 0x1dea459c6150c49 0x20dc4c587b90cae)) (q (w 0x195e0b3815d0fb2 0x20f2474c557164d 0x166c2da490985ae 0x15cc13e8364926b) (w 0x20c0a7498b864e 0x79457449db899e 0x1c4e1b286290e26 0x18a4389818f15d1))))))) (q (q (q (q (q (q (w 0x176c24984768e27 0x1c4c193869111ee 0x2fc06487b50696 0x11de3e885fd08b6) (w 0x1fca389cab70c51 0x185434749e3804a 0x5c448686290e0a 0x10b449a49f38f3e)) (q (w 0x1aaa4fdc573051a 0x1aaa181c3030616 0xe4a182c305061a 0x10e43cd430b87ce) (w 0x21e43f384610682 0x33c15c80010e12 0x280641d86a8861b 0x182504c28f0b69))) (q (q (w 0x16ac2d1820d1562 0x8362aa84f30a3a 0x2682522ca450f31 0xe0c28e820d0382) (w 0x115a0e0c55509e6 0xe0e2ea86150e2a 0x1942524c17b158d 0xdc2328ca8b0b4e)) (q (w 0xe1c1eb8011002a 0xdd422b438d871a 0x2c38a801514bb 0x15ca55bc3d70022) (w 0xee257cc18f03ca 0xee61e083bf06fa 0x2c46026839d11a1 0x62a1efc65307bd)))) (q (q (q (w 0x12441f7868f090a 0x2b644cf8129025e 0x2c563cf832702fa 0x29f446a802b1641) (w 0x274246ac327025e 0x23543f949d1819a 0xc9c0be8ad90c52 0x2c8621e892a91ab)) (q (w 0xde41dd4b278c2a 0x267c3cf43bb88ae 0xeee27984150776 0x221c4cfc48708a5) (w 0x11940a984b10776 0xe421780f10ada 0x7b43cd888f005a 0xae400080ff08b6))) (q (q (w 0x252c3a687090cfa 0xa5406782c10eaa 0x1d5c3678aa30682 0xc3401c8464805b) (w 0xc3638480cf0fce 0xffc1c98005075d 0x16142bf85b5140a 0x9421d7c27914a6)) (q (w 0x32426288d10b36 0x163402d857315f2 0x1e7c3f0845b065e 0x7741d7425181fe) (w 0x154c2fa848d026e 0xe0a09bc5730b36 0x18a435685b507fe 0x1ebc0c2832704fa))))) (q (q (q (q (w 0x15cc2cd813705c6 0x154c2fa87a30fd2 0x2b62197cad30902 0x24821c1c3270e26) (w 0x1dfc33d83af82ca 0xb8c37989fb0d9a 0xeee3f082b910a6 0xeec193817d11d1)) (q (w 0x1e7c3f088870ae6 0x1236067899a8777 0x12fc2c6c43708c1 0x15cc1a6898a911f) (w 0x195406a883a91d3 0x266e21c8abe81ab 0xd061a081c51259 0x2b824fdc0d91439))) (q (q (w 0x228c2ba819f134e 0x1d624d3ca0d0c4a 0x67c2824a1d90ee 0x2afe2ba857f1146) (w 0x2cea3acc9490eb1 0x18a431686170b0e 0x2b405d865a9293 0x2ee081868e815b)) (q (w 0x4a2056c0ad0609 0x1e7c38281850176 0x2b6180888d015a 0x94a05dc29515c1) (w 0x1cb404e42539222 0xc16365869f013b 0xc9c59cc0b10f55 0x2cfe15682e49677)))) (q (q (q (w 0x18a25a1c709135d 0x2d3659d88e191c2 0xe041cc849b0771 0x10744ef83bf09ca) (w 0x25221dcc54900b2 0x18fc5a6449b82de 0x116c24344e594e6 0x250c473448789b2)) (q (w 0x2732473c34301ae 0x13924e6c42f0b86 0x250c3b04487890e 0x112a272c29501ae) (w 0x24942ab84dd0b96 0x21d2225c3211202 0x1d5c3a686cf0e12 0xe0432947618c0a))) (q (q (w 0x16542c9866a90eb 0x1dac31b8653026a 0x14402580550d06 0x1b3436785bf0872) (w 0x72c4c087a90cda 0x2882025c0c90686 0x1461a188790ce6 0x143c3d581570972)) (q (w 0x1f1c40c89ff0192 0xc84543890082af 0xf601e807e8973 0x20cc53982db02ad) (w 0x112a03fc4870c7e 0x3c433987e70386 0x55e06783ff00b6 0x25cc38e84390771)))))) (q (q (q (q (q (w 0x1e2433c867d11ba 0xd1c02d84bd01e2 0x16cc2bf8587116a 0x58c3fd88bf10fa) (w 0xe5c5a287e68897 0x189c46886730b52 0x1e2430b805512ba 0x55c225828f0976)) (q (w 0x33c59188bb0b32 0x20640b182cf1096 0xb6c19084b9096e 0x143c3d5807f14e6) (w 0x121c31f87fb1066 0x55e0038a0280ff 0x16ca225c2ab08ae 0x1e4a119c5870466))) (q (q (w 0x4452e44878162 0xe341eb80150016 0xe6c473466b8b16 0x57402547a98f66) (w 0x250e0ae80508097 0x2c43c649ff819e 0x121c22d895f13fe 0x1ea63d4881293ff)) (q (w 0x257c3fe804b0f85 0x12e15c800108b6 0x12c3e289f71285 0xe0c56c85750f52) (w 0x116c4af82b913fe 0x1ea616b88028097 0x1e5e05882d70f2d 0x24f43db49438096)))) (q (q (q (w 0xe0c3d482d7108a 0x12e3d7804b1286 0x1aa432c804f0ca9 0x27ec1a08227067e) (w 0x1ff449681f912d2 0x85c0fb853d060a 0xae400082950396 0x15d4528404f833e)) (q (w 0x1b042d786bb0e46 0x1a441b082b10b36 0x1c8e2a985f10602 0x152439187130c59) (w 0xb0418287a48e27 0x33c14a81cb0162 0x1ea605887a68e47 0x67c05887910e25))) (q (q (w 0x250e05887a48e27 0x121c39187a90e26 0x1ff43f84487852a 0x25242ba87cd0fda) (w 0xe0c0b7832715b2 0x1c4e3cb8487890e 0xc9c4a482d70fa9 0x12c243871302de)) (q (w 0x324028404b8f5e 0x12dc03f815d162e 0x166c34884bc80a3 0x70c1dc80610eee) (w 0x25cc38e899b0666 0x19f438488790fce 0x3c41cb86730cf2 0x1e5402d816311a2))))) (q (q (q (q (w 0x2c8c41685530706 0x20843e8882f019e 0x12dc02887b5162e 0x1ebc02588011056) (w 0x13fc570404b80fe 0x2162028c2950ffa 0x190c42d41638c86 0xee615c82e28707)) (q (w 0x24f43dc44878096 0x21cc31444ff8c86 0xb3457482931516 0x11ac29347138be2) (w 0x2c43cc446b93de 0x1c344b98a548e3b 0x2fc468846509c6 0x1c742b983510e26))) (q (q (w 0xe6c02d846b0386 0x13fc32184b70fb2 0x13ec0cf807f0bf2 0x1ebc0b143518a7a) (w 0x121c39f898906a2 0x1821a8c04b00fe 0x8542cd8aad1616 0x2c43cc857315f2)) (q (w 0x12dc3ec865700b6 0xd441c185530c86 0x262403f84870e7e 0x12e025896f0096) (w 0xd462e7860708a5 0x15a2243c975077d 0x15b454487110c62 0x12dc27d853b0736)))) (q (q (q (w 0xb8439f8163019e 0x58e03f804b05b2 0x283425686150719 0x1c742b4c16909ff) (w 0xb840b18aa10c86 0x1c720b1c07f0096 0xe0c32187d9026e 0x1fc02582e102c6)) (q (w 0x1fc02582e112de 0xb042e188088097 0x2a45134137928e 0x58e58888d100a6) (w 0xd66078835911b5 0x4de16285c7026d 0x190c162c2dd0755 0xeaa025c04b00fe))) (q (q (w 0x17544d3407f8c86 0x23343ab8667143a 0xde43a543838e9e 0x18b42ea857508ae) (w 0xe0c32bc3010c52 0x12c302874f119a 0x203c4518b330bce 0xe0e02588291156)) (q (w 0x5f42b983491315 0x1f3417280b10f26 0x171452686248e3b 0x233450e8ae10baa) (w 0x195e4668657033e 0x250a391c3271285 0xac25d836502fa 0x18b431485870c2e)))))))) (q (q (q (q (q (q (q (w 0x199c32b87ed0e46 0x152c30287570e9e 0x5f459c472390ce 0x185c01584bb06ca) (w 0x2cec31686290b0e 0x1c7417287230ff6 0x109c55b471d8706 0xd8c27b818b0d16)) (q (w 0x1fbc52a472391c2 0x158441688230fbe 0x20cc59b882b1002 0x1ed43a087768f2f) (w 0x11dc078815502be 0x1e543cb859b03ca 0xc9c1b183610d22 0x200402d87d105ca))) (q (q (w 0x3c405f8ae888ef 0xd943cb815303ca 0x185c015821f0976 0x11dc31686290b0e) (w 0x20043e882e500b6 0x1d5433e89111296 0x219c30287570e9a 0xe0c38e8833166e)) (q (w 0xe0e05887a285cb 0x11de414857f15b2 0x1e422b8c5710c09 0x1674348871d8162) (w 0x12ea3a0c4210b66 0x1d0618a87410e3a 0xc5434884bb1519 0x1e443a087d08f23)))) (q (q (q (w 0x185422b838d0842 0x11dc31686250baa 0x12c172857f15b2 0x242c32b42e585d2) (w 0x166c2b042e98be2 0x7f413485b30b6e 0x285a23bc81900b6 0x72c4f7465780b6)) (q (w 0x24042ea899e8e83 0x22ac320885708b6 0x1d823cbc2e50096 0x1c123f3c4c50686) (w 0x14dc3f387b302ee 0x178c210859d0b6a 0x200c26e84bb019e 0x24943e688110dea))) (q (q (w 0x1f3648086150c2e 0x115a06bc0d70fcd 0x24042ea8a4b0a1a 0xc8443b836e8a1b) (w 0x1d3c46689010baa 0x1f342f185470c0a 0xb3c190862d0b0a 0x167428685b486df)) (q (w 0x143626e84bb0842 0x24941b787ed123a 0x161448086150c2e 0x1e5c17283210c5a) (w 0x1fec28684b886df 0x2494480861706de 0x5421b7c2e50f2e 0x11ca0a8c08b099e))))) (q (q (q (q (w 0x17f429a85d309f2 0xe5c42d81e50b36 0x115c1bc89570736 0x104c04587b888e7) (w 0x118c25884c5072e 0xd3c0a844b988c2 0x12e405f80c90f72 0x161450c84210b3a)) (q (w 0x10bc21e8a950c4a 0x11cc10c87d90baa 0x2334384894b05ce 0x18143a7874d0eaa) (w 0x21642a384dd0bc6 0x143c32088050fb2 0xdbc1728797124a 0x9bc07b86a888e7))) (q (q (w 0x1c2434f81331076 0x195c33986790d02 0x21f4262833d0192 0x16c2a48161117e) (w 0x18cc19a8a008973 0x9bc3c4827306b6 0x1c2434f86d702ea 0x19cc33c867b09e6)) (q (w 0x21f453b80f1082a 0xcd602d8549117e 0x23240f785b91399 0x1f7c19d862f06b6) (w 0x1c24488826f13de 0x1b8c36c86a3119a 0xe6c4ab86ed0dca 0x33447b865b1176)))) (q (q (q (w 0x298419a80bf0186 0x28c418084b90f8e 0x21f41c98019004e 0x21840b08245117e) (w 0x22d42a483790542 0x11da061c81900b6 0x12e433c81a10d3e 0x20642a482450cae)) (q (w 0x15843b340cd916a 0x3343e3837b11ee 0x109c1c486250b96 0x1eac22b80c30b0a) (w 0x1fec26e82190a1e 0xb9c1508861124a 0xb943cb836f08e6 0x1f1c05784b8819b))) (q (q (w 0xa20f7c7ab10c2 0xdec505805f056a 0x1c140a881750186 0x22d440c81ef069e) (w 0xdbc17382450f56 0x18a410c850f152a 0x175431285850eb6 0x1fec26e80cd087a)) (q (w 0xb943cb892508e6 0x6841c0850680bf 0x1b9c37640c38a92 0xe6c17383bd15d2) (w 0x1dec42d815f019b 0x95c13f82590a9a 0x10842ce85b30b5a 0x16c22b8379071a)))))) (q (q (q (q (q (w 0x152c26e85d5100a 0x190440287d90f32 0x18542bf89250a1e 0x17c50686c50642) (w 0x22ea0f7c79705ca 0x96429b854d019a 0x16742d985ad04ae 0x115c1bc838d0842)) (q (w 0x5842ea881900b6 0x1fec43087ab09ba 0x1b1430a832103de 0x249402f857f141a) (w 0x17e172850f0f2e 0xe0a066c6910d4d 0x116c4cf85d515ba 0x2a8a0f7c2db1052))) (q (q (w 0x7bc02f42598c62 0x12c45589150096 0x28d412d821e83df 0x15fc2e9861712fe) (w 0x774030425b8ab6 0x26842ef86010aaa 0x1c00284f90556 0x115c1bc83930a06)) (q (w 0x185421e86250aea 0x16ca155c219079e 0xaac55b8585084e 0x112c2ef42ab8516) (w 0xb9630a843d0c4a 0x2c419f81d10059 0xde45318aa30152 0xac40d381a308ae)))) (q (q (q (w 0x18b431283010baa 0x18041728ab70b0a 0x2334155859b0832 0x1d5c3a786cf0cce) (w 0x86422d829510e2 0x443380cd048a 0x57c490402d8572 0x8243238204834f)) (q (w 0x1ddc2168ac70102 0xd344c58795034e 0x1d5c3da867d02ee 0xa2c067860501ae) (w 0x262c4a14205819a 0xb43e18177069a 0x219c066820501ae 0x2c42268ac0805b))) (q (q (w 0xb54016881d06ae 0x185456e8942805b 0x14dc3238545123a 0x7bc016886b0516) (w 0xb602f82db00be 0x22c2e1851f0f89 0x18c40e1826708c2 0x2a8c16083330c66)) (q (w 0x33c36787091222 0x21c414a87570e9a 0x155429b820501ae 0x167414584210b6a) (w 0x291c3824205819a 0x1d3438489af0f6e 0x81440e884510e2 0x14dc025886705aa))))) (q (q (q (q (w 0x167421085b50aaa 0xb416d828b019a 0x1c72016c1ef00be 0xccc0bb8365064e) (w 0x1b3c06b8aa30f62 0x1f542a288710eae 0x178c14587d105aa 0x17c01682db0fda)) (q (w 0x1314473402d83de 0x1f1c4748b38840b 0xd5c1cd820511e6 0x1446242098ff6) (w 0x77403089a11562 0x116c10488bb0aaa 0x1fec06682150516 0x23cc27942ab9066))) (q (q (w 0x1d6c10284b1084e 0xb9427d839b1512 0x166c20c88bb0c02 0x22d41ab82ab0b22) (w 0xb5442580cf0432 0x20cc22d87fb019a 0x185456e8b388557 0x14dc323875b05cb)) (q (w 0xaae419828b0556 0x16d42aa82091175 0x212c15584210b3a 0x33414582d51066) (w 0x12c01682db0ff6 0x2ada016c1ef00be 0x82634588e30b0a 0x26a2155c42709d9)))) (q (q (q (w 0xb0219ac111000e 0x140c2e284fb0f36 0x29c45c845706f2 0x1b3c06780f1015e) (w 0x1d3c46687570cfa 0x178c302874d0e12 0x132459387988677 0xdbe06b87b90162)) (q (w 0x15cc136c5fd04d9 0x11943cc885b072e 0x32405889af06f7 0x1f6425884c90f72) (w 0x1ee44d7885a8713 0x76408181210382 0x125c179821f0662 0x161c1b788370712))) (q (q (w 0x185421e86250c52 0x1c242f187d908b6 0x151440f88710e9a 0x1f7c42d41c190b2) (w 0x191c2d985550b22 0x109c3128617146a 0x24440e08a190b0a 0x1f642a288710e9a)) (q (w 0x2a420e0c81f10b2 0x21642a285e301ae 0x57c563877a86df 0xcec548438982a6) (w 0xdbc3dc84c90712 0x185421e86250aea 0x143c3cc884f03da 0x24943ec84dd048a))))))) (q (q (q (q (q (q (w 0x1f7a19dc8590a8a 0x15542c8885b0ea6 0x161421386470b66 0x178c2a2833b1432) (w 0x1f6426e827910b2 0x70632081c1124a 0xf6209803d0765 0x216a19dc3b30825)) (q (w 0x35c4d7883703be 0x133c20684070f72 0x77e438874d0e12 0x2c4064837b106d) (w 0x1f6426280d7135e 0xdbe438874d0e12 0x14741b780b11489 0x15142f1881f03be))) (q (q (w 0x3d452141df90b2 0xe041be803101f2 0x18c428181350266 0x244c5448685119a) (w 0x3240aa87110e16 0xe6c27d84c5135e 0x20dc56a860481eb 0x76c1338333069e)) (q (w 0x133c04584130766 0x216c1cd80f50f72 0x16cc2da85750aaa 0x13743cc82790b3a) (w 0x15140ef850f124a 0x1f6421083f308b6 0x21642f1884f10ba 0x49a07cc1c10c82)))) (q (q (q (w 0x1eac27484571452 0xf3c21e868b0922 0x4ce22d84d70162 0x2fc0678ae91095) (w 0xe6c13182611512 0x155445d85a109f6 0x16cc2db85910a6e 0x109c3128617146a)) (q (w 0x12c40998a610b0a 0x212a099c8b50ff6 0xe6c43c88bb04da 0x285c4688673072e) (w 0x15cc524878900ae 0xcf406480b10f56 0x7063fd815b098a 0x18a417985870661))) (q (q (w 0x185421e84970c4a 0x8cc2aa85a083b7 0x2a6c30b821f122e 0x1614213862d0c4a) (w 0x76e3fd81db0eb6 0x2c9c0b889c30eb5 0x4cc0e087c703b6 0x1a5a099c8611066)) (q (w 0xc439281d30fae 0x1a1407a81350b76 0x2a2438885930d9e 0x13ec1cd89af1226) (w 0x7b429b85551176 0x1eac0b088bf10fa 0x2a22018c0c9067a 0x13ec29d80f58736))))) (q (q (q (q (w 0x16d42c8859b1176 0x189427385750062 0x135c06486150d16 0x116c43088b50f8e) (w 0x137413c82450a1e 0x3e409989250ff6 0x12c402f81ef005a 0x2a240678afc826b)) (q (w 0x164445d84fb0736 0x191c2d985370aaa 0x4d45308585084e 0x137413c88b50962) (w 0x3e409989250ff6 0x4d602f81ef005a 0x185421e8335092d 0x13ec07a41d38eb6))) (q (q (w 0x14dc2aa85911176 0x161421386470b66 0x1f1c26280c903a6 0x9e410c850f116a) (w 0x3d649287fb09ba 0x15c42580cf090d 0x1054216878905a2 0x33c19c88da83a7)) (q (w 0x15c0e181d91096 0x4ec09e878904ce 0x21ec45d41d982ea 0x8320edc3970736) (w 0x14ec0e188bb056a 0x33c19c81d311b6 0xb4402b884b03b6 0x13cc56385a70f12)))) (q (q (q (w 0x9e410c845b03b2 0x74e49287fb09ba 0x1e2406786630e61 0x212c27d853b0a3e) (w 0x13cc16888bb02ea 0x74c2c885a30b36 0x10f424b86250c52 0x24943fd84dd0c2a)) (q (w 0x74e28787ab02c2 0x1cbc4a588770779 0x13ec1cd851f00ae 0x16440ba88bb0f12) (w 0x13cc29b85550baa 0x109c32386250b66 0x3d40e9875b0b0a 0x249426e8279026a))) (q (q (w 0x218445a87fb0266 0xb402f81ef01f2 0x244c272816281eb 0x16d42aa88bb0736) (w 0x1eac2b9824504f2 0x1f1c064815b0162 0x7b425884cf081a 0x108443088b510fa)) (q (w 0x23c2099c7fb1066 0x14ec1cd88c90c5e 0x1f1c0b88b38826b 0x20cc099851d0382) (w 0xb407c80f510c2 0x1f1a099c05f03de 0x218425884cf0062 0xf2c042803c8063)))))) (q (q (q (q (q (w 0x18bc4d8403d87a6 0x33c07888d10ce6 0x1140a8834f1096 0x22c0ec84130766) (w 0xf43c4818100ae 0x22ec1cd80310a3a 0x16cc29b85550aea 0x9e42ce81610b6a)) (q (w 0x249426e87ab048a 0x1fec22d81330a1e 0x17c07c8861116a 0x7bc07a8421005a) (w 0x283412d84fe805b 0x17c01680319542 0xe6c0678136805b 0x2c4197403d8396))) (q (q (w 0x2104027805f914a 0x203c16e882905ae 0xb841ab88a3114e 0x4b2027c04b005a) (w 0x19cc50b408594be 0x171c57140f590f2 0x154c2cd82bf00c2 0x19cc45286650e12)) (q (w 0xd6407881c30396 0x249426e87a302c2 0x33c02d83b90a1e 0x1fa4016880f0672) (w 0x119207cc04b10ae 0x1cb41cd87df0c5e 0x4ce36689330d96 0xb44148aa300be)))) (q (q (q (w 0xce402580cf0572 0x215c45182df00bf 0x12c016804f01f2 0x2b842e38134809f) (w 0x1c7c33387091222 0x18a455f83010e4e 0x13ec2f8804b0c4a 0x1f7c1348a8081f3)) (q (w 0x1b9439581fd14aa 0xc043118a1d0d36 0x17541cd819f00b6 0x15d443b89bc826b) (w 0x3e42ea81350c5a 0x17c402d84fb0736 0x28741bc884681f3 0x1842ec8a05072e))) (q (q (w 0x15cc57c859b14da 0x2cac05883010f46 0x20a407c88a50aa6 0x203c02d85f90fd2) (w 0x228c027884105b2 0x2104169804b005a 0x13e025802d009e 0x1b143d785d30be5)) (q (w 0x3e62ac857f141a 0x20a209ac02d009e 0x4de3d180b105be 0xb409a84ff02d2) (w 0x13e027804b0fd2 0xb7c420805f10ad 0x152440782d905c2 0x13e027802d0096))))) (q (q (q (q (w 0x4dc07c87e90ad1 0x12c02788a301f2 0x21d44ab404f805a 0x1db41cd85d1039a) (w 0x216c34d86e50e16 0x187456982e90c9a 0x13c24086030096 0x207c0cf884f005a)) (q (w 0x13c2408723100a 0x12e01682c5005a 0x103c02b80950ee9 0x13b44de8021004a) (w 0x15d42d483791406 0x82447184590842 0x71a02fc4fb0736 0xa64139877d0f0e))) (q (q (w 0x9bc0fe81f9052e 0x254333805b0562 0x94180840f0e4e 0x13b44df80190042) (w 0x15d42d48a030c52 0x238c22c85d50842 0xd443058ab30412 0x1a6c0cf85f10902)) (q (w 0xd44305805f05d2 0x1e1200cc5f10902 0x1f1413981711532 0x1a6c3d38a1703fa) (w 0x67c17480b10cea 0x2b4c00c881300b6 0x2a9c27640198902 0x1164217842106f2)))) (q (q (q (w 0x16c2408ab30412 0x64400882d00bf 0x13c025848115a6 0x10844874019805a) (w 0x842078094826b 0x280c39084ed0302 0x10840c581350b52 0x249410488e308b2)) (q (w 0x12c1ab80190a1e 0x13c24083510c16 0x17c58e4019805a 0x204424083510c16) (w 0x157c016804f0032 0x13c24083510c16 0x172c3dd4019805a 0x1112025c559141a))) (q (q (w 0xdd202fc38d0cd6 0x12c00c413787ae 0x1dca00cc02d009e 0xb402780190a6e) (w 0x103c04a81808033 0x1cc43338050805b 0x20f444588250e82 0x172c2fc85f505ba)) (q (w 0x3fc40588911112 0xf4445404b8032 0x3fc444880b0a92 0x120c569404f8032) (w 0x144027890880a3 0x221c31f889108b6 0x221c4d180ff0032 0x224417080ff0032))))))))) (q (q (q (q (q (q (q (q (w 0x6407f88870c7e 0x3fc00c88871346 0x5461678824809f 0xa5415889fb0159) (w 0x3fc432819f0682 0x10841e140ad82ee 0x2094190894882c7 0x35c3de8177015a)) (q (w 0x199c367880b0fc2 0x1fdc02786050eae 0x3fc44488910a8a 0x2c458a40ad8032) (w 0x5a607f801908b6 0x5420e0c32714d5 0x13c056883d02d2 0x214a056c01901fe))) (q (q (w 0x224405681698c82 0x16ca056c01901fe 0x18c44d841cd8b0e 0x1d34067839b15aa) (w 0x18cc05a830c83a7 0x1d340e986cf1546 0xb6c41288710eae 0x3fc00c864110a6)) (q (w 0x214a0e9c1ed0a8a 0x74c41e864105aa 0x224405680ff0032 0x2b607f80191112) (w 0x20940e9c0b10775 0x222c067855305ba 0x6407f8549007a 0x180c26c88890096)))) (q (q (q (w 0x12e00c80ff1016 0xae40ecc2ad05c5 0x202c2a4803c83b7 0x77e07f80191112) (w 0x7be19c84c501e9 0x19943848397140d 0x3c40e1867300c2 0x27ca104c0cf11b6)) (q (w 0x1372106c79f065a 0x9b62cd8261924a 0x8343de42978fc2 0xa5c10481ef02c2) (w 0x77c445855300b6 0x214c19c81db104a 0x3fc40580ad0096 0x2424025c04f0032))) (q (q (w 0x76e07f8019015a 0x121a0efc4c50459 0x502106c8d1078e 0x5943bf8a4900ce) (w 0x36c07086f9041a 0xd3c0b88713017e 0x11ac0e181df0f7a 0x17e42a4839b09f6)) (q (w 0x1e7c2b98215033e 0x214c405805b0162 0x13c025883d03b6 0x3fc00c87e11112) (w 0x154c12840db815a 0x180c26c80db1116 0x76c429880b0162 0x2b4027804b107a))))) (q (q (q (q (w 0x209206dc0ff0032 0x12c41e80db05a6 0x12e05680ff0032 0xb8442981330de5) (w 0x3fc16c883d1112 0x17d40e940db8032 0x20f406780db1116 0xab426c855f05b2)) (q (w 0x209206dc0ff0032 0x3fc00c80db05be 0x12e02780ad0096 0x222c027c5430079) (w 0x20f407f845b00a2 0x12c22d85591322 0x221c405863f1122 0x2242028c0ff0032))) (q (q (w 0x64443863f05c2 0x221c4d1805101fe 0xf2028c01901fe 0x6407f880b0a96) (w 0x2b63f587da807b 0xf441e80b102a1 0x2b643cf80ad1116 0x14402587e10afe)) (q (w 0x5a407f80191122 0x3e407f80191122 0x22cc347403d8096 0xa2c32385b70842) (w 0x12c07f857f0ab6 0x5a400c803d00a2 0x2c1a028c01901fe 0x2b62dc82b1032a)))) (q (q (q (w 0x18d406dc1ff1369 0x2564231888b072e 0x242c4998301015a 0x23ac36386cd07c6) (w 0x33c17088530de6 0xb64412883d052a 0xf4028889105be 0x3fc30e804b0a02)) (q (w 0xcfc35540198032 0x12e193849a807b 0x7e04b823d003d 0x283436285d31659) (w 0x9fc10f40518afe 0xdac1b6845e815b 0x4ce4038aea81c3 0x34641d80d101a9))) (q (q (w 0x35605a80a90cb9 0x5461f483e70a21 0x25920e9c53f1059 0x2cd440241db8736) (w 0x7fe3eb830283bf 0x1d42106c4391251 0x27c426e422d868a 0x864130423d8632)) (q (w 0x11ec2374219843a 0xd8c31642518876 0xa5e2cc89f484ff 0x217a14cc17d09e1) (w 0xf842bd42c5838a 0xfdc2e1845e85d3 0x220c160430387f2 0xa5405480b5058a)))))) (q (q (q (q (q (w 0x14ac02381ea865f 0x131453d43358a5a 0x254c2a4861e868b 0x4421a7c5eb06fe) (w 0x4e404f82f30242 0x22421acc62906a3 0x15d42b7436d8d16 0x17bc1bf853b09f6)) (q (w 0xe5c45a86251176 0xc242388a0d0bf6 0x3fc44f83c50272 0x13b420a861506da) (w 0x2cc3d0436d89e2 0x18942d38aef06df 0x1a2c442437b8c2a 0x18941bd85a715de))) (q (q (w 0x13b41b680190c2a 0x15c21b6c4f102e2 0xf1409c8471072e 0x221402b87f707ca) (w 0x18543458a0d0efe 0x5d41b68019082a 0x87a1b6c4ed09e2 0x2b6c1d88267001e)) (q (w 0xf4c18484710bf6 0x4ec2d585a306de 0x640868139027a 0x13b4278836d02e2) (w 0x18543128629047e 0x4e41e2836e8273 0x13c41b681710032 0x4ee10e81108273)))) (q (q (q (w 0xec2090c1210c51 0xd440888471001a 0x2152088c62905e6 0x2e441342f38c82) (w 0x13c409083c486a3 0x3fc1a841218c2a 0x13c40c089070242 0x13b421686150272)) (q (w 0x24040be897686a3 0xd46278861506a2 0x4442fd83590611 0x4e4278861507a6) (w 0x18a2088c121078a 0x64442412186c6 0x190400c88548273 0x444345813886b3))) (q (q (w 0xc9c0b4411186a2 0xd620b4c6150c52 0x18540b4847b15ba 0x2c441341698222) (w 0x5a41b1c7a106a3 0x24041ac436d8032 0x20921acc61506da 0x190442989010162)) (q (w 0x5a41ac847b0f3e 0x177a0b4c1110c2a 0x1dc21acc1910326 0x1dea1b6c16502b6) (w 0xdbe1b687b902b2 0x24c209dc0130275 0x296410f437b8c2a 0xec44c9837d8056))))) (q (q (q (q (w 0x27c08780a108f2 0x5f409d837b001a 0x17fc1e283d302ee 0x4ee26384410c2a) (w 0xc962c383250c59 0x28423c83b106fa 0xdec006809f021e 0xf1422085ff07a6)) (q (w 0xa14597409f898e 0x194423340a18102 0xec4050808d0c9e 0x3940a784790082) (w 0x17fc1e9810d0696 0x2b7404f408d8882 0x13cc1e28615011a 0x17fc30a8359098e))) (q (q (w 0x209a046c13b0882 0x1dfa04fc82501fe 0x643f240a180ae 0x1854480835081cb) (w 0x6404687a1011a 0x2a3c3f0408d961a 0x1c8a09dc7e5021f 0x23543d0428588f6)) (q (w 0xa141a8c8270162 0xd66265851c850b 0x5f409783ef0d1e 0x2c43cf832715b2) (w 0x149c12381fc86f7 0x2092123c19f00b6 0x4ec142888506f6 0xa160468019059e)))) (q (q (q (w 0x18b21bdc17d14d5 0xd64347858b0382 0x2214412808d06f6 0x7061428019059e) (w 0xd42142c53700a1 0xb3c09d81c1151e 0xdfc520413b8032 0xd4620485b28383)) (q (w 0x3fc05c82cf104d 0x144c11c8aaa86f7 0xdee1bd813a86fb 0x4ea1c0c4cd09e5) (w 0x1d1a1c4c2cf12ee 0x4bc1f783590172 0xe241938ad902fa 0xdec09d808d059e))) (q (q (w 0x4ee02a8ac4811b 0x203444f8547112d 0x227407f868e86b3 0xffc00883b086f7) (w 0xece21387468713 0x541eb83711395 0x10a438c868f0022 0x44626381108773)) (q (w 0xeee23a84cd01cd 0x18941e1c5cb1209 0x23fa1e3c585078b 0x6c07843e18032) (w 0x6960d285048037 0x17d427e854f0a55 0xfce1c6845087d3 0x1bf21fbc30f15c9))))))) (q (q (q (q (q (q (w 0x190437e43f98c7a 0x20fc07f883c8873 0x112e2648168888b 0x221a226c54f0a29) (w 0x18f4449445f9346 0x16434e81fc88c7 0x1644544405984e6 0x214c00c846283fb)) (q (w 0x12fc464446385ae 0x15743524467886e 0x11ae41289611002 0x11ce0c781930a61) (w 0xd7223ac019104d 0x4c1fc435d8ab2 0x1ffa1fcc00f0012 0x15fc31a44778032))) (q (q (w 0x63c00788148907 0x2421c449b8326 0x145a25cc013001e 0x135e0c9818d0afe) (w 0x21fa26ec3ff0761 0x63449f44e58c7e 0xe6423241938326 0x100427787d089cf)) (q (w 0x6460c681910172 0x100635e8acd0d81 0x742274c17711e9 0x133426d41cf839e) (w 0x268226dc0bf0b8a 0x11fc23744ef9632 0x2dc32d45078bee 0x11f422a450d8156)))) (q (q (q (w 0x145c11b89c088ab 0x131c08a423794fa 0x147e00c897c822b 0x64463454790c2) (w 0x15a605486528abb 0x40698aa30179 0x154c2da40bd8572 0x15c61d382968adf)) (q (w 0x11522bdc5810a21 0x1034237458b8876 0x128e02d84a28b57 0x149a021c0430575) (w 0x1d9225ac05b096a 0x1b442da45bb89fa 0xc1e18382c48ba3 0xe122f5c54b15ad))) (q (q (w 0x2bec257438587b6 0x131c18445f38906 0x113627e844c8613 0x18062c0855b0b6d) (w 0x1c242b189c908c9 0xe1c22c461f819e 0x18be31e881e8c47 0x23a318c0191069)) (q (w 0x1994270408f84ca 0x9961cb869908e2 0x1f72270c631104d 0x190c580464d8856) (w 0x25dc25288248c9f 0x15ca328c631104e 0x1aea32bc7d10b36 0x4cc2a986570aae))))) (q (q (q (q (w 0x20d432186510236 0x198e19383e28caf 0x2b62335c8350ca2 0x10ec22889410a16) (w 0x209c41a866b08fa 0x11464b786510c62 0x1a8c330894f03f5 0x1dda285c6ed0dca)) (q (w 0x11ac4ef84151412 0x198641289611002 0x126424f87330381 0x1984372850b119a) (w 0x208429783fd0b22 0x1f2c0cd81cb0a86 0x20942f7896100b6 0x28ca1fec82b1002))) (q (q (w 0x10cc0e0846b082e 0x23e4466894b03f6 0x1cc4395872f0d46 0x2c5c30481cb07fa) (w 0x195c41685431042 0x11f441285ef12c2 0x209c02d84511056 0x207c32788010c62)) (q (w 0xf1c3a343fd8c86 0xf1e4bc847109a6 0x150c29186eb12ad 0x257413a441789f6) (w 0x14341e386b7017e 0x261c0fd87b513d2 0x1b3c33e86a31222 0x150c41086ed0dc6)))) (q (q (q (w 0x17bc02d87cb0336 0x72c20b839f072e 0x1c9c4ec87b4878f 0x15d42c38503068e) (w 0x16ac3a344338fa2 0x189c31585b30baa 0x5e414783650866 0x11ac4ef84150eee)) (q (w 0x17bc20b8397078e 0x2c5c41281cb12c2 0x207c09984a5030a 0x20ac27d83fd0c86) (w 0x195c416854308a2 0x193c40086510236 0x20d431888270bee 0x27145658746878f))) (q (q (w 0x19b43da43fd8222 0x54c15c82e302ee 0xece21083b285c7 0x1a7c3bb827303f5) (w 0x3c43ca867902f6 0x16141e280bf0166 0x54c088805b0e8e 0x20d4224809f07fa)) (q (w 0xf1426584ec878b 0x2c5c40f81110766 0x16c23f83fd05c6 0x20d4224809f03da) (w 0x105c1cb83c71052 0xb8e28089610a76 0x8ca1e2c4cd09d9 0xcc654d83310b42)))))) (q (q (q (q (q (w 0xec433b89510785 0xe541ad80050daa 0x48c3bb83f104e6 0x185c180833102f6) (w 0x1d1c2c286250c5a 0x1ed419e84ed0996 0x72c58b881f078a 0xff40a983b305c6)) (q (w 0x112404f847f0222 0x16c280851b106a 0x209a04fc3c71052 0x209400c84811206) (w 0x20d41e38829013e 0x48e23f86ee813f 0x27c40083c71052 0x182a04fc83508ea))) (q (q (w 0x17dc23f82e38ab2 0x27c41584e10663 0x13da04fc3c71052 0x11fc569435b82f6) (w 0x20b400c88270787 0x20d41e38829013e 0x13dc26383b2813f 0x18bc04f43c589e2)) (q (w 0x55406380f0878f 0xecc27487b507fb 0x1dda184c5f70612 0x5540af87b50806) (w 0xc2405f80f102a6 0x100e0be83c48613 0x2b4c41683431301 0x19941e281770f6a)))) (q (q (q (w 0x100c3ca83090ce6 0x2c5c170880100b6 0x2c5a184c47f078e 0x209c1708801009e) (w 0x1ca2184c82d0612 0x9f42d043c588ea 0x18ec04f43c78b5a 0x10ce33483648807)) (q (w 0xb12228c0a311a5 0xf1c2db44758536 0xc8c2cd856a878f 0x100c41944998cd2) (w 0x14b402384ee8807 0x17d42a784fd07d2 0x14b40238944893f 0x2b7c1b240478a56))) (q (q (w 0x14041a784990b8a 0x88423a44e18c3a 0xccc1a382bf0586 0x19a42cd849e8443) (w 0x1384415822106ca 0x2c5c40080ab016e 0x2334059879505c2 0x1c4438586cf11f2)) (q (w 0x1f4441788211196 0x1eec412843108b6 0xc242fa809f0aa6 0x138620188291066) (w 0x20cc27080cf162d 0x13a658b883289c3 0x105427e82e108d5 0x70c2c8856f0a5a))))) (q (q (q (q (w 0x13a41a189870c6e 0x24cc36789730ed2 0x32446587110e1a 0x209430784e10f6a) (w 0x17d404f85530f76 0x100c41488330612 0x404334812888d7 0x4ec3da897709c3)) (q (w 0x33c46587110cfa 0x17d42a987bb104a 0x1f4425d827d0612 0x100c414828f0eee) (w 0x20cc235828b1002 0x2552235c833162e 0x1eec412846b02fa 0x20a418485f50aa6))) (q (q (w 0xc22235c8330806 0x20cc20188290786 0x28e051861a89df 0x15242588abb0769) (w 0x6ba281c05b1056 0xf2427488d7073a 0x152402d8503094e 0x12fc04f882f1042)) (q (w 0x258441584310986 0x11ac26287b502ee 0x1eec41284ef104e 0x20cc18485f50aa6) (w 0x2002253c4031052 0x129e41984a705c2 0x168c334837d0255 0x28c24f84f30b36)))) (q (q (q (w 0x13f417082d712ee 0x154c3dd8825094e 0x12c426287b502ee 0x17d4277882708d6) (w 0x187420188290612 0x28e3e88833013e 0x49613e86910249 0x12ba095c5fb0ae1)) (q (w 0xdf61c683098b02 0x1952047c411011d 0x18ba029c053009a 0x190441940a38146) (w 0x5cc040801e8807 0xa3c52d401f84f6 0x4ae2a6812a82e7 0x28a13dc28f1181))) (q (q (w 0x20ca051c09f0c06 0x11ae051841181d2 0x129e26384cb0e8d 0x10420b3c1671241) (w 0x1046481847d08f6 0xfb601283ed0721 0xc0a274c0b50ad1 0x69c3bb430387ea)) (q (w 0x140e26488fc89df 0xb32165c2cb0cbd 0x17f40f2818304c6 0x13f451b87648a17) (w 0x1452291c443001a 0x13f415382b5153a 0x110c21f85d5000e 0xb24291852c854f)))))))) (q (q (q (q (q (q (w 0xa9e27e85fd054e 0xb3420480df1341 0xbe400687650a5a 0x13f415082a70bbe) (w 0xa9c46982cb0bfa 0x87a006c4fd0bfa 0x4c27e81e514f2 0x8fc15b40df801a)) (q (w 0x218211fc1b90a26 0x8fc58442a795e6 0x17f4009800d01be 0x231a006c2a109fa) (w 0x111c4f540df87f6 0x160c1e982b7043e 0x140dd85131342 0xa9e31c82a68597))) (q (q (w 0x142c18c8b4b0c51 0x17f40f48765008a 0x110e27e8a930542 0x110c37c80ff0e2d) (w 0x6342414443801a 0x148e31c887e8907 0xb3c153452f8dfe 0x15a624187fe854f)) (q (w 0x60c2cf89a10ec9 0x6ec15b831903ca 0xa8427e8443000a 0xa9c2b480df0633) (w 0xb2c1b940df859e 0x14ac0c1818f03d2 0xa8427e85fd0a5a 0x13f411f4183801a)))) (q (q (q (w 0x168c276418f8542 0x123c1e783910a22 0x37c17c85df088e 0x11416982cd090a) (w 0x13f42fe81e90eca 0x8fe0c1800d0542 0xa9e37f82d30a45 0x87c18c800d047e)) (q (w 0x123c276423f831e 0x16642d185df0016 0xadc06f848505ea 0x145428982d30716) (w 0x17f410f823f0376 0x63c0c182a109fa 0x1d9402289a081bf 0x37c0f2859f0a16))) (q (q (w 0x37e0c182a109fa 0x15a416986390ff5 0x4206fc0df0307 0x177c21e838d0af6) (w 0x268402282cd05f2 0x29e410f82a10a52 0x37c24d84fd14da 0x14ba022c5990bfa)) (q (w 0xdc211fc1e90376 0x8fa165c5150436 0x7a4165857f05a6 0x13f400680450a62) (w 0x14442fe80df0936 0x14c40f482cb14ae 0x126c00684fd008a 0xb2a022c5fd01be))))) (q (q (q (q (w 0x14ac0f483730376 0x126c00684fd0a5a 0x1d1206fc5fd01be 0x11406f41e98c76) (w 0x6e45a582a6808b 0x177c00682cb0376 0x13f415080450876 0xda206fc1830bfa)) (q (w 0x2a0c1c5fd075a 0x6e61b8838b0b32 0x14440dd857f054d 0x87c48f81b90a2a) (w 0x14ac23981e5031e 0x3415085fd0a62 0x6e627e80450306 0xe2c005891f1691))) (q (q (w 0x63c1b981bb0a2a 0x60c00682a10bfa 0x1140dc83a709fa 0x6340c984a0801b) (w 0x60c06f800d0012 0x362a684fd008a 0x1e32022c441126d 0x3fc44f40df82b6)) (q (w 0xe405e41839122 0x33c56a82c30036 0x6e3ab867d0d9e 0x195205ec1af0dc1) (w 0x63e22e80ab016e 0x8f20c9c17513b5 0x153414b41b9831a 0x4562208114847b)))) (q (q (q (w 0x289211fcaa104b5 0x17bc0e0425b8a8a 0xa5e21183b88383 0xfda153c5ef1425) (w 0x150c0ed42cb8bda 0xbd62bf85f283b7 0x20ea17cc5430945 0x384068431981c2)) (q (w 0x38623986ac81a3 0x8b21b4c53f1179 0x41e30c8669020e 0x8b626c821109e5) (w 0x16c429682570669 0xeb62a5881a84af 0xeb41fd82db12e1 0xe00180ff0c72))) (q (q (w 0x6ca1b4c63906d1 0x32c0d743ad8516 0x1340d743b981e2 0xc42a404d8772) (w 0xafa1dcc86110a6 0x249a176c2ef05da 0x95a177c19f0802 0x17ec0dd81b503e2)) (q (w 0x1534257863509fa 0x13dc4e3829683e3 0x190445d425782f6 0xfde0c2885a852f) (w 0x1294200c0191131 0x13b41c485068847 0x2cc2221c92f0996 0x108e211888b065a)))))) (q (q (q (q (w 0x24bc223c4cb10a1 0x161423f844288e7 0x108c314862d0baa 0x108e200847f0222) (w 0x5f4221c64110b5 0x44e21188bb0226 0x172c1e5810505f5 0xc9c22141058baa)) (q (w 0x11cc21188bb0226 0x24ba089c4010222 0x2cc217dc4270a3a 0x222c27982fb0d86) (w 0x44e089840108f6 0x5f442d8423052d 0x24bc32083f6852f 0xa5c08984cb098e))) (q (q (w 0x44e20084231176 0x2b9c45084cd0f91 0x2a0c45e429791f6 0x232c449848115a6) (w 0x1b3449984b1019e 0xa5c1ab83fb118e 0xcc445b4297906a 0x48c40d42fb833e)) (q (w 0x100602b878a87ef 0x26bc3d682a50f91 0x23ec36689330162 0x120448c88bd052e) (w 0x20d417088631126 0x21341fb88a105be 0x25c440d855f05b2 0x3d21fbc81b05be)))) (q (q (w 0x2ad207ac33700b6 0x2b4c45e43378a92 0x4fc36f83288847 0x1e2c3d6842900d6) (w 0x54c0b2816111fa 0x1f2407884c9099e 0x16c43c80f50ce6 0x12c419c8297019e)) (w 0x7ac3f70ffe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,8120885333),(5,119860593524869),(6,127008962437301),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,2072663),(13,113944468610484082428870684),(15,515044718680813029445344657553),(21,869299743725289634),(22,37056449636267300702109819199862964360),(23,105565196853300),(24,139103590588585),(25,1026920227353051177),(26,609136625549358421578226147490),(30,14905446627756126617644),(33,609136625549358428175966994583),(34,9335160511064878801074),(35,74357719601440902302056625),(37,1139516819469754525),(38,15090697706923750776864),(39,56630687752233),(40,1139538264443068584),(41,218257487446025),(44,257511175503594338563137994769),(47,9335083945472965648590),(48,1071984270166769830),(50,15385147562957692182545),(59,136350716665896),(60,262470492037476332793527459884),(63,1139547607808778337),(66,539800194736035735480403378316),(70,139103321989303),(71,131402243891334),(78,128459289270472276514873385),(79,136901278269492),(80,116557896908809),(81,16711581748),(82,968373436358566035),(86,837766849014022289),(93,11363649245956488470569),(94,179775855935494),(97,13134604253569889935365),(102,139101174349986),(104,14648255077280829923332),(105,1396163717401862163),(106,224854557499398),(107,4464634540574930034719),(109,9187519006128649609381),(111,711654507393851420),(112,9335160514364218851516),(114,16980295843),(116,123157382897716),(118,98967321485352),(119,7563957791726800871560),(121,1013416031178432666),(122,623997043734141873277045841975),(124,139104932896936),(125,10404382508832086253586),(126,389329884951174371177438964367626783047694),(127,16979255381),(130,9261301474976778084557),(131,66195809909387146512580765),(135,123709487865940),(136,1139534415481471191),(137,1139537164662710374),(138,9076811514592278274183),(140,1004404982089474194),(144,139104999710881),(145,136904298913961),(146,1139536612759576738),(149,127008962699471),(153,1139514613868953628),(154,123709555335327),(155,65894242622850078675615876),(156,139102583947348),(157,1261030437732663313),(160,1004390138615357580),(161,1540278906820018231),(162,139101979713693),(168,1044961022799651021),(171,130307430326419),(177,1013428677307007135),(179,153938137628689),(180,9335065933273679994964),(185,869299194304897169),(193,1139547059529613432),(194,139101979811997),(195,136903627808937),(196,1062977070844739758),(197,123709555335328),(199,37782842991582287959179270),(200,16979877973),(201,8301967182756440096913),(210,881448370804924729788666847237),(211,153933574225937),(212,1139547060535492693),(213,51509734935509093791522631834990166022),(214,10773348927599706152964),(215,224855832674310),(217,125355600846953),(220,139100369043621),(222,810742502202318980),(223,1026915284316102788),(224,13134568226422474448981),(227,2150190453584585897409895756611588),(230,1139541561568526509),(231,32704555895081730669069113375939151433695290867716),(232,421967749342159459622661963987299036446724),(233,1035926878462746676),(234,10847144917140509089798),(235,10847144912193109417990),(236,105565331456053),(237,1477237308465381417),(239,8301791526421677801502),(240,74357129229057803783684231),(244,1008886589873487997),(245,819750800968704134),(247,391848905400377352),(248,589330793846625478553500041397),(251,3800484172986658979881),(254,591766774650192435390859231254),(255,32038969482772916761501702),(256,1121523314164293729),(258,391851654179627039),(260,589329584920166268654061879304),(261,1544798997779505174),(262,188022797295635),(264,869283245211238428),(265,31133566412661804285370376),(267,10957829906074121445417),(268,16980074677),(269,8560320698775009263749),(271,102266259734690),(272,3456878235498114094849459555833159719070089220),(276,107598678058756990325727277),(278,8302034746648736022556),(279,126034501461787381667758092),(280,71335183677961894102442152),(281,1139541561568633005),(282,14905446623357811671084),(283,8449626707038511038621),(286,1108012517295775942),(287,1139548709803647145),(291,10920940921526195445801),(295,1396146124410445839),(296,9076811516241478590662),(297,1022569606016082725675769102377),(299,8302007728896847519828),(300,1396176913219117109),(301,12101609103439419719688),(302,869298093920936096),(304,139100369043618),(306,735403486688466248008510922790),(310,1139542112867885218),(311,89464348029149190027550728),(315,869296994543542434),(317,1071986468787331217),(319,139104060186785),(322,1139536612759502953),(332,1013431976446140573),(335,262474118076966323544475885574),(338,1013431976445862045),(339,13134550210374361849892),(340,959367336615452819),(341,123709958062285),(345,1117020816129425449),(349,609136625549358428175966994566),(354,2150098843603716459575852614696964),(355,1396146124611698710),(357,11363757328498919055401),(369,136905708314840),(370,9335169514414097236021),(372,1639370194458026028),(374,1396149423549374486),(375,35062649252999981638787113),(376,126035017979635242799349786),(377,117660630065238),(378,9335092958719265833129),(380,1333122118241820708),(381,623997043734105844477744980005),(385,108211478896886720404004943),(386,11474338740137988890665),(387,170158797070203461017491916287379673071620),(388,127008962617540),(389,125358352932996),(390,124825354434387696456892420),(392,869298644079460514),(396,14648255077280829849604),(397,74961702814827057358561400),(398,123709957996577),(402,16980123821),(407,8052884167513039545321917522477097),(408,136904567431383),(410,609138438975003871658447847592),(411,10920927384338698674184),(413,589328980125787105439928926342),(416,1396146124611772457),(418,1540278907021221919),(419,869299742987010207),(423,881516071277998935079553482793),(424,1062963875161890992),(425,549703412597448901392638066830),(428,9150611998933997396054),(429,1013428677374091409),(430,75264081897717705106325636),(433,117659825045590),(435,80273342496835),(436,138553901129833),(438,86871082803233),(439,105563720646689),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(445,9335034403677772824780),(446,8523427206229543993549),(448,1013428127618302111),(449,123155772080181),(450,11953940565911451246596),(452,1035947775090065607),(454,1031444175731146949),(455,125358554316997),(456,116561924366468),(457,125358017388676),(458,125358554259588),(464,74961702787801061480702072),(465,1013430327178428575),(466,12027736550504854511622),(468,206716307046485),(469,1139547607808778304),(470,1026926829791813737),(471,153935990145041),(472,126457663250566),(473,1013429776953016372),(474,31435797966662248050589704),(476,1117010369560707136),(477,40878324964733532166222064296324644998),(481,136904701649111),(482,117659824758836),(483,8707908164362255843521),(484,15053020595190753755202),(486,923326993851793540),(488,932334193106534532),(490,986377388634980484),(491,119860593524899),(495,402911604467305548626650698080924291088388),(496,136347495702615),(497,1139547610292060348),(498,1026937271394050132),(500,1121527164602982598),(502,14228693133),(505,8449590689239293116622),(507,1135044010395533352),(508,12886237309),(509,16913006713),(510,1261038134314115080),(512,138548129792009),(513,136351521972276),(514,68010047279112320812572822),(520,118211795648564),(523,3800484181234002763814),(524,15436906723),(527,262472305868950137102397882384),(529,1135044009791553638),(537,58337681351883070110957725),(538,138551350796352),(540,864771401797632121),(546,1139528367697477686),(547,123709555400911),(549,9335065931620386021460),(550,1121523316177797284),(552,9076816015442857910427),(554,1121514519011147972),(558,119688268305299409180672066),(559,123159530963028),(561,1121512867729432660),(563,188023401308247),(565,15033860148),(566,292764214899236872),(568,999917878962077846),(570,2150098842696874520912291057254404),(571,10939760727),(577,139103724937379),(579,3837283093786831011848),(581,2515281263158860604190494181310492),(582,100066162040855),(585,74357461319992923332534415),(588,5111741694122328030623350656352413),(589,1108013067185864867),(590,11363757363134139375652),(591,75264413961647174977241248),(594,16711868629),(595,8302039254097393516596),(596,9334921800490532733085),(597,138553766912117),(598,139103590449321),(599,129757876101316),(602,3726481016212118831126),(604,12886237305),(605,106115355779234),(606,869299194304913553),(608,188022595969055),(618,138552692973652),(619,139103590449315),(621,59487516888390889538912365582802534423),(622,126457864577158),(624,58337570662404831394914461),(626,1116972980930379873),(627,1540282755446333462),(628,216058464477190),(631,10330987408378602692630),(639,1139536614101991593),(641,76170628674970787597508732),(643,9187491980683735875782),(646,222656809418758),(647,139102516584605),(654,123709957988512),(655,136347495620673),(657,1116972980930379901),(658,986391683225870493),(659,10920927384338228887560),(663,1135043455338201220),(665,15385147564608570695757),(672,89464975227449398050234376),(675,136352327729239),(683,16980402364),(686,136347764326487),(689,1860038328989442086),(691,9335079445719279796381),(693,9298230997419579277484),(694,1540284404713701431),(697,139099899183261),(699,13134644787616005505101),(702,1639378441399271468),(709,136903627808964),(710,1540282755714834454),(711,1135037413527748780),(715,1648378493358686254),(720,131407076245678),(733,8560329707622524969126),(740,206716306628649),(744,71939646596776407676010630),(757,1333132013376708644),(768,1031438677635891369),(774,103374594981762691779313686),(781,5111776354931606614421562975297691),(783,1022612829947960112727198457911),(785,125908578640077),(794,129757876101284),(803,1139538264174731440),(806,1139538262832316561),(809,1769950938648330244),(810,1787965337157812228),(812,32038895664264827462058000),(813,1823994134176776196),(814,1842008532686258180),(817,9335174023512558411933),(818,3383607),(819,3547445),(820,869298643609600157),(822,247718872374042632),(823,3514641),(824,4464634540571238776840),(829,3514649),(830,3547417),(833,3514655),(836,3350817),(837,14698610901),(838,3252517),(839,981901280825409620),(840,1139516821281816738),(842,3252519),(847,3481897),(849,3547433),(850,1477237857751433257),(852,1783483730447679532),(853,1819512527466643500),(855,14942340130748496445506),(856,107598678076773038303813637),(860,3350833),(863,257522055762161382530610438152),(865,139102919237789),(866,16980418748),(868,3137847),(871,3547447),(873,80273342496875),(877,1130533264211607716),(878,3252549),(879,7674633752569565028492),(884,4624864790042947868979174089867272),(888,14610298737421724516418),(890,981897982156013608),(891,1026900988382969956),(892,954843394345042004),(893,139100368961693),(894,864771401797632064),(895,1134987379439861884),(897,117660629868630),(898,123708950970527),(900,3383639),(903,2924825),(906,1026940575633998021),(907,963850593599782998),(909,819735405523927094),(912,108313439338637),(913,9335079445721628975297),(916,138550545686580),(918,3481959),(926,1035908187637710950),(927,105565330874422),(929,14610298722576773791788),(930,1008886589873487968),(932,206716307021865),(933,107598382910851808959569961),(940,1032507282617047744532183425065),(941,1117012568181407864),(943,3416445),(944,299616552193177004301131112470),(945,3383679),(951,92369446412328),(967,1477236208819634217),(968,76473265890690621108625570),(973,252559716987521837668862312452),(974,41210571074357361143712565876545994872),(980,126454307012661),(989,1121531562716569813),(997,287233222680611878381157646344),(999,7564052382712339865754),(1001,13134545706772720951337),(1009,126455112474729),(1017,16846069956),(1018,1396149423549374502),(1019,125358553636981),(1020,886458763938104537795170590758),(1022,3984960646211910934569),(1035,12544348983853698424900),(1048,1531292599561445461),(1052,1396180210076278806),(1060,126457663250575),(1077,1026919679208005684),(1079,1135032458745421929),(1080,206716307046453),(1084,1860038328989499447),(1087,1116972980930379896),(1089,1787965339640979460),(1095,188022595969046),(1102,981902380337037398),(1108,1008926177124515936),(1112,981897982156128310),(1124,1540287703718486098),(1125,1540282755446382614),(1126,3416421),(1127,1860038328989564950),(1128,3468379737510031573000),(1129,1108009767241474203),(1131,31435281412782840919547912),(1132,31133308234813112372609032),(1133,2287643984012358369288),(1134,3468379744107101339665),(1135,1540282755446104086),(1136,139102718173372),(1137,139104060375253),(1138,1396149973036736534),(1141,1067469668241670228),(1142,16980566252),(1143,9297884160865784561694),(1144,13208364209916567396422),(1145,9150310206077084893214),(1146,8302007728900270194847),(1148,3416405),(1149,1396163717603188789),(1150,1135026966690889852),(1151,138555109081185),(1152,139104999710901),(1153,14497276117),(1155,139104999612573),(1156,1121512868400496694),(1157,3416373),(1158,16980222140),(1160,3383655),(1161,3800484194429417340950),(1162,123158188204128),(1165,9076798001593970114583),(1167,9076816018191838306482),(1169,1121514517600829504),(1170,16980025517),(1173,9224371956382669463709),(1174,1396149973036736550),(1175,1035947774888738918),(1177,3514711),(1178,1044962121103048879),(1180,13134536697924198768681),(1181,1026926273861558336),(1184,136904768676053),(1189,3514697),(1190,846771848440160389),(1193,1531279404817883218),(1195,1477236207812902953),(1197,67102393593621030745907350),(1198,1261061224729329681),(1200,1026919676791791668),(1201,136349911810133),(1203,7084401004151520624668),(1205,2924873),(1206,7121298999747663904928),(1208,138550545711189),(1209,3481929),(1211,12080873557),(1212,1139531116677685405),(1213,846764701413154949),(1214,138555109081153),(1216,11437445230550092947487),(1217,117658213859381),(1218,1135044007442743360),(1219,170427993604127),(1220,105564391350312),(1222,136904768684245),(1223,1333121018595975206),(1226,138551351017569),(1227,138552827191382),(1228,1121513960731312182),(1229,1540282755446136851),(1230,123155772080213),(1232,117661570228358),(1234,138548935098421),(1237,8523404687681584226503),(1238,1333122667527872550),(1239,188023401275423),(1241,100066027806774),(1242,1121523316177813670),(1243,138553498476640),(1244,9076811514592278274246),(1245,74357239909522245437104278),(1247,107598678076772488547999780),(1249,123709957972128),(1250,1013428677844263072),(1251,1013430327178879136),(1253,123709488275652),(1255,138552693170293),(1256,1261055727171272711),(1257,138552827387990),(1258,138552693170260),(1259,138550679904310),(1262,136904768757975),(1264,100067638419510),(1265,138003004629125),(1266,136352327770232),(1267,86871888273438),(1270,846767450393649285),(1276,1135032458745126981),(1278,963857187447693335),(1281,130307430326404),(1282,15235457220),(1284,1071984268623224977),(1286,16980590821),(1287,108202698242201285109932073),(1288,108202698242202934377373737),(1290,138549739921448),(1292,981897982156210240),(1293,14905446628855839596585),(1295,6936846556150277352341345514569732),(1296,153934379614230),(1297,1396149973036711967),(1301,8412674679793524146333),(1302,9150553421901131186296),(1303,8412679160296561352741),(1308,11216408561937858002960),(1309,1396146124343336982),(1310,65893393982529255817584773),(1311,869298644079050780),(1314,8301899612812734611484),(1315,7121262956101197283358),(1316,123709957578897),(1317,139101174407332),(1319,14430150852),(1321,9076843046387410395302),(1322,1477237857751449641),(1323,108312969494662),(1328,9150598493085333971064),(1330,7637744768021773295756),(1331,1040449725315408017),(1332,107603142224867673168977988),(1333,116558702215221),(1334,1044962122311065775),(1335,123156577591336),(1336,1067476821644779680),(1337,16644571233),(1338,14228357173),(1339,3837283092687319384072),(1340,1044961022799421613),(1343,1265563178176593975),(1345,1540287703718486038),(1346,1121527164602982497),(1348,272378244514564324466885181462),(1349,16980476083),(1351,15101255893),(1355,3088695),(1356,123709554950289),(1357,864795044384989340),(1359,1648378493358686257),(1361,1396163717401862197),(1362,188022327492639),(1364,32039855016569795229794310),(1367,1121518367436087431),(1369,136904298897618),(1372,9076870068535266394247),(1373,123709957603409),(1374,68009715161149554038136982),(1377,11437445230550093045801),(1380,9187514498681872752846),(1381,123709555318944),(1383,1013428677843878047),(1384,549705528586604144961552375943),(1385,16711999704),(1387,1333122667527872548),(1388,139104060186781),(1390,139104999710877),(1395,170427993727007),(1398,1013431975909269661),(1399,136904768684247),(1400,1139538264443338916),(1402,74962182511230070920511590),(1403,9150598489234090483832),(1407,986376289995956364),(1409,15033958525),(1410,138553498501185),(1415,123709957595281),(1417,391859900516810783),(1421,1139547610291699765),(1423,4990064567963310287404147288637574),(1424,9224371956382870790301),(1426,626461740068041878162002182184),(1427,9335052420825128099997),(1428,1139547607807819828),(1436,136349911810101),(1438,7121262956101197553687),(1439,136351657033781),(1440,614080526102013752174391304312),(1441,227056064061471),(1443,586846752337671730751123243076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676425 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22dc4a980b30915 0x4fe21888811186 0xa5e1fb804f0845 0x26d403d81e706a5) (w 0xe5c3c582bb0086 0x3c40a1815302ca 0xd5c15c867b1266 0x153c27e85f5019e)) (q (w 0x294c0a98ad08653 0x2684388867d01e2 0x14b41cb84090286 0x1b3416181c3136a) (w 0x116c27e854f0652 0x33c19c83570572 0x50e0f787c90bea 0x66c34d88cd054d))) (q (q (w 0x171414d82c504de 0x7be2a482bf0586 0x1e3c46583dd027d 0x23e44b9893312a6) (w 0x7bc36386cb0d9a 0x235c05b80ab0732 0x50c45b89f90a92 0x13c02d8431117a)) (q (w 0xa5c2408893019e 0x136444088c30672 0x3d607a83f703da 0x120407a89031141) (w 0x11c405f88da827f 0x1f2447a84cd02a6 0x105c2368415072e 0x22dc4fc81cb0d4a)))) (q (q (q (w 0x277419888bd0a6e 0x11fc1fb805b15a6 0x224c07a88a10672 0x2f41d2413f827e) (w 0x4fe4a5813e817b 0x50e07a83c31141 0xb0c15e84db0f91 0x22f40e585431302)) (q (w 0x4fc366872f0286 0x3d4450847f0672 0x23bc56740f587ee 0x4fe26c80c70f92) (w 0xbe20a1c43b07e5 0xb04365869f05f6 0xb7441a8295027e 0x218c02788a108fe))) (q (q (w 0x4fe1fb81cb01ea 0x85c160809d0d95 0x7be16e809e813b 0x7ba09fc13f0845) (w 0x4fc24088930172 0x27a07ac0f510c6 0x2e407a884d05a6 0x4fe2408893013f)) (q (w 0xde449c896b03b5 0x13ec25284591142 0x2b4c16988bd106a 0x4fc07a884d07ee) (w 0xb8c04f8893116e 0x3d442685f9027e 0x3d600188c6813f 0x25c44c28b05013e))))) (q (q (q (q (w 0x16e430240f581ea 0x4fe384875508c2 0x79c030804104cd 0x24413a40418a9a) (w 0x7ec0fc82231476 0x220c35c804d0392 0xfd437883c90caa 0x252c418878f12ae)) (q (w 0x19f435188f90a66 0x1d5c3a787550d9e 0x227c167883f0e92 0x22542b388a105ba) (w 0x7b444d88690066 0x16c1bf85490a02 0x2e441380ab016e 0x79e42a80b30f42))) (q (q (w 0x228405985670f41 0xcc44a81ed0c7a 0x79c28080b9104e 0x9041f7858e83cf) (w 0x2b614480ac8483 0x1ca2137c54b14a9 0x28c2014289811a 0xb8e0648464852f)) (q (w 0x207c05182891065 0x28c41980e9052e 0x28c017883281d3 0xbc5768976805f) (w 0x13bc3ca428988d6 0x16140c2859104f6 0x18e42e088350c6e 0x1ed41a180c71446)))) (q (q (q (w 0xa2425884cd094e 0x1d34367867d0ec6 0x104441283a90eae 0x3a440e802f08d6) (w 0x20cc1e280a31066 0x131c1e240e98146 0xa2623580a31066 0x17842f281691069)) (q (w 0xa5e23580a31066 0x5a430a8a0d12c1 0x1ca423580a31066 0x18143aa894b0782) (w 0x1ddc02b8289052e 0x3a420a842d0766 0x3a6051883308d6 0x20ca0b4c4270c01))) (q (q (w 0x1ca2144c0a3078a 0x5a4144841105ea 0x21ac2a588010516 0x20cc235802f03a6) (w 0x19c2017c0e90146 0x2122051c05702b2 0x186417f40e98816 0x74e29c889882d3)) (q (w 0x2252144c7910c4d 0xc4401742978c7e 0xbfe193898285f7 0x1fcc56e43118d8a) (w 0xd4e05c88848653 0x15d43a583790652 0x1d3c466898315b2 0xc4444b83590e92)))))) (q (q (q (q (q (w 0x2b9a188c603101a 0x15143df8871152e 0xc40668897069a 0xc44145836506a6) (w 0x23441f87e505fe 0x101c29a856085ff 0x98c210851d0b6a 0x9f412e896d113a)) (q (w 0x8642c285cb0c2a 0x2404362855704c2 0xb6c19087e50c5a 0x79e0f3888484c7) (w 0xbfc017860304c5 0x18e442a88951142 0x74a131c6410c7e 0x172c44b8359006a))) (q (q (w 0x1b142ab89250432 0x180c3f283211202 0x2c401740358a6e 0x98c0be87a1006a) (w 0x225c2f180a2806b 0x2c401783210d8a 0x5fc3c0817d0f42 0x98c0bb87bf018e)) (q (w 0xa5c01a808d107e 0x9c4031822e806b 0x23342bc82290336 0x28e01a89d280c7) (w 0xc8401741d385e6 0x1d5441c86048453 0x8be339867b0cca 0x1c2423082638c66)))) (q (q (q (w 0x19c407885b90ce6 0x13f42a68a78852f 0xbfe23d89c685e7 0x184c14d833f05e1) (w 0xc4631e885885e3 0x224a14ec29d08e9 0xba190c8a101ea 0x15432c435985ba)) (q (w 0x2760e5809c80ab 0x1521d2c0191099 0x159411383410fea 0x85c18282ef03f2) (w 0x67c29e87fd03ee 0xc1456140558396 0xd342c1818883ef 0x12620c4c35f068e))) (q (q (w 0x169411841f986c2 0x19cc3328ae6842f 0xbbe31d8894844f 0x24aa04ec2950139) (w 0xb3c01743058992 0xbc4bb8a6a859f 0xd8631c83208683 0xece3d080030f3d)) (q (w 0x15342bf81250b6d 0x115c0ab8084878b 0x4b42ea849505fa 0x78c03e8266810b) (w 0x9f427084ba80fb 0x18fc4db415782de 0xd600c803483c7 0x225a17ec0191129))))) (q (q (q (q (w 0x11c2da43dd8032 0xfde31e883687df 0xfbe24f84eb07dd 0x9c1c883e70b6d) (w 0x442118c5110462 0xe2c00543e788fe 0x100e04f88ac8717 0x214a203c63d10ad)) (q (w 0x104631e840b8172 0x10a427b4417805e 0xa9626682a48847 0x2882019c033005d) (w 0x22b2214c7c902ba 0x18f420144438032 0x221a238c01908d7 0x22544a084738172))) (q (q (w 0x154c16b885708e2 0xb4c01744759082 0x11d642084750917 0x2c4e1806f0281) (w 0x2212037c30502e2 0x2e4017414188c6 0xfdc247c2dd08c7 0x1eec222809f107a)) (q (w 0x277423a85f50aa6 0x105a24ac4750aa6 0x154c3dd82d705a6 0x641a944178bea) (w 0x27a250c02f0933 0x1eec4ee84a1082e 0x12542a982d30bea 0x18f404f441788ea)))) (q (q (q (w 0x125631d841688eb 0xe92250c643082d 0x123c39f43a5892a 0x20fc23e883d082e) (w 0x102a1d2cad3074a 0xb5c569847d0942 0xb4e1d282d3005e 0x105c00c86431331)) (q (w 0xe9416b82d3132a 0x182169c495082e 0xd721d2c599074e 0x16321aec0050722) (w 0x2a142b544178966 0x8562a982150b36 0x4b224ac4e7143d 0x4b6038812f027a))) (q (q (w 0x36606c839d08c9 0x11e27e8217008d 0xb0a09ec48115a5 0xae400082bf053a) (w 0x41878306842f 0x804529429d8572 0xc9c07085730aae 0xb4a070c5530bea)) (q (w 0x33c4fe42018672 0x4de0058136860f 0x1dea187c4711129 0x54c52284c511ba) (w 0x79e0f388968943 0xfba211c17b0845 0x13f416982b90bea 0x246c46d43ef8a9e))))))) (q (q (q (q (q (q (w 0x18429581c30bb2 0x10c40c789528947 0x22120c7c39d0732 0x214c443847f08e2) (w 0x106c1e4447195a6 0x232c1a284bf02d6 0x19f438483b501e2 0x1c1c380868708ba)) (q (w 0x63c32981af0caa 0x2dc0558399073a 0x21642a486e90166 0x217406782b90002) (w 0x5ec25040ab80b6 0x2cc3cc89670252 0xfbc2cd821f08a2 0x201405584fd05e6))) (q (q (w 0x10c431e87d910ae 0x2b4c169845b019e 0x11c401785f505be 0x215c23f88548157) (w 0x2ae56980ab0c7a 0x4a640680f903cd 0x134c3c181650945 0x70c23687c114ce)) (q (w 0x22a44d58599074a 0x2cc3d181450d86 0x4a423f880f00b6 0x100c00c83ab0402) (w 0x17d42a982df0156 0x11c4569802f05a6 0x215c23e830e8157 0xb7456980ab0902)))) (q (q (q (w 0x190c21a40ab805e 0x59646981688253 0x1fc05583590251 0x1fe1ac80ab005e) (w 0xd4a055c011026d 0x1fc00c88950902 0x4de00c87028253 0x4a409b80e106c5)) (q (w 0x1fc15680190fca 0x11f423f845e8253 0x1f8407041378252 0xab444381370682) (w 0x4a423e847f00fe 0x1fa070c07f0172 0x3ac16041298172 0xa5429386990cca))) (q (q (w 0x384569413780b6 0x5a60bb8ace81c3 0x218c0bdc6430805 0x6be058807e831f) (w 0x384100c0b91125 0xc3e31d84a500fe 0x1fc15682310a25 0x221a118c54f09fa)) (q (w 0xf0c0948345894a 0xb84406430f861e 0xd8e187813d03ce 0x8c458f858106b9) (w 0x153c1708231893e 0x5f409e836309fa 0xab416982b90bea 0x6bc18787a100fe))))) (q (q (q (q (w 0x38431e88a0827b 0x4f6187813d10aa 0x4f444a80e1132d 0xcbc354413d861e) (w 0xb040e282b90002 0x6be14a80cf0cca 0x10a2187c1370969 0x23f2113c7c9044e)) (q (w 0xf6403085250b32 0x70c24a839703f2 0x158c20b856d09fa 0xae400087090c3e) (w 0x12dc46187ff019e 0x299447e432f82de 0x14941a3812d00d2 0xa3c10a8669097a))) (q (q (w 0xcbc339895d0f16 0x2c43d6822702de 0x218c170881b016a 0x100c3ff85530c86) (w 0x33c070807f0bea 0x18ec034c2d3027a 0x1eec05c888c842b 0x1fc2fa88a70aa6)) (q (w 0x268406d844c844f 0x16641f6824100f6 0x16d42db809b0132 0x202c050828d085a) (w 0x1eec09e845b01c2 0x2e402d80490bea 0x1fc156834102e2 0xd92024c5f50f76)))) (q (q (q (w 0x1af413486650442 0x7e42a480bb0d7e 0x1ee15c80011112 0xb4c15c84fd0461) (w 0x4f422d807f055a 0x4da050c5f50f76 0x284444807b053a 0x18f442982e11016)) (q (w 0xd040b8804901e2 0xab405c80a9016a 0xb4c06780e100fe 0x126c0348215044e) (w 0x17d43dd813d08b6 0xa5416581ae8093 0x214c170880a80f7 0x23ec19f807b0172))) (q (q (w 0x19cc48586651546 0x1fc3dd80490cea 0x1a410a822705a6 0x19a2024c13d0bea) (w 0x186c1b2814d0926 0x18d42c1844f068e 0x228c22684fd008e 0xae415880bb032a)) (q (w 0x3841698295055a 0x126c03f80690bda 0x4f422d85f515a6 0x1ee10a82e1101e) (w 0xd3445485990669 0x13f41b28347025a 0x4dc0fa88a304d2 0xc04157829d0a4a)))))) (q (q (q (q (q (w 0x2a4407805b0572 0xfc0a340a1816a 0xd1c4da80430576 0x113c2c183970c36) (w 0x113431a84fd08ca 0x1ec0ca88a30962 0x3c405082b10176 0x242c34f867b1266)) (q (w 0xae436386cb0d9a 0x126c2f680e1055a 0x221c569845b0bea 0x2c410887a30252) (w 0x33c170880f00b6 0x89c0248b03052a 0xb4c03f813d00d2 0x10ca01fc2150262))) (q (q (w 0x10e27e804714a6 0x2a414e82690d7d 0x7e42a480b506ca 0xccc0e180431146) (w 0x84401f8aa30582 0x203c02d80b10f46 0xae40248b0305c2 0x38403f8295055a)) (q (w 0x89c09882d3019e 0x17d424d8069042a 0xfe2a9813d08b6 0x70c170830f1015) (w 0x164424f80611112 0x1b3c1cb876b0c6e 0xd0c262820502fa 0x116c3de8a7515ce)))) (q (q (q (w 0x1eec3078411019e 0x4f4034803f0bea 0x1fc05c82d300fe 0x2a7c19b88a28087) (w 0x13a42c8873907d2 0x1a7c3b5805b0c6e 0xe5c1ce8399101e 0x81417086cb0d9e)) (q (w 0x2c0c5738343098a 0x428d863b0f82 0xb4c09e807f0572 0x10c01f80690c1e) (w 0xb7c017403f8aa6 0x11e58188628087 0xba024c5f71371 0x12944064069863e))) (q (q (w 0x202a03dc81b0032 0x203c31d807b091e 0x120407c872280f7 0x28616e80ec80ff) (w 0xe8c56581630de9 0x2ee1ab87b303be 0x36e4e28acb0de9 0x1e4c406817d138e)) (q (w 0x1b3449980b1135e 0x202c24080bb15ce 0xb74401802f0142 0x1ec01f881305ae) (w 0x2bfc191807280f7 0x2861e7816f0a4a 0x2ee3f1812b0365 0x386405843b1565))))) (q (q (q (q (w 0x3b63b7814508c5 0x11fc07684470de9 0x201450a80e107ce 0x6450a40e180f6) (w 0x38403d8805101a 0x12ba03bc07701c3 0x2ec592857f071a 0x8bc2a281b30fc6)) (q (w 0x1dd40638343034e 0x5f40bf81df0f26 0x234088880301b6 0x1dc40286391036) (w 0x1dba03bc0e11032 0x2bb43b740bb830a 0x118a06dc4cb0842 0x36c37a86151202))) (q (q (w 0x202c32088050176 0x38440c807708f6 0x18e440d8019101a 0x29bc03bc0e11032) (w 0x206403d89888177 0x1de03b880f0176 0xba03dc2b7005d 0xb4401740bb85b6)) (q (w 0x386150802e81b7 0xba076c2a3005d 0x6d40174129862e 0x4de0dd802e825b) (w 0xba09ec2ad0379 0xcb40174147856a 0x6be195802e82c7 0xba0d9c907005d)))) (q (q (q (w 0x51401740a5814a 0x6d651f802e828b 0xba0ddca4b005d 0x240401740f381e6) (w 0x77e492802e837b 0xba0fac6c3005d 0xab454d42158a1e 0x89e37d802e8443)) (q (w 0xba118c567005d 0x86401741b98372 0x986130802e8433 0xba006c00d005d) (w 0xbcc01741f183e2 0xa8615689e0853b 0x227a017c26d005d 0xfc445426d83a6))) (q (q (w 0x2c6c44b42a39122 0x260c56c85750ffa 0x20341ab899906b2 0xab601f889905c2) (w 0xbe20d5c33f0355 0xb8440686c10d3e 0xd5c4cc803f1132 0xb0406080cb0356)) (q (w 0x226c35e8665125a 0x72c1ac829510d2 0xb8440683571332 0x1d0a157c03f1132) (w 0x2034165889b0492 0xab445082af05c2 0xd5c4cc8359052a 0x137c3dd88948493)))))))) (q (q (q (q (q (q (q (w 0xc0405c8621110a 0x14841a385bd06ca 0x16dc2c885750b06 0x72c3f284150b6a) (w 0xb8440685430bda 0x1e840b7803f1132 0xd6415688a10162 0x1d7c2ac83571332)) (q (w 0xad6365872d0d8e 0x184417880fb0c41 0x92c1b286a90602 0x13e42c18521068e) (w 0xde417485150a32 0x25cc39682b50782 0x2b0c36386cb0ebe 0x220c33f87350492))) (q (q (w 0x1f9444d8195033a 0xb2c2f681cb10d2 0x16c01f88990a86 0x30406382e1101a) (w 0x2c43d0830702de 0xa5415688a1055e 0x14041ab899906b2 0x73a07dc2690ab2)) (q (w 0x1a6405a86651222 0x226c07d849d05f2 0xabc16585ed10d2 0xd6415688a1052a) (w 0x2264170880d0a86 0xd5c4cc80c1007e 0x93c20e809281f7 0x12f40e888950f02)))) (q (q (q (w 0xc0405a80eb0f76 0x127405c82b1110a 0xb2c2f688691136 0xab44508295055e) (w 0x1a8433780c1060e 0x1a64332892d0666 0x72c2a1805b03f6 0xb8440683571332)) (q (w 0x6ac1ac803f1132 0x7ec34c8665125a 0x72c434889b01f6 0xfc44c854306b2) (w 0x304170880d00b6 0x15641ab89990196 0x2e422988848127 0x24c065c5cf0c0e))) (q (q (w 0x94c34c409386b2 0x225c517898f093a 0xa5416585ed0396 0x6241b240eb901a) (w 0x19643df82450cd2 0x3c40b3815302ba 0x1f9444d87bb112a 0x156405887a10596)) (q (w 0x1b2c34f81fb04d2 0x2e4442854300b6 0xa5416086cd0cf6 0xabc07580930396) (w 0xd5c4cc82ad1142 0x20341ac803f1132 0x32c1ac40fb85c2 0x194c1cf8a548197))))) (q (q (q (q (w 0x9d43df86b3056a 0x3c40b380a902ba 0x1eec07d8895041e 0x67413488850196) (w 0x19ec17c81fb0172 0x1b2c366869f12e6 0x3ac2ac80930582 0x72c434854300b6)) (q (w 0xabc165803f1132 0x22841ab8999052a 0xd64170880d055a 0xa8c07f88988127) (w 0x3b4094807a8197 0x3ee23d814281d7 0x22f200fc01f05f5 0x5c44e141298c7a))) (q (q (w 0xaf42e28a0e8287 0x1d5c3a686cf1222 0x59e11486c482bb 0xf7a07ac0ff01e9) (w 0x2cc09940c5818a 0x6ae2c2862d0313 0x2864205863910c6 0x2a3c42984cb098e)) (q (w 0x5720e7c03f10c2 0xecc3d5415d8396 0x916049885483a3 0x227a124c6431129) (w 0x74a125c0930146 0x6444f424f8032 0x20fa13ac24f04a7 0x227a14ac48d060e)))) (q (q (q (w 0x10f405542ad87c2 0x72c57a40ab887e 0x12b402842af8386 0x3564e880d4856b) (w 0x11fc02481150761 0x4141c440498bee 0x4162ea846f09da 0x12208ac63d01e9)) (q (w 0x96a024c03f07a6 0x18b215bc3c107ea 0x3fc05142bb82c6 0xb0601a825281ff) (w 0x482125c0190495 0x4860c584530baa 0x484240847b04a5 0x486090847b006a))) (q (q (w 0x1da0c5ca83113d 0x60c04982e1009e 0x8fc14440938242 0x1fec59f84210afe) (w 0x24e04982b90662 0x24c11fc0b91111 0x2e415140938242 0x45a049c1210126)) (q (w 0x22c55e814d01ba 0xd9425483150d22 0xa2c06ec4cb07a6 0x53605c8890822f) (w 0xb8403b42898242 0x2e4151809d05a3 0x31c14480930242 0x2fc199840485a7)))))) (q (q (q (q (q (w 0x4e404e81f708fe 0x1ef40bb82e100ee 0xa2405c82d30546 0x1be2049c1210126) (w 0x40408480750052 0x80c13b82070112 0x53c0a581930502 0x133c0bb83cb01ba)) (q (w 0xd3406640298fc2 0xe3c3f080bf0052 0xa609083cb0a02 0xa44728333022d) (w 0x1d5c36781210fc2 0x5dc049854510e2 0x4843de8093006a 0x24c30182b9167e))) (q (q (w 0x21c43ab86cf15ce 0x2cfa014c0930a8a 0x108409285b70ab6 0x22243f0861d11d6) (w 0x180c09082b90052 0x191a014c0b90126 0x191c17a4035875a 0x2e414583e51116)) (q (w 0x152c03b853f0a6e 0xc601883dc80eb 0x44402f80350e29 0x1d401889cb08f6) (w 0xa42a5854500ee 0xfc49740318a6e 0x12417240358eb6 0xa4018853b006a)))) (q (q (q (w 0x17e29b828b0c8e 0x1da03ac9dd1169 0x14dc03a854900be 0xe2c1c8405f8062) (w 0x49415a86150c8e 0xcc42bf87fb0c4a 0xc4547853700be 0x13fc028405f8052)) (q (w 0xb8414240518306 0x94a028c53700a2 0x1d6018805f05c2 0x1d403b854907b9) (w 0xa4018805f00a2 0x146263875a8063 0x92c02fca8f0299 0x22605c868e80eb))) (q (q (w 0xa40444093884e 0x161413f84f68113 0xf9c03f80930112 0x92c03a847f0246) (w 0x61453a40758052 0x112c57387bc80ff 0x1b3c03f80b90d1e 0xc401486050eae)) (q (w 0x28a014c0750bce 0x1d40148019151e 0xc6538862c8053 0x152c03ac0bb00ed) (w 0x18b42bf823080ff 0x8a43de81550f3e 0x22603b805b01e2 0x8a401887050d1d))))) (q (q (q (q (w 0x54c04484cd0896 0x224403b805b01e2 0xd92044c0bb06b2 0x1ef43fb8177024a) (w 0x1d5419983430c0a 0x1f84044867b045e 0x4e41ac889100fe 0x1fda044c0290452)) (q (w 0x24e03f860502ce 0xd9401781cd068d 0x2b5c17c82691116 0x2ec03b807f0fc2) (w 0x108404987570d46 0x5dc26680310d1e 0x31c3de844b0452 0x4e41ac88910112))) (q (q (w 0xbc2b0409d8052 0xd7c2c385b70b66 0x7ea017c0bb068e 0x25b413482eb058a) (w 0x6840cd802f06ca 0x10840b38889013a 0x1f8444682b90002 0x112c34780c100fe)) (q (w 0x1a8c05d807700b6 0x133401880930eae 0x31c3de81770452 0x4e41ac88910112) (w 0x1204160402f8052 0x6f42ea8a8f08a6 0x2ea017c02f0052 0x6fc0dd40318052)))) (q (q (q (w 0x1b1419285850016 0x8a431681bd0c2a 0x26ea03fc0310052 0x16d40738561074e) (w 0x1674003800502ee 0x6fc28e84210976 0x15fc11d818d0996 0xd6415c81bb0372)) (q (w 0x17542e582290c5a 0xc401481bd0c2e 0xd640c1400580fe 0xbc224800501fe) (w 0x10c13a40058052 0x12042af898c805f 0xbc24c8019113e 0xb2017c01903a6))) (q (q (w 0x8427b84ed026a 0x280c2d485a7113a 0x1164471872107d6 0x76410a81af0d16) (w 0x227c240898d11c2 0x13c065402d8032 0xb40c181e7007e 0xbc03b80050572)) (q (w 0x1da018c24f005b 0x14ec0e0407f81b6 0x20f4001883e8113 0x3e4301802c8127) (w 0xbc03b402d83da 0x1eec1a9402d805a 0xb441f85f90916 0x10b41ad8982805f))))))) (q (q (q (q (q (q (w 0x1a6c19b82730f02 0x122c47083010eb2 0x225c0f3805b0902 0x215401785370ab2) (w 0x20fc16c808d00ee 0xf8a016c249005a 0xb4122402f828e 0xea204ec26d005b)) (q (w 0x1da05dc53f02ba 0x10c03b40c1825a 0x134c26888a88197 0x36e1438242819b) (w 0x16b42db82790b41 0x37e0b080de81bb 0x16d2073c5870575 0x18fc3a240f9885a))) (q (q (w 0x131c26583d681ff 0x42654783948203 0x13c3f8803f0a45 0x45e38b837100ee) (w 0x14ba06ec3cb01b9 0x295c1bb8af10662 0x49605882ce8243 0x43e1b88449021d)) (q (w 0x1ffa096c8171551 0x1c6a096c12d0322 0x4b209ac08d000a 0x1a941de83f5073e) (w 0x1d3c3aa88f91296 0xe442f283a907b2 0x1cf402d810f0df2 0x14dc2ad854d00ee)))) (q (q (q (w 0x1b4c198887f0242 0x43e1b8837906ce 0x422090c64110fd 0xb5c3fd4109821e) (w 0xdc408b87d50c72 0x43e08481350dfe 0x1bfc08782e10a45 0x11dc1b883f9026a)) (q (w 0x4261b881090e2e 0x12943fd410f81fe 0x1c5c1ca8371021e 0x4b60c38076822f) (w 0x4e600c86450dfd 0x122a0a3c6430fb1 0x1b943ea88cd0fa6 0xfc39e81db009e))) (q (q (w 0x45c37b837106f2 0x52c322887e8297 0x4243a280190dfe 0x4e43a2414b822e) (w 0x37208bc1170212 0x157c1c9830b1406 0x1fec01f814b00ee 0x7a206ec371022e)) (q (w 0x37457886ff0212 0x3742ac837714ae 0x374087887e81bb 0x1c5a084ca4f01bb) (w 0x426084810f8032 0x6cc0a281010209 0x11fc1f380b3002e 0x12e43fd803f0bee))))) (q (q (q (q (w 0x135c05c80330e8a 0x1be407a871701ba 0x40637f80770212 0x1fec09181470e89) (w 0x1bfc07281010972 0x1d1417084e481cb 0x40637f80e5026a 0x135c00c80b10065)) (q (w 0x4d43a2807701ba 0x4141948016820b 0x1bfc08087e101ba 0x123c3fd401781ca) (w 0x4d43a280170c7e 0x3fa00bc6ff01ca 0x43a072c6ff026a 0x3943ad80dd0b16))) (q (q (w 0x5c1e683d107aa 0x192c43f40e58dfe 0x40600c86fe81ff 0x5c1ba845501fd) (w 0x39437e89cb0e8a 0x396080871701ba 0x39407fc0b90df1 0x11fc1dd85068203)) (q (w 0x1dc24580330e8a 0xdd41b985f70086 0xf3437f83d506f6 0x1be407a801707a2) (w 0xb2021c10101ca 0x4c00b40e58032 0x41631f83e0802f 0x2b22066c4cd0199)))) (q (q (q (w 0x8740834109807e 0x43e2f6849c820f 0xdf208bc4830789 0x152412341238796) (w 0x1062cd8040826b 0x7a05ec36b0179 0x17a4031401f80d2 0x4e62a282b680c7)) (q (w 0x1da042c085025d 0xa0c03b41478abe 0x53e14580768297 0x1da0aec55b00ed) (w 0x155403b41618aa2 0x63616c8076830f 0x1da0c8c2d500ed 0x9e403b4193851a))) (q (q (w 0x17602e8076835f 0x1da0dcc1dd00ed 0x6dc03b41b18362 0x6de0f681ea80ef) (w 0x4f20dfc1ed037d 0x7b4148413d83da 0x7360f682e68383 0x7620eec1ed167d)) (q (w 0x10c27241d983da 0x1d14002843883cf 0x10c43f86ff03ce 0x10e021812083cf) (w 0x1c6c02182cf0df9 0x1bfa021c10103ce 0x21fc21c810102ce 0x3742bf85110ab2)))))) (q (q (q (q (q (w 0x10e02186ff06ee 0x65403d41018c72 0x79e080887e8243 0x10a0f4c63b0085) (w 0x1162021c6fd0c7a 0x12040f340dd81ba 0xcdc0a740dd81ba 0x7a43a241e784d2)) (q (w 0x10a06ec0ff01ba 0x40406e887f06b2 0x3fe12085b28087 0x82a080c4cf0a05) (w 0x16e40678aa50686 0x1a94271816a83d3 0x17ac057801d04e2 0x1d5c3aa86a31296))) (q (q (w 0x6642a586710c0a 0xce41a1807903aa 0xc642dc80530736 0x364306846510f2) (w 0x1bc434a84611336 0xae400083c90d12 0x7633280cf111e 0x33c2e38633057d)) (q (w 0x2bfa00ec01d0cca 0x1eb418280a113c6 0x2ac47e878b034e 0xc742108427085a) (w 0x27543e48863115a 0x33c14b405382a6 0x1314131805282d7 0x100c46380f50962)))) (q (q (q (w 0x4fa0ccc8a1019e 0x23f209fc6730cf6 0x14c26784c90246 0x19040f1863f0f92) (w 0xc8430284ab03d2 0x228402788bd01ea 0x22b4080805283ab 0x4143e488a101ea)) (q (w 0xce41cc801d07b2 0x21e423284610686 0x230c0ea874d0e12 0x76450813f0c06) (w 0x21c405a830d0e99 0x1d341cd88ce80a7 0xfec03a887100a6 0x1e6a00ec8a1003a))) (q (q (w 0xe601c839b016a 0x2d432d88c30079 0x65c01c403d9102 0x1d8201cc8a11102) (w 0x8342f38039007a 0x21c43a6870908ca 0xe6c0eb40399142 0x194c34984650072)) (q (w 0x1c2405a820d1102 0xe645088710e9a 0x2b5a01ec39b1141 0x75c17686a9044a) (w 0x230c158803d0f36 0x195423286a30d9e 0x83444086530d26 0x1d3438488df016a))))) (q (q (q (q (w 0x21c43ab86670bce 0x23c201cc0391142 0x6bc10f403d8b26 0xd5c53940538296) (w 0x146265805081eb 0x111a080c47f09e1 0xf3c091413f88fe 0x53c0ae85b68297)) (q (w 0x7560c8884a832f 0x65e2138581032d 0x8e011813d059d 0x8e0118a050a2d) (w 0x8c03881250f55 0x13c425842707e2 0x272c44f88bb032e 0x8e2c08481070e))) (q (q (w 0xe1c4e5851f113d 0x8e240802310c2 0x25a038c25f0a69 0x8a01dc09b0076) (w 0x23bc1c040238296 0x275204dc4d90f92 0xce40fb40038006 0x1dc10d405580aa)) (q (w 0x22b203bc16109fa 0x68c28241259606 0x189a0a5c5ed0af2 0x18542d1859b0d22) (w 0x4ac0a885af1152 0x78c17e81170afe 0x53c45288a309fa 0x1fa42a5853f0a8a)))) (q (q (q (w 0x45e32088570a6e 0x5462f186c51145 0x1d40ca81f30bd5 0x1e8c0aa867100f6) (w 0xa4c3518229042a 0x18143ab86cf057e 0x4841534161818e 0x59c4518161110e)) (q (w 0x261c15f82930b8a 0x1d5c3a786cf119a 0xd0c06381510c0a 0x175c0de41218452) (w 0x6fc013845682a3 0x161c0a8807b00ea 0xbf421d82290afe 0x5861ff835082a3))) (q (q (w 0x54611481510c59 0x5820d1c2291219 0x185c23788a90976 0x189c2e585d50c2a) (w 0x6540dd41618fd2 0x15fc451837f0a12 0x68c06681610aea 0x17941d4874f119a)) (q (w 0x1f040a888870912 0xbf430182290242 0x12e0258382819b 0x1d5c3678ae70f82) (w 0x45c3f480cd10e2 0x12e3f4804a819b 0x312090c3270705 0x4ec35880a9137e))))))))) (q (q (q (q (q (q (q (q (w 0x6443c1805b033e 0x15fc1a488a302e6 0x1e8c56c85730aea 0x19f435188cd0162) (w 0x21b443887570e9e 0x1f0409085e70fd2 0x45c06688410096 0x78c0668841059e)) (q (w 0x3c00b404b922a 0x9404240178012 0x61c0dc8a52810b 0x12e31f804a818b) (w 0x1d5c36781cb0ff1 0x10a066c74d1222 0x2e0058011002a 0x13e42d78b470b69))) (q (q (w 0x166c06281af00c2 0x16ca008c1870372 0x562d082330382 0x214c002808d1079) (w 0x1840c486c480c3 0x286208bc6410096 0x23b454583d9008a 0x1cdc2ba822b0afa)) (q (w 0x23340268089054e 0x18143ab874f0cfa 0x213c2f2861d106e 0x2862026c4fb0a7e) (w 0x17fc07080450356 0x18400c81d3009a 0x2432022c04b0c82 0x1ee450c81550266)))) (q (q (q (w 0x54c27984cd098e 0x640e9804b008a 0x233404440458c82 0x18941e085750dca) (w 0x28643bd861500ae 0x11420a8427085a 0x14fc025864100c2 0x16cc1598052808b)) (q (w 0x1d3c1d4404d8b5a 0x1342ba8089119a 0x24ec02284210b3a 0x86408b841910b2) (w 0x216c29f80b904c2 0x18430e80170c06 0x26ca022c04b0c82 0x22c4265842115da))) (q (q (w 0x6f41148615121a 0x114002808d0542 0x1904030801903a6 0x9c09e40458096) (w 0x12c05c8060804f 0x340f8404d8c82 0xdc05e400d8afe 0x105427981530ce2)) (q (w 0x252c352813904b6 0x4402d86050eaa 0x3442c893b0a8a 0x73c02682610b36) (w 0x1842f2861d002e 0x17ec28d804b0c82 0x3600c81d3008a 0x10841d380710825))))) (q (q (q (q (w 0x166c48688b10996 0x98411485d30c2a 0x1404682a1037a 0x18430e8017001a) (w 0x1142fd804b0c82 0x74c547801903a6 0xefa006c04b0032 0x4620a842d0802)) (q (w 0x802022c00d07f5 0x13c426404d801a 0x36401c4053917a 0x2a8c126874d0e12) (w 0x1d5c36780cf058e 0x5f44e1403990e2 0x1860be843280af 0x16ca038c4210015))) (q (q (w 0x37206cc4270b12 0x3860098009001e 0xda208bc6390099 0x341b04121801a) (w 0x4e600689d48267 0x4f631c800d1349 0x18e445e839b0021 0xa64576847b03a6)) (q (w 0x18143aa894b027a 0x484022800d0096 0x2a008c1170bce 0x132c26381519596) (w 0xe4426416188f6 0x12c40b081d30c72 0x12c09e801102fa 0x11408b8121001a)))) (q (q (q (w 0x4f623d81688023 0x1120b0c00d13ad 0x2cc0da416980ea 0x261c13488ef06ca) (w 0x136445e81cb0a82 0x1b3c09c83570096 0x273c30287570d46 0x5840b4805b001a)) (q (w 0x18e402280110242 0x68e00881688313 0x88c14d850d0d55 0xaf416180370b2a) (w 0xbe405d80cd0a82 0x1a8c46188bd0396 0x16c30287570d9e 0x62419981a30c72))) (q (q (w 0x344e781390002 0x69a01bc1610242 0x2ee1a180c7045e 0x12c0298a8f03a5) (w 0x5a431c8037001a 0xbfc0a840118022 0x269201bc47b138a 0x3402580cd82fa)) (q (w 0x6741c24151808a 0x1b7404885eb066e 0xf24378841f01aa 0x76c13783db0606) (w 0xdc0e9839b08ce 0x252c0c8805b02a2 0x19f435187091222 0x21c43ab874d0eaa)))))) (q (q (q (q (q (w 0x136444088c3117a 0x484022800d0096 0x24608b84490022 0x232421b80b5143d) (w 0x24631c809081ab 0x11404882cf0021 0xe8c267800a8023 0x45e0c8884c8123)) (q (w 0x18cc0cc80b10035 0x12c26c803910e2 0x1124006804506ae 0x174200dc1d3009a) (w 0x61c2cd81b90082 0x1844d2403989fa 0x53c07080110072 0x13401b801b10de))) (q (q (w 0xe6022804b001a 0x5642c880f90f15 0xedc2df80f10c6e 0x33c10284c5154a) (w 0x1dac36689330cf6 0x18d207ccaa30d9e 0x1f241a381b10b06 0x21bc01c833301f2)) (q (w 0x12c01b81d30036 0x61c026800d01c2 0x334022814f0022 0x45c00680450096) (w 0x18201cc00d008a 0x13f42dd8a6d0592 0xf7c0cf88b70a9a 0x1e2c1cb839d051e)))) (q (q (q (w 0xb8c3d680b5041a 0x2c406484c50276 0x384008851b008a 0x19f40e9805b1102) (w 0x1d3438487570d46 0xdc00d884d0b92 0x152c025804d02a2 0xb32066c00d0072)) (q (w 0x176c2ec80dd00de 0x124c04580870ba6 0x1842cd81e504ce 0xd2c2fe80e10552) (w 0x213401b89a500df 0x18d42d2852c810f 0x6540e1854d09fa 0x79c2f581fb116e))) (q (q (w 0x3343e4808704d2 0x6c351884d0bfa 0x5442e480370eae 0x13401c854b00b6) (w 0x44022800d0096 0xe60b4801b8c72 0xa9c061819b042d 0x288c01b85c50272)) (q (w 0x35c063834303a6 0x22dc16781611186 0x1d3c46687570d9e 0x152c00684ab0c0a) (w 0x11400d804b0072 0x1e3c20a809a809b 0x22dc1ab813d0272 0x12ac30287551296))))) (q (q (q (q (w 0x1f2402580390a96 0x21e2043c045001a 0x21c0e9816b0332 0x16c1ab84d90666) (w 0x3425586050e9a 0x11402580390a96 0x5ac0cc801c810f 0xd5c26c81d3019e)) (q (w 0xe402d854b0096 0xd9200ec00d008a 0x1340598087036a 0x58400e80370272) (w 0x11400d804b059e 0xd5417b80f2809b 0x1f244c381c314a6 0x1eb40da8365068e))) (q (q (w 0x15342fd8017059e 0x134059829d09fa 0x1d5c36781390022 0x7401b89cf0c0a) (w 0x152c00682cf02c2 0x11400d804b0072 0x2cc07587ac8023 0x9a425d85eb032a)) (q (w 0x18143ab86a30022 0x7401b89cf0272 0x152c02582cf02c2 0x5c022801b0072) (w 0x6c1674011801a 0x2ec0b04017808a 0x23bc3d6878b002e 0x1364008817d02fe)))) (q (q (q (w 0x12c0228357001a 0x3631c80390a96 0x10a008c0830015 0x260098009001e) (w 0x247a007c9ed00f5 0x38c0f0401381da 0x3bc0088098802f 0x1094005401182da)) (q (w 0x5b40c980ef0022 0x6e0a38aee8023 0x174c57880270a21 0x15644a0401d941a) (w 0x15642bf801c804f 0xde08988a4803b 0x87c2d080ad01b1 0x189411080150c2e))) (q (q (w 0x2c2c28427121a 0x241f3803f027e 0x50c28e800a802b 0x2a01cc4cd02e2) (w 0x1161558111088e 0x7e41b2894d068d 0x49a025c00902de 0x25ec03383130232)) (q (w 0x212a003c00702f2 0x3ea026c005011a 0x11e2033c4c70996 0x40c2e5814901d2) (w 0x102a041c441060a 0xe4a043c1471282 0x2b645278add010a 0x2ce40c283270d8a))))))) (q (q (q (q (q (q (w 0x53445588ff10c2 0x87a042c8ab01ea 0x241a3408b8012 0x26600482fa811b) (w 0x12ea04dc00906e9 0x2401540ad8012 0x2ee00485728057 0x7e2061c00902ad)) (q (w 0x2400f40cd8012 0x260048060803f 0xec04b808f04f5 0x10b40be858100d6) (w 0x19c022403b851e 0x17c042406188f6 0x216c16b884480bf 0xb440434067807e))) (q (q (w 0x129402f408580be 0xfc05c888a810f 0x8fc2f88054811f 0x2140438055811e) (w 0x2422047c05f0ab2 0x23c04380978172 0x198c26a408f80be 0x1544a080b914ea)) (q (w 0x2e441e40d79282 0x250406b809681b3 0x23e02f8085011e 0x129402ac055012d) (w 0xcc423940978ab2 0x23c04b894100aa 0x248c02ac08500be 0x154205805f0892)))) (q (q (q (w 0x9c321847280ab 0x11fc23940858662 0x6e321812d0036 0x1ea2047c64300a9) (w 0xc0402c4097806e 0xdb4005833d121a 0xa94223877f0f7a 0x5202cc79f04ae)) (q (w 0x67c05c80590236 0x1244ee8537047e 0x2141ab847308fe 0x23c043846b0036) (w 0xab400ac05500be 0x1562ae889e8037 0x8c3ad4059802a 0x8c311405f87e6))) (q (q (w 0x21e00a8252810b 0x23e1e584210741 0x28457f89e31641 0x35e2138a610eb6) (w 0xacc2b584fb03f9 0x13dc2588023116a 0xe6c098822d0742 0x37645d85430f56)) (q (w 0x30c1b2832301ae 0x1eac0478015113e 0x12f419180dc81af 0x64406b828f085a) (w 0x212c1a580b10f56 0x1b3c12c8a8881af 0x22d438884fb0a76 0xe8425881970316))))) (q (q (q (q (w 0x22ac1cd8131045a 0x5444f804f020a 0x9405040dd8f56 0x2bfc59087f3085a) (w 0x3742138a610eb6 0x22ac05887ab011e 0x35c00a889f020a 0x218408288ab11e6)) (q (w 0x227c45d80870262 0x1dc0254025802a 0x1d6a025c187029e 0x23c02b8a490142) (w 0x16dc120812e80ef 0x13240918427019a 0x1eac025807714c2 0x5444f80190162))) (q (q (w 0x12e0ee8187029e 0x2ce400a80c300dd 0x22ac479804b00df 0x4c443080250036) (w 0x15c3ce4025829a 0x244401e80d48097 0x15d4282871f0e12 0xacc27d819f078e)) (q (w 0x109c5658023116a 0x12c2588a6107b2 0xe6c2a18b39011e 0x227c45f887d1176) (w 0x13446385ed002a 0x22ac479819100de 0xd2c05f81310036 0x227c01280cf1096)))) (q (q (q (w 0x960a68861002a 0x1f1a01ec9350011 0x227c1cd8025040a 0x218445d81d5002a) (w 0x83c12a80fc8097 0x34433f873b0b2e 0x2d4260820d0c6e 0x1b3c34189330ed6)) (q (w 0xd0c57383990d9a 0x183c06482050162 0x146c0ea806f898a 0x1f1c00a889f0096) (w 0x22ac02688c7004a 0x1ba025c8610036 0x943e3884b009e 0x1344638015113e))) (q (q (w 0x12c430801b1156 0x103403e800880ef 0x10fc055802b0136 0x5f401d8457046e) (w 0x1e5028a49000e 0x244c0a5810f038d 0x1c45a84fb033e 0x23343c480b50152)) (q (w 0x1c2c1bc81590cce 0x26bc46c88d10e22 0x16c45f887d098a 0x2e444885430736) (w 0x231c03b80b10f56 0x12c00d88ab009a 0x227c01287c70192 0x1e45d8861002a)))))) (q (q (q (q (q (w 0x1e245a186730275 0x218445d8007051e 0x227c01287c70192 0x22003c04b002a) (w 0x13f42dd8a6d0592 0x15242bb40098a9a 0x287c2e18009116a 0x1c242608461016a)) (q (w 0x19cc1cb8399119a 0x21f407888d10cea 0x13446380c9117e 0x16c430801b1156) (w 0x1eac00380770096 0x943e384c50162 0xaa004c015113e 0x153401e85b70b06))) (q (q (w 0xe74165829e8057 0x119446f8527026a 0x242c384869f021e 0x16c33a86730cf2) (w 0x170c2bb403b833e 0x1c242608461143e 0xf7c34d8699119a 0x16c0648399073a)) (q (w 0x17140a5403d8a92 0xcdc08786590596 0x1a8c33388cd026a 0xf417187110e16) (w 0x67c2a480b50152 0x1e24216802b116a 0x21f4262800902b2 0x227c01287c7117e)))) (q (q (q (w 0x22ac02688c7002a 0x12c02d88610036 0x1c28d80770572 0x17a004c0b10f56) (w 0x224445a842f047a 0x2e401d88dd072e 0x56409d84c511a2 0x2b413e8789020e)) (q (w 0x2c43d58009051e 0xae4003851b0bfa 0x22fc025805b00ee 0x227c01287c70192) (w 0x22ac02688c7002a 0x162003c8610036 0x256a003c0070c7a 0x392004c0ad06be))) (q (q (w 0x100a00dc007002a 0x1c26c801501ca 0xae01688a0804b 0xaa01dc0e510c5) (w 0x54122403d8c7a 0x2b2c048404b800e 0x1c01e804a80b3 0x394426403d802a)) (q (w 0xea025c007002a 0x1c1688007002a 0x17e16880068077 0x13c201dc03b1606) (w 0x1ee4522805980b2 0xe6c10280b100ef 0x21e364863680fb 0x1eec2fc807d106d))))) (q (q (q (q (w 0x17c429885b0902 0x51c01e803f0076 0xcea01dc0b9000e 0x20402e859d084a) (w 0x2c9c05d80110016 0x12c420181930c9a 0x18f43d187c10f06 0x2c44d783af08ca)) (q (w 0x33c0a380150736 0x190c01f88a50cf6 0xf447d86cd1266 0x190c44380070076) (w 0x174c57840118076 0x44025405d941a 0x12c324803a8097 0xea008c0111082))) (q (q (w 0x94008404b8c7a 0x6c23540118096 0x1c0c68010804b 0xf408a803a8023) (w 0xc9400e40118022 0x540728052803b 0xf40088007007e 0xa4422403b8c76)) (q (w 0x1c01f88a510b6 0x120400e87228053 0x13c41b8841088a 0xf400380150052) (w 0x24414c401d8022 0x1f143d384811596 0x1bc058888b0422 0x229442d88450172)))) (q (q (q (w 0xf401d801d00a6 0x760088007007e 0x10542408a4709e9 0x121c41e84b1098a) (w 0x150c02d80b911a2 0xa602788410736 0x364025c48100b1 0x540148b3d052a)) (q (w 0xf4008804f1082 0x2a643bc4029800e 0x120402587b702b2 0x210401480d902a6) (w 0x4400e804f106e 0x7601d8007007a 0x4400e835703b1 0x7415c8066803b))) (q (q (w 0xee3218029800e 0xa401d80970251 0x1a014c007007e 0x10d401dc01d05ae) (w 0x1314468401b8036 0x16c05880770192 0x2a641b740598736 0x120402c81530096)) (q (w 0xf400d803b10ae 0x4601480070022 0x1a00dc42b0015 0x460088643004a) (w 0x7400380b90281 0x1e62003c011002a 0x34003401182aa 0x564bc8038800f)))))))) (q (q (q (q (q (q (w 0x11200ec1230015 0x109c038402588f6 0x22f401b87a68053 0xe60518854806f) (w 0x1d2009c0070025 0x1c03f403b800e 0x340bd88c6807b 0x7bc463404b90c6)) (q (w 0x12e0258007001a 0x3453980611155 0x59a02cc0270096 0x12c02c805f800e) (w 0x3040ae805c8097 0x3402a4059800e 0xec43140558096 0x152030c05502f6))) (q (q (w 0xb5c0294067831e 0xac0308067007e 0x392029c04b00aa 0x12e02980550096) (w 0x12a029c0070195 0x18ec02540558c7a 0x133c264801c80c3 0x1c09b821a803b)) (q (w 0xafc0e2823480cf 0x184455406f8586 0x1d601d886080e3 0x1c203bc00d00aa) (w 0x3444f800d151e 0x12442cc800a80e3 0xa3c2168a490b6a 0x5f4079812f00e6)))) (q (q (q (w 0x19c02a886100d2 0x22ec27e829d0a9a 0x21403b8071009e 0x1c00680611156) (w 0x22c056804080c3 0x125c085810d10fe 0x13f42a680670eb6 0x172c14e808d003a)) (q (w 0x12f200ec0070b9e 0x7e3c4842d003e 0xff2011c0231595 0x1061a184c514fe) (w 0x23442b18397055d 0x19e06782090c66 0x1d6c00e80ed02c9 0x166404c808b0156))) (q (q (w 0xa7404684fd0b36 0x19c339401d800e 0x33c02d815f034e 0x7400f804f1176) (w 0x1f1c046863b1156 0x18f4430829d0082 0x22ec03087ab0a9a 0x1dc02d8071009e)) (q (w 0x8c003800d0096 0x18ec455804111e6 0x1eac02d804b0c7a 0x3403b807100c2) (w 0x1abc03c806e803b 0xb3a00fc2b90002 0x12e4308023800e 0x74006884b00aa))))) (q (q (q (q (w 0x2152013c027003b 0x15400e802706b2 0x32c00e4027800e 0xd6442d4061800e) (w 0x7401f8061009e 0x9e02a8027000e 0x1540138359106d 0x72013c007003a)) (q (w 0x7601380070916 0x3d4430805f11fd 0x2ca44314027801a 0x9c00383590c86) (w 0x1c1ac40278c76 0x17e003807a80ab 0x4da030c00701d9 0x1c0b14067800e))) (q (q (w 0x1c6003848a80df 0x292039c0070131 0x1c0a24077800e 0xce003803280f7) (w 0x77a03ec00701e5 0x1c0fa407f800e 0x21600381ac8103 0x2ca2048c0070429)) (q (w 0x1c0d94097800e 0x26e00382268133 0xa72050c0070431 0x1c03440a3800e) (w 0x29600380ea80d3 0xaea017c007005d 0x1c07340a9800e 0x1e003800e8163)))) (q (q (q (w 0x6da007c00d1155 0x2d62968ab904ba 0x156400e802f00b9 0x344558055024a) (w 0x34463402f804e 0x18f4017833100b2 0xd5c19881cc80b3 0x27202cc02f00b2)) (q (w 0x7409940198032 0x3940c1405d80b2 0x17431e801d0642 0x3403a405980b2) (w 0x176017833100b2 0x1a341aa86b51471 0x2141118173014a 0x7ec05b8069032a))) (q (q (w 0x1a7c3d5878905f2 0x19b4365815502b2 0x22442808131130e 0x150c0e5805b003a) (w 0xcc4006805910c2 0x1d6a03ac05d005e 0xb0c05f8083011e 0x20e26681430662)) (q (w 0x176418280170eb5 0x145c36d80430b9a 0x160c06d83ed00da 0x6541348365011a) (w 0x16c00e82f903f6 0x1a419885430396 0x5e266814300ee 0x184516806700bd)))))) (q (q (q (q (w 0xccc1b280ad0012 0x5c34c86650106 0x72c28d833100d2 0x1f1c4798963099a) (w 0x164430802700ea 0x74006889100ba 0x234a00bc02f0662 0x15c27b87cf08d2)) (q (w 0x4c01a84270612 0x5f405a859b0116 0x153405184fd00d2 0xcc445d85fb0256) (w 0x218402e801712c6 0x74006889100b2 0xe2009c02f0662 0xe00e80190006))) (q (q (w 0xee442a804f00a5 0x13c44f4017803a 0x5c01d80550033 0x5e02c80130006) (w 0xd642d803f0771 0x1e242c8842d1411 0x19cc3b4813b0c6e 0x131455288791266)) (q (w 0x1f1a01cc0cf0686 0x7440be803915ee 0x22ec21880b30a9a 0xc84307889f090a) (w 0x15400e82a3000a 0x7400b80350076 0xbc02c80130006 0xcc4006884a8007)))) (w 0x4e01380031082 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,15369420855),(2,139103321989175),(3,846774597219229829),(4,67102504229049476729512086),(5,14631420108),(6,121),(7,16644833376),(8,864776894657339423),(9,15369691318),(10,1139534415212568733),(12,9150548896857805217833),(13,119860794867857),(14,1876181),(15,6287809447624055307750392836988950),(17,1581239),(18,1139534415682789589),(20,15101280465),(21,136903559970902),(22,139104932773974),(24,1139536065151549495),(25,125350835830825),(27,1035896090862026780),(29,1581096),(30,1499176),(31,2040039),(32,391843406231609352),(34,1139534415682797783),(35,138553499058240),(36,136904298946775),(37,136351723749440),(38,1139547060267655288),(39,56630687752233),(40,9150598493086072537208),(41,2039848),(42,2040001),(47,12617924772),(49,8458074321168365905515481684746257),(50,15385147562957692182545),(52,12953559197),(55,16980091037),(56,2039991),(57,12953559214),(60,262470492037476332793527459884),(61,16980222109),(62,123708011421850),(63,2072749),(64,16980336797),(67,1400686561704263742),(68,1603340847884836949),(70,106115691282591),(71,9150598484286221033592),(72,16980287645),(73,963886880704634934),(75,139104932593728),(76,16980590749),(77,16979886237),(79,138555177050236),(80,2072763),(84,16980476061),(85,117112150016204),(88,16979959965),(93,16979968157),(94,3763523147339181645830),(98,1108012517094187048),(105,1396163717401862163),(111,86871888109601),(114,16980582614),(127,9298230995219213844621),(128,1121520017173307552),(130,16643792983),(132,1121518367436087502),(158,1013428127954116767),(159,136904298913999),(161,1013431975707664541),(210,881448370804924729788666847237),(211,153933574225937),(212,1139547060535492693),(223,1026915284114505769),(230,136352328237097),(255,32038969482772916761501702),(265,31133566412661804285370376),(267,767554863178799545422083964932),(290,136903559659584),(296,9076811516241478590662),(306,735403486688466248008510922790),(317,1071986468787331217),(337,116556286443604),(375,123159664631894),(376,1878034033922203674),(380,1333122118241820708),(392,125357211492452),(397,74961702814827057358561400),(418,1121519466946756692),(423,881516071277998935079553482793),(439,105563720646689),(457,125358017388676),(471,153935990145041),(484,15053020595190753755202),(494,139103523487844),(507,105565331103798),(513,138555176222816),(515,123158188236896),(529,1013428677172764817),(545,123153624596567),(546,1139528367697477686),(566,292764214899236872),(570,138555177050177),(594,16711868629),(606,869299194304913553),(622,126457864577158),(675,136352327729239),(683,16980402364),(709,136903627808964),(813,1823994134176776196),(814,1842008532686258180),(818,3383607),(822,247718872374042632),(837,14698610901),(847,3481897),(879,7674633752569565028492),(903,2924825),(912,108313439338637),(918,3481959),(997,287233222680611878381157646344),(1084,1860038328989499447),(1126,3416421),(1128,3468379737510031573000),(1133,2287643984012358369288),(1134,3468379744107101339665),(1137,139104060375253),(1153,14497276117),(1158,16980222140),(1201,136349911810133),(1209,3481929),(1214,138555109081153),(1216,11437445230550092947487),(1222,136904768684245),(1226,138551351017569),(1230,123155772080213),(1238,1333122667527872550),(1241,100066027806774),(1250,1013428677844263072),(1262,136904768757975),(1266,136352327770232),(1267,86871888273438),(1288,108202698242202934377373737),(1293,14905446628855839596585),(1301,8412674679793524146333),(1310,65893393982529255817584773),(1314,8301899612812734611484),(1316,123709957578897),(1332,107603142224867673168977988),(1337,16644571233),(1339,3837283092687319384072),(1351,15101255893),(1367,1121518367436087431),(1373,123709957603409),(1398,1013431975909269661),(1409,15033958525),(1415,123709957595281),(1417,391859900516810783),(1440,614080526102013752174391304312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676425 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x18f400bc055106d 0x1114049884d1096 0xe001801d0026 0xbc2009c403118d) (w 0x154448402781ee 0x15445d402f90a6 0x1c4448403590b6 0x76001801d001a)) (q (w 0x7400681a9118d 0x109400d401d8c7a 0x1c400e401b812a 0x34025401d8006) (w 0xc038801d0006 0x76539800e8007 0x3445580330075 0x14c00ec003003a))) (q (q (w 0xae177802a8067 0x743218097008d 0x7201cc01d00aa 0xe42034043894a) (w 0x1f2c0ca809a808f 0x11c456805b06fe 0xfc45280711082 0x10c44385ef003a)) (q (w 0xc01980391146 0x744ce83448067 0x19b2019c0390066 0x15401940398396) (w 0x7600e802b003a 0x116c072402b820a 0x18ec0158995003a 0xcc02a802a8067)))) (q (q (q (w 0xc1ee88b68057 0xac221801c8067 0xac007401d9606 0x1e92007c01d00aa) (w 0x1f0c0598003002a 0x16c547888908da 0x3445a80530396 0x3c0028859112e)) (q (w 0x3445a401d8006 0xc00e88af007e 0x26c51e81be803b 0x3403888b48057) (w 0xc45b801d1086 0x7422d8032803b 0x22d402a8310803b 0x76001801d001a))) (q (q (w 0x12403d813f0015 0x10e13282128067 0x1e24044870f075d 0x1440628a491176) (w 0x2ec2ab85cb0aea 0x1bc04c80a9121a 0x258c26c801300a6 0x14c0638a8f1122)) (q (w 0x1eac0598890808f 0x133400a80250097 0x14c023c0470f8e 0x73202bc4d90026) (w 0xce00282b90066 0x196c0ff80271435 0x684135839f014e 0x1cb417c89ad1422))))) (q (q (q (q (w 0x72c36386cb0d3e 0xa8c446879f1302 0x619c82b90002 0xfc02d8039006d) (w 0x2cc00784d90f56 0xcc0ad8a8f0002 0x3c26c801300ae 0x2a3c4f387bc8003)) (q (w 0x9cc02189ac804f 0x72c02d81750efe 0x2244151847f0202 0x11fc0224037899a) (w 0x9401b89630087 0xcc0008027099a 0x4c00e833900ae 0x600784d9001a))) (q (q (w 0x14000809710c1 0x3c26c800d0026 0x14c01e884a8003 0x204050802a800b) (w 0x9e001806f0162 0x12c03889b31079 0x13640098027151e 0x12a002c00f000a)) (q (w 0x133400a80250086 0x3c26c8013000a 0x227a000c00d0002 0x15240234005805a) (w 0x1364009804d10c2 0x56007853713ba 0x5442585490079 0x14000853713ba)))) (q (q (q (w 0x7400784d90026 0x1631e8001801a 0x2f2009ca8f001d 0x19e44b983bd07ea) (w 0x3c401c8a770392 0xdfc063805b0cda 0x4bc0358050802b 0x1a40be842d15da)) (q (w 0x5643c48963001e 0x1f1c0098891002a 0x7400288610076 0x23c5a04013801a) (w 0x2fc0048365011a 0x29da004c06902ee 0x241bf805b1576 0x1f2004c96302ee))) (q (q (w 0x50c047800b0206 0x2c3c3c44025899a 0x943d5815f004f 0x133409e88910012) (w 0x14430803b0026 0x26006801d001e 0x1ee2009c63d005d 0x7400980150c7a)) (q (w 0x2a009c055001a 0x54c1b789c50846 0x1540008a8f0026 0x24024847f00a6) (w 0x240c009400b801e 0x3c23f80530002 0x443dc40138012 0x154005801301be)))))) (q (q (q (q (q (w 0x29a42d9400b8012 0x84c3958269119a 0xde431e80351422 0xe5c20484dd0b16) (w 0x17a41288aaf0212 0x3c02985f7007e 0x2914059802e8023 0x40402d80110c7a)) (q (w 0x14c0058131099a 0x74007800900aa 0x2792004c001001a 0x2442580010046) (w 0x1c41fb400b801a 0x24000800b00aa 0x27942a4803a8013 0x34004801d0002))) (q (q (w 0x3c004853713ba 0x227c00282448003 0x212a000c001001a 0x25f4001803d0062) (w 0x116c007803b10c2 0x6fa002c00d0002 0x4bc003805f0472 0xd5c0e640078006)) (q (w 0x17740034009800a 0xc0be80691456 0x1eac02d8040800f 0x14000800f000e) (w 0x1f1c00488611096 0x1c7c1a7400b801a 0x2c4c43c85c50e02 0xd0c00588910862)))) (q (q (q (w 0x400e87c7098a 0x134463884b000a 0x34007800910c2 0x85c2c880868017) (w 0x18842ba857904f6 0x1e24057811d023e 0x1d7433981a701e2 0x212c06788bf10f2)) (q (w 0x13446385e90c1e 0x1c3d58001003a 0x3c004886100b6 0x692008c005001a) (w 0x7c32e85c50af2 0x19941e480d3057e 0x19cc0e488cd00ca 0x57c0d388db0cea))) (q (q (w 0x16c2a485e9019e 0x12c426184bf004e 0x21f445f801d0022 0x1c3d5804d118e) (w 0x3c00488610016 0x3400080051096 0x19403180788023 0x19d42e184370732)) (q (w 0x57c0d388dd11a2 0x742a48001019e 0x3fc36f401380b6 0xa3c25e80730b36) (w 0x560018177085a 0x543c486330025 0x1eac45d80110666 0x1422d80070032))))) (q (q (q (w 0x4425887d117e 0x2184005804d118e 0x16007800d0012 0x2c0bb845b0635) (w 0x14007800910c2 0x151a002c001001a 0x3400080050046 0x1112003c053000b)) (q (w 0x602004c0030062 0x133c20780210036 0x16a405583930e42 0x238c22984590b0a) (w 0x1fc01484f709da 0x1204048868b131a 0x3c00284750006 0x2404f400386ae))) (q (w 0x116c00780030c7a 0x216a001c0050002 0x5c01f804f00aa 0xc00380050002) (w 0x500e2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h36 h44 h59 h63 h64 h92 h110 h120 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u74 := (R u10 Z459 10)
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
  have good : Claims4 f s2676425 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4017,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1020 92),(R u101 Z1986 101),(R Z3050 u127 127)⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,Z1219,Z2261,Z3460⟩,⟨Z647,Z1500,Z2541,Z3707⟩,⟨(R Z824 u76 76),(R u36 Z1728 36),(R u120 Z2791 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R u120 Z2045 120),Z3183⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),Z2341,Z3514⟩,⟨Z700,Z1539,(R Z2616 u59 59),Z3776⟩,⟨Z899,Z1782,(R Z2858 u127 127),Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u12 Z515 12),Z4157,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1365 u28 28) u59 59),Z2395,Z3568⟩,⟨Z757,(R u63 Z1571 63),Z2656,Z3830⟩,⟨Z934,(R (R u36 Z1844 36) u44 44),(R u57 Z2925 57),Z3972⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4076,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u85 Z1168 85),(R (R Z2193 u44 44) u59 59),Z3331⟩,⟨Z555,(R u92 Z1438 92),Z2450,Z3651⟩,⟨(R u12 Z789 12),(R u92 Z1643 92),(R Z2697 u100 100),Z3875⟩,⟨Z972,(R u37 Z1911 37),(R u57 Z2947 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1033 92),(R u101 Z1996 101),(R u92 Z3098 92)⟩,⟨⟨Z344,Z4116,Z344,Z344⟩,(R u120 Z1224 120),(R (R Z2275 u76 76) u100 100),Z3475⟩,⟨Z656,Z1513,Z2567,Z3716⟩,⟨(R u21 (R u1 Z847 1) 21),Z1756,(R u120 Z2795 120),Z3915⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4041,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1081 21),Z2052,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4136,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R u121 Z1277 121),Z2348,Z3521⟩,⟨(R (R Z720 u74 74) u110 110),Z1543,Z2639,Z3784⟩,⟨Z904,Z1809,(R u120 Z2898 120),Z3955⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,(R u21 Z1131 21),Z2117,(R u64 Z3280 64)⟩,⟨(R u12 Z519 12),(R u92 Z1372 92),Z2412,Z3575⟩,⟨Z772,Z1584,(R u36 Z2663 36),Z3841⟩,⟨Z944,(R u37 (R Z1888 u5 5) 37),(R (R u57 Z2929 57) u59 59),Z3979⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,Z1182,Z2197,Z3341⟩,⟨(R Z562 u76 76),(R u92 (R Z1446 u76 76) 92),Z2468,Z3656⟩,⟨(R u12 Z796 12),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3885⟩,⟨Z982,(R u101 Z1934 101),(R u57 Z2951 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u101 Z2000 101),(R u57 Z3112 57)⟩,⟨⟨Z373,Z4121,Z373,Z373⟩,Z1229,(R u101 Z2317 101),Z3496⟩,⟨(R Z665 u69 69),Z1527,(R Z2588 u122 122),Z3724⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1760 u100 100),Z2806,Z3942⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1103 85),(R u57 Z2067 57),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4142,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R Z1310 u28 28),Z2382,Z3545⟩,⟨Z724,Z1547,Z2644,Z3792⟩,⟨Z922,(R Z1814 u100 100),(R u120 Z2908 120),Z3962⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4066,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1143 21),(R (R Z2164 u110 110) u122 122),Z3318⟩,⟨Z525,(R u92 Z1422 92),Z2421,Z3591⟩,⟨Z776,Z1596,Z2677,Z3861⟩,⟨Z956,(R u101 Z1894 101),(R u121 Z2938 121),Z3984⟩⟩,⟨⟨⟨Z293,Z4087,Z293,Z293⟩,Z1194,Z2218,Z3417⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1470,(R (R Z2484 u110 110) u128 128),Z3665⟩,⟨Z807,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3897⟩,⟨Z992,(R Z1957 u110 110),(R u57 Z2955 57),Z4004⟩⟩⟩,⟨⟨⟨⟨Z35,Z4031,Z35,Z35⟩,(R u85 Z1066 85),(R u36 Z2022 36),(R u121 Z3150 121)⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,(R u57 Z1245 57),Z2330,Z3508⟩,⟨(R Z670 u69 69),Z1533,(R Z2593 u122 122),Z3760⟩,⟨Z895,(R u36 Z1770 36),(R u120 Z2838 120),Z3946⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z4149,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,Z1341,Z2389,Z3551⟩,⟨Z751,(R u63 Z1560 63),Z2649,Z3820⟩,⟨Z927,(R (R u36 Z1839 36) u44 44),(R u57 Z2917 57),Z3966⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4071,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1157 85),(R (R (R Z2169 u74 74) u110 110) u122 122),Z3323⟩,⟨Z532,(R u92 Z1429 92),Z2435,Z3619⟩,⟨(R u12 Z782 12),(R u64 Z1615 64),(R u120 Z2684 120),Z3866⟩,⟨Z967,Z1905,(R u121 Z2942 121),Z3988⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4092,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1215 120),Z2222,Z3436⟩,⟨Z622,(R u85 Z1488 85),Z2488,Z3672⟩,⟨Z817,Z1712,Z2771,Z3902⟩,⟨(R Z1013 u28 28),(R u37 Z1961 37),(R u121 Z3029 121),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1026 92),(R u101 Z1987 101),Z3052⟩,⟨⟨Z335,Z4100,Z335,Z335⟩,(R u120 Z1221 120),(R (R Z2271 u76 76) u100 100),Z3465⟩,⟨Z648,Z1503,Z2562,Z3708⟩,⟨Z830,Z1729,(R u120 Z2792 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),Z2046,Z3193⟩,⟨⟨(R u65 Z450 65),Z4133,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2344,Z3515⟩,⟨Z711,Z1540,(R Z2618 u59 59),Z3780⟩,⟨Z901,Z1785,(R u120 Z2888 120),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4057,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u121 Z2106 121),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u12 Z516 12),Z4158,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R Z1366 u28 28) u59 59),(R u63 Z2399 63),Z3570⟩,⟨Z763,(R u63 Z1572 63),(R u36 Z2657 36),Z3833⟩,⟨Z936,(R u37 Z1874 37),(R u57 Z2926 57),Z3973⟩⟩,⟨⟨⟨Z261,Z4077,Z261,Z261⟩,(R u85 Z1170 85),(R (R Z2194 u44 44) u59 59),Z3335⟩,⟨Z556,(R u92 (R Z1441 u76 76) 92),(R u64 Z2455 64),Z3652⟩,⟨(R u12 Z790 12),(R u92 Z1644 92),Z2700,Z3880⟩,⟨Z979,(R u37 Z1913 37),(R u57 Z2948 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1035 92),(R u101 Z1997 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z346,Z4117,Z346,Z346⟩,(R u120 Z1226 120),(R u37 Z2278 37),Z3488⟩,⟨Z657,Z1514,Z2579,Z3718⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,Z2796,Z3916⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u21 Z1083 21),(R u120 Z2053 120),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z4138,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,Z1282,Z2349,Z3524⟩,⟨(R Z721 u110 110),Z1544,Z2641,Z3786⟩,⟨Z906,Z1810,(R u120 Z2901 120),Z3958⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4062,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1133 21),(R u10 Z2135 10),(R u64 Z3283 64)⟩,⟨(R u12 Z520 12),(R u92 Z1375 92),Z2413,Z3577⟩,⟨Z773,Z1585,(R u36 Z2667 36),Z3854⟩,⟨Z945,(R u101 Z1889 101),(R u121 Z2935 121),Z3981⟩⟩,⟨⟨⟨Z288,Z4084,Z288,Z288⟩,Z1187,Z2198,Z3384⟩,⟨(R u12 (R u10 Z566 10) 12),Z1447,Z2479,Z3658⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3886⟩,⟨Z983,(R u101 Z1937 101),(R u57 Z2952 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z378,Z4122,Z378,Z378⟩,Z1235,(R u101 Z2320 101),Z3500⟩,⟨(R Z666 u69 69),Z1529,(R Z2589 u122 122),Z3746⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1761 u100 100),(R u63 Z2823 63),Z3943⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1104 85),(R u57 Z2070 57),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z4143,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R u92 Z1315 92),Z2383,Z3546⟩,⟨Z747,Z1553,Z2645,Z3810⟩,⟨Z923,(R Z1815 u100 100),(R (R u120 Z2909 120) u128 128),Z3963⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4068,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u21 Z1144 21),(R (R (R Z2166 u74 74) u110 110) u122 122),Z3319⟩,⟨Z528,(R u92 Z1424 92),Z2426,Z3613⟩,⟨Z777,(R Z1601 u127 127),(R u120 Z2678 120),Z3862⟩,⟨Z957,(R u101 Z1895 101),(R u121 Z2939 121),Z3985⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1199,Z2219,Z3432⟩,⟨Z618,(R u85 Z1481 85),(R (R Z2485 u110 110) u128 128),Z3666⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3898⟩,⟨Z995,Z1958,(R u57 Z2956 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4032,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1068 85),(R u36 Z2024 36),(R Z3155 u127 127)⟩,⟨⟨Z405,Z4127,Z405,Z405⟩,(R u57 Z1248 57),Z2333,Z3509⟩,⟨Z671,Z1536,Z2594,Z3763⟩,⟨Z896,(R u36 Z1773 36),(R u120 Z2839 120),Z3947⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u121 Z2093 121),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u10 Z476 10),Z4151,(R u10 Z476 10),(R u10 Z476 10)⟩,Z1358,(R u63 Z2390 63),Z3559⟩,⟨Z752,(R u63 Z1562 63),(R u36 Z2650 36),Z3821⟩,⟨Z929,(R (R u36 Z1840 36) u44 44),(R u57 Z2918 57),Z3967⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4072,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u85 Z1159 85),Z2170,Z3325⟩,⟨Z550,(R u92 Z1431 92),(R u64 Z2443 64),Z3620⟩,⟨(R u12 Z783 12),(R Z1627 u28 28),(R u120 Z2686 120),Z3868⟩,⟨Z968,(R u37 Z1906 37),(R u121 Z2943 121),Z3991⟩⟩,⟨⟨⟨Z331,Z4093,Z331,Z331⟩,Z1216,Z2250,Z3437⟩,⟨(R Z640 u5 5),(R u85 Z1490 85),(R u57 Z2490 57),Z3689⟩,⟨Z818,(R u36 Z1723 36),(R Z2776 u56 56),Z3903⟩,⟨(R Z1014 u28 28),(R u37 Z1969 37),(R u121 Z3039 121),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4019,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1029 92),(R u101 Z1988 101),(R (R (R Z3076 u28 28) u44 44) u59 59)⟩,⟨⟨Z336,Z4114,Z336,Z336⟩,Z1222,(R (R Z2273 u76 76) u100 100),Z3467⟩,⟨Z651,Z1506,Z2563,Z3712⟩,⟨(R u21 (R u1 Z836 1) 21),Z1737,(R u120 Z2793 120),Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R u120 Z2047 120),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z455 u74 74),Z4134,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u121 Z1271 121),Z2345,Z3517⟩,⟨(R Z718 u74 74),Z1541,Z2630,Z3782⟩,⟨Z902,Z1791,(R u120 Z2889 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u121 Z2109 121),(R u64 Z3276 64)⟩,⟨⟨(R u12 Z517 12),Z4159,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1367 u59 59),(R u63 Z2401 63),Z3572⟩,⟨Z765,Z1580,(R u36 Z2661 36),Z3835⟩,⟨Z941,(R u37 Z1878 37),(R u57 Z2927 57),Z3974⟩⟩,⟨⟨⟨Z262,Z4081,Z262,Z262⟩,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨Z557,(R u92 (R Z1444 u76 76) 92),(R Z2457 u44 44),Z3653⟩,⟨(R u12 Z794 12),(R Z1656 u128 128),(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨Z980,Z1931,(R u57 Z2949 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u101 Z1998 101),Z3105⟩,⟨⟨(R Z349 u69 69),Z4118,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1227 120),(R u37 Z2285 37),Z3491⟩,⟨Z660,Z1517,Z2583,Z3721⟩,⟨(R u85 (R u65 Z862 65) 85),Z1758,Z2797,Z3940⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u120 Z2057 120),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u10 Z465 10),Z4139,(R u10 Z465 10),(R u10 Z465 10)⟩,Z1288,Z2353,Z3525⟩,⟨(R (R Z722 u74 74) u110 110),Z1545,Z2642,Z3789⟩,⟨Z908,Z1811,(R (R u120 Z2906 120) u128 128),Z3959⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4063,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u21 Z1140 21),(R Z2138 u44 44),(R u64 (R Z3290 u56 56) 64)⟩,⟨(R u12 Z521 12),Z1393,Z2415,Z3578⟩,⟨Z774,Z1587,(R u120 Z2674 120),Z3858⟩,⟨Z946,(R u101 Z1890 101),(R u121 Z2936 121),Z3982⟩⟩,⟨⟨⟨Z290,Z4085,Z290,Z290⟩,Z1188,Z2201,Z3388⟩,⟨(R u12 (R u10 Z567 10) 12),(R u21 Z1449 21),(R (R Z2482 u110 110) u128 128),Z3660⟩,⟨Z805,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3888⟩,⟨Z989,(R u101 Z1938 101),(R u57 Z2953 57),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z2011,(R u121 Z3137 121)⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,(R u57 Z1239 57),(R u101 Z2322 101),Z3501⟩,⟨(R Z668 u69 69),Z1530,(R Z2591 u122 122),Z3749⟩,⟨Z883,(R Z1762 u100 100),(R u63 Z2824 63),Z3944⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u57 Z2074 57),(R u63 Z3227 63)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4145,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u92 Z1325 92),(R u63 Z2385 63),Z3547⟩,⟨Z749,(R u63 Z1557 63),Z2646,Z3813⟩,⟨Z924,(R u36 Z1822 36),(R (R u120 Z2910 120) u128 128),Z3964⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4069,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1145 21),(R (R Z2167 u74 74) u122 122),Z3321⟩,⟨Z530,(R u92 Z1425 92),(R Z2429 u127 127),Z3616⟩,⟨(R u12 Z778 12),(R Z1605 u127 127),(R u120 Z2680 120),Z3863⟩,⟨Z959,(R u101 Z1898 101),(R u121 Z2940 121),Z3986⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4089,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1206 u56 56),Z2220,Z3433⟩,⟨Z619,(R u85 Z1482 85),(R Z2486 u128 128),Z3668⟩,⟨Z812,(R u101 (R u65 Z1703 65) 101),Z2753,Z3900⟩,⟨(R Z1010 u28 28),(R u37 Z1959 37),(R u121 Z3027 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4034,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1069 85),(R u36 Z2029 36),Z3158⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4128,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u57 Z1251 57),Z2335,Z3510⟩,⟨(R u10 Z683 10),Z1537,Z2610,Z3764⟩,⟨Z897,(R u36 Z1774 36),(R u120 Z2842 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u121 Z2096 121),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u10 Z484 10),Z4152,(R u10 Z484 10),(R u10 Z484 10)⟩,(R (R Z1363 u28 28) u59 59),(R u63 Z2392 63),Z3563⟩,⟨Z753,(R u63 Z1563 63),Z2651,Z3823⟩,⟨Z930,(R (R u36 Z1842 36) u44 44),(R u57 Z2923 57),Z3970⟩⟩,⟨⟨⟨Z173,Z4073,Z173,Z173⟩,(R u85 Z1166 85),Z2188,Z3327⟩,⟨Z551,(R u92 Z1433 92),Z2444,Z3635⟩,⟨(R u12 Z784 12),Z1635,Z2688,Z3873⟩,⟨Z969,(R u37 Z1907 37),(R u121 Z2944 121),Z3992⟩⟩,⟨⟨⟨Z332,Z4097,Z332,Z332⟩,(R u120 Z1217 120),Z2252,Z3439⟩,⟨(R Z643 u5 5),(R u85 Z1493 85),(R u121 Z2516 121),Z3692⟩,⟨Z819,(R u36 Z1724 36),(R Z2777 u56 56),Z3904⟩,⟨(R Z1015 u28 28),(R u37 Z1970 37),(R u121 Z3040 121),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1032 92),(R u101 Z1995 101),(R u92 Z3088 92)⟩,⟨⟨Z343,Z4115,Z343,Z343⟩,(R u120 Z1223 120),(R (R Z2274 u76 76) u100 100),Z3470⟩,⟨Z654,Z1507,Z2565,Z3715⟩,⟨(R u21 (R u1 Z842 1) 21),Z1755,(R u120 Z2794 120),Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u120 Z2051 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4135,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R u121 Z1274 121),Z2346,Z3519⟩,⟨(R (R Z719 u74 74) u110 110),Z1542,Z2636,Z3783⟩,⟨Z903,Z1808,(R u120 Z2897 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),Z2112,(R u64 Z3277 64)⟩,⟨⟨(R u12 Z518 12),Z4165,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u92 Z1369 92),Z2409,Z3574⟩,⟨Z771,Z1582,Z2662,Z3840⟩,⟨Z943,(R u37 Z1882 37),(R u57 Z2928 57),Z3978⟩⟩,⟨⟨⟨Z284,Z4082,Z284,Z284⟩,Z1180,(R Z2196 u59 59),Z3339⟩,⟨(R Z559 u76 76),(R u92 (R Z1445 u76 76) 92),Z2466,Z3654⟩,⟨(R u12 Z795 12),Z1659,(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨Z981,(R u101 Z1932 101),(R u57 Z2950 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1050 21),(R u101 Z1999 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z352 u69 69),Z4119,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1228 120),(R u101 Z2313 101),Z3495⟩,⟨Z663,Z1518,Z2586,Z3722⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1759 u100 100),Z2804,Z3941⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1102,Z2064,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4141,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u10 Z1305 10),Z2354,Z3528⟩,⟨(R (R Z723 u74 74) u110 110),Z1546,Z2643,Z3791⟩,⟨Z920,(R Z1813 u100 100),(R (R u120 Z2907 120) u128 128),Z3961⟩⟩,⟨⟨⟨Z153,Z4065,Z153,Z153⟩,(R u21 Z1141 21),Z2145,Z3317⟩,⟨(R u12 Z522 12),(R u92 Z1421 92),Z2417,Z3579⟩,⟨Z775,Z1591,Z2675,Z3859⟩,⟨Z954,(R u101 Z1891 101),(R u121 Z2937 121),Z3983⟩⟩,⟨⟨⟨Z291,Z4086,Z291,Z291⟩,Z1193,Z2217,Z3397⟩,⟨(R u12 (R u10 Z576 10) 12),(R u21 Z1452 21),(R Z2483 u110 110),Z3661⟩,⟨Z806,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3896⟩,⟨Z990,(R u101 Z1941 101),(R u57 Z2954 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4029,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u36 Z2016 36),(R u121 Z3138 121)⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,(R u57 Z1242 57),(R Z2325 u110 110),Z3505⟩,⟨(R Z669 u69 69),Z1532,(R Z2592 u122 122),Z3756⟩,⟨Z894,Z1765,(R Z2829 u56 56),Z3945⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z4146,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R (R Z1339 u74 74) u122 122),(R u63 Z2388 63),Z3550⟩,⟨Z750,Z1559,Z2647,Z3817⟩,⟨Z925,(R u36 Z1828 36),(R (R u120 Z2911 120) u128 128),Z3965⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4070,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u85 Z1156 85),(R (R (R Z2168 u74 74) u110 110) u122 122),Z3322⟩,⟨Z531,(R u92 Z1427 92),(R Z2434 u127 127),Z3618⟩,⟨Z781,Z1606,Z2682,Z3864⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z3987⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4090,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,Z2221,Z3434⟩,⟨Z621,(R u85 Z1487 85),(R (R Z2487 u110 110) u128 128),Z3670⟩,⟨Z813,(R u101 (R u65 Z1704 65) 101),Z2770,Z3901⟩,⟨(R Z1011 u28 28),(R u37 Z1960 37),(R u121 Z3028 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4035,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2035 u56 56),(R u64 Z3172 64)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1256,Z2340,Z3512⟩,⟨(R u10 Z684 10),Z1538,(R Z2615 u59 59),Z3775⟩,⟨Z898,(R u36 Z1775 36),Z2851,Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,(R (R Z1364 u28 28) u59 59),(R u63 Z2394 63),Z3564⟩,⟨Z754,(R u63 Z1566 63),(R u36 Z2655 36),Z3824⟩,⟨Z932,(R (R u36 Z1843 36) u44 44),(R u57 Z2924 57),Z3971⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4074,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u85 Z1167 85),(R (R Z2191 u44 44) u59 59),Z3328⟩,⟨Z554,(R u92 Z1435 92),(R u64 Z2449 64),Z3644⟩,⟨(R u12 Z788 12),(R u92 Z1637 92),(R u120 Z2691 120),Z3874⟩,⟨Z971,(R u37 Z1908 37),(R (R u121 Z2945 121) u122 122),Z3995⟩⟩,⟨⟨⟨Z333,Z4098,Z333,Z333⟩,(R u120 Z1218 120),Z2255,Z3445⟩,⟨Z645,Z1496,Z2537,Z3694⟩,⟨Z823,(R u36 Z1726 36),(R u120 Z2790 120),Z3907⟩,⟨(R u92 Z1017 92),(R u101 Z1985 101),(R u121 Z3041 121),Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
