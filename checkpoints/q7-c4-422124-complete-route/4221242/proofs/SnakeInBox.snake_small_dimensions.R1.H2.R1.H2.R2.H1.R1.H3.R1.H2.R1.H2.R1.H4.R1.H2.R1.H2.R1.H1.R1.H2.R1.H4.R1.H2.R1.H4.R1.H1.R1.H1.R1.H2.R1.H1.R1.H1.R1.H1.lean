import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2743184 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9076626847213796245654) (lf 202317387923504) (lf 126456051843126)) (node (lf 30238247673875) (lf 12953575607) (lf 2072827) (lf 30238247673875)) (node (lf 88521357631641) (lf 14027448519) (lf 3408169) (lf 88521357631641)) (node (lf 7449600047) (lf 15101321431) (lf 3539301) (lf 7449600047))) (node (node (lf 2617434119) (lf 12819341499) (lf 2023669) (lf 1753174)) (node (lf 118209782145171) (lf 141300197728433) (lf 9445872510601273245884) (lf 118209782145171)) (node (lf 3557138469) (lf 6510223377) (lf 3408183) (lf 3557138469)) (node (lf 4362477613) (lf 15101321377) (lf 3449251) (lf 4362477613))) (node (node (lf 4899151881) (lf 68723570810925) (lf 8389566517) (lf 4899151881)) (node (lf 87421711769747) (lf 56630687883271) (lf 141304224751809) (lf 87421711769747)) (node (lf 10847144912193109417990) (lf 16711950551) (lf 3375433) (lf 10847144912193109417990)) (node (lf 12550856883) (lf 131407277777063) (lf 86871619387416) (lf 12550856883))) (node (node (lf 1220629) (lf 139100905971869) (lf 2023639) (lf 1220629)) (node (lf 8191210140627843072142) (lf 181425459019852) (lf 3383707) (lf 8191210140627843072142)) (node (lf 4094042157) (lf 53332555816989) (lf 3490135) (lf 4094042157)) (node (lf 9002857884217955877012) (lf 8389500973) (lf 136349911810076) (lf 9002857884217955877012)))) (node (node (node (lf 872488965) (lf 136901614297269) (lf 958515) (lf 1572928)) (node (lf 30238247673863) (lf 12819325111) (lf 2072701) (lf 30238247673863)) (node (lf 106113677910169) (lf 16040845519) (lf 3522857) (lf 106113677910169)) (node (lf 12819226791) (lf 14967038111) (lf 3285391) (lf 12819226791))) (node (node (lf 11208351879) (lf 1548349) (lf 2056439) (lf 2064508)) (node (lf 1253401) (lf 9445602264933595480224) (lf 1153058960071049406) (lf 1253401)) (node (lf 303109) (lf 6107619411) (lf 3277119) (lf 303109)) (node (lf 106114751783057) (lf 1603345246266867780) (lf 3391869) (lf 106114751783057))) (node (node (lf 112710479126669) (lf 139101174472891) (lf 16980549813) (lf 112710479126669)) (node (lf 51129505521685) (lf 127008023060679) (lf 3187075) (lf 51129505521685)) (node (lf 126455515504774) (lf 16711950489) (lf 3490121) (lf 126455515504774)) (node (lf 29140480991253) (lf 131407143297191) (lf 1245208) (lf 29140480991253))) (node (node (lf 15944596496389) (lf 1564735) (lf 2039929) (lf 15944596496389)) (node (lf 35736342749209) (lf 14631420108) (lf 3424537) (lf 35736342749209)) (node (lf 15906250925) (lf 12839492372788972978204) (lf 3318163) (lf 15906250925)) (node (lf 11437260579116744491030) (lf 7449927759) (lf 109961766567966) (lf 11437260579116744491030)))) (node (node (node (lf 2483134469) (lf 106115288703129) (lf 974899) (lf 136352327729216)) (node (lf 47832446984211) (lf 12819226783) (lf 14020088513050138345532) (lf 47832446984211)) (node (lf 106113677893785) (lf 53331750412361) (lf 3326251) (lf 106113677893785)) (node (lf 16040452239) (lf 53332690051153) (lf 3408241) (lf 16040452239))) (node (node (lf 1677795335) (lf 68723570860085) (lf 2056371) (lf 136354475212896)) (node (lf 1261021641035644936) (lf 4899512325) (lf 1126035162746568894) (lf 1261021641035644936)) (node (lf 1368103) (lf 12618104422856248672326) (lf 3473729) (lf 1368103)) (node (lf 3691421747) (lf 1603345246266621988) (lf 3539325) (lf 3691421747))) (node (node (lf 6493974569610265067656) (lf 106115557138605) (lf 7986798679) (lf 6493974569610265067656)) (node (lf 121506840682645) (lf 44535120453701) (lf 3293443) (lf 121506840682645)) (node (lf 162730271342600) (lf 6376104027) (lf 3244363) (lf 162730271342600)) (node (lf 11363716799950764785684) (lf 9076870068535266164902) (lf 138548666662936) (lf 11363716799950764785684))) (node (node (lf 10182836931262867980292) (lf 35738356211743) (lf 991348) (lf 10182836931262867980292)) (node (lf 18143888220177) (lf 7315497029) (lf 3277083) (lf 18143888220177)) (node (lf 15906349229) (lf 1008927827197264028) (lf 3473761) (lf 15906349229)) (node (lf 11437512784544503480342) (lf 16040911023) (lf 109963242962996) (lf 11437512784544503480342)))) (node (node (node (lf 11074117765) (lf 864792845495992472) (lf 811091) (lf 123158724870216)) (node (lf 87421443301511) (lf 1441187619047702560) (lf 9445872513900345131196) (lf 87421443301511)) (node (lf 123708011454617) (lf 6510223437) (lf 3473717) (lf 123708011454617)) (node (lf 401455) (lf 1585320401457348640) (lf 3506545) (lf 401455))) (node (node (lf 4899020805) (lf 35738221912093) (lf 8389599349) (lf 4899020805)) (node (lf 10805780631) (lf 56630151028807) (lf 17249018081) (lf 10805780631)) (node (lf 6912663591) (lf 12618104422856248573974) (lf 3178821) (lf 6912663591)) (node (lf 3691405331) (lf 13208400242012121219110) (lf 117657408552976) (lf 3691405331))) (node (node (lf 1543675923) (lf 139101174472877) (lf 16712130791) (lf 1543675923)) (node (lf 34636696870935) (lf 1477224663142154248) (lf 3416479) (lf 34636696870935)) (node (lf 1433773) (lf 14967087323) (lf 3244369) (lf 1433773)) (node (lf 6936804533563976614036) (lf 1941613) (lf 109961632350236) (lf 6936804533563976614036))) (node (node (lf 99516071190661) (lf 106115691405471) (lf 9445854497302812360888) (lf 99516071190661)) (node (lf 53330676293661) (lf 6376005711) (lf 3490079) (lf 53330676293661)) (node (lf 4228259887) (lf 53332690001999) (lf 3375461) (lf 4228259887)) (node (lf 105015642742935) (lf 7315529777) (lf 105565330604086) (lf 105015642742935))))) (node (node (node (node (lf 1106053) (lf 9076653869361651826838) (lf 974965) (lf 136351656640566)) (node (lf 47830433718291) (lf 106115691307167) (lf 16980598971) (lf 47830433718291)) (node (lf 88521357631633) (lf 14966972615) (lf 3424553) (lf 88521357631633)) (node (lf 11879702695) (lf 15101321375) (lf 3359079) (lf 11879702695))) (node (node (lf 4764917767) (lf 12685107379) (lf 2056437) (lf 1835104)) (node (lf 118209782210711) (lf 7121298999747529801888) (lf 17249034431) (lf 118209782210711)) (node (lf 368677) (lf 101553310987325458780586000) (lf 3473719) (lf 368677)) (node (lf 532529) (lf 15101304993) (lf 3187075) (lf 532529))) (node (node (lf 84122371432583) (lf 68723570810909) (lf 958517) (lf 84122371432583)) (node (lf 102815008792731) (lf 12027736546106405347334) (lf 141304224555201) (lf 102815008792731)) (node (lf 127005875364007) (lf 16711868617) (lf 3408201) (lf 127005875364007)) (node (lf 12282388627) (lf 135805324288167) (lf 100065759117336) (lf 12282388627))) (node (node (lf 15944596496403) (lf 139100905906333) (lf 2023607) (lf 15944596496403)) (node (lf 1318945) (lf 1695949) (lf 3277077) (lf 1318945)) (node (lf 7315267629) (lf 68725987057741) (lf 3539287) (lf 7315267629)) (node (lf 9002857885867424645268) (lf 8389501005) (lf 138548935098396) (lf 9002857885867424645268)))) (node (node (node (lf 1409359877) (lf 106115288719513) (lf 1007735) (lf 117660629778496)) (node (lf 47830433718279) (lf 12819325087) (lf 14020088513050675347548) (lf 47830433718279)) (node (lf 106113677910161) (lf 16040714383) (lf 3244331) (lf 106113677910161)) (node (lf 11745419407) (lf 14966972575) (lf 3309935) (lf 11745419407))) (node (node (lf 11208417415) (lf 35738222026781) (lf 2023651) (lf 126458199326806)) (node (lf 18143619768341) (lf 9445602264933327044768) (lf 1153058960070918334) (lf 18143619768341)) (node (lf 3557138469) (lf 5839151123) (lf 3375425) (lf 3557138469)) (node (lf 106114751766673) (lf 1603345246266867748) (lf 3416479) (lf 106114751766673))) (node (node (lf 918828892453707908) (lf 103916399665309) (lf 8121147495) (lf 918828892453707908)) (node (lf 51131384569877) (lf 127007083520135) (lf 3227907) (lf 51131384569877)) (node (lf 2617548809) (lf 16711753881) (lf 3539273) (lf 2617548809)) (node (lf 33538661720085) (lf 9076870068535266394310) (lf 117657945423896) (lf 33538661720085))) (node (node (lf 29139004497941) (lf 35738356244535) (lf 8121139316) (lf 29139004497941)) (node (lf 53328528793625) (lf 5436448837) (lf 3473689) (lf 53328528793625)) (node (lf 12684992677) (lf 139103053766813) (lf 3375457) (lf 12684992677)) (node (lf 11437512784544503578662) (lf 7449927727) (lf 1294366) (lf 11437512784544503578662)))) (node (node (node (lf 4630683653) (lf 136902151184565) (lf 1007715) (lf 138551351017536)) (node (lf 47832447049751) (lf 1581121) (lf 114852565098911132447113276) (lf 47832447049751)) (node (lf 106113677893777) (lf 5436465225) (lf 3375413) (lf 106113677893777)) (node (lf 8781505959783715618958) (lf 53332690051105) (lf 3441009) (lf 8781505959783715618958))) (node (node (lf 4899020807) (lf 35738221977645) (lf 1859763) (lf 138553498501216)) (node (lf 1261025489527685128) (lf 1459208065542299652) (lf 17249050873) (lf 1261025489527685128)) (node (lf 3691372583) (lf 12617996332616565440534) (lf 3506497) (lf 3691372583)) (node (lf 3959857203) (lf 1892455) (lf 3383707) (lf 3959857203))) (node (node (lf 7674566190327676371080) (lf 106115557138589) (lf 7986798647) (lf 7674566190327676371080)) (node (lf 6936696433977169445004) (lf 44535120453641) (lf 3318163) (lf 6936696433977169445004)) (node (lf 162730942447624) (lf 6241869907) (lf 3260747) (lf 162730942447624)) (node (lf 11363716796102272647188) (lf 9076870067985174806694) (lf 86871887822876) (lf 11363716796102272647188))) (node (node (lf 99516071190675) (lf 35738356146207) (lf 17249018101) (lf 99516071190675)) (node (lf 35736342732825) (lf 15906611405) (lf 3391773) (lf 35736342732825)) (node (lf 15906218125) (lf 1826911) (lf 3490145) (lf 15906218125)) (node (lf 105015777091751) (lf 16040714415) (lf 1474612) (lf 105015777091751)))) (node (node (node (lf 11074183301) (lf 4228358203) (lf 811059) (lf 126457259802696)) (node (lf 100615985504407) (lf 1441187619047604256) (lf 9445872513900345000124) (lf 100615985504407)) (node (lf 123708011454609) (lf 6510223433) (lf 3506485) (lf 123708011454609)) (node (lf 4362477615) (lf 12986944728738600452128) (lf 3539313) (lf 4362477615))) (node (node (lf 1677860873) (lf 68723839311917) (lf 991349) (lf 1677860873)) (node (lf 10805780629) (lf 56630687899719) (lf 17249018049) (lf 10805780629)) (node (lf 30239724199943) (lf 14967038151) (lf 3227975) (lf 30239724199943)) (node (lf 12282405043) (lf 13208400238163494748198) (lf 126453501706256) (lf 12282405043))) (node (node (lf 1812111379) (lf 139101174472861) (lf 16712130775) (lf 1812111379)) (node (lf 86441664369572614550798358) (lf 1477224663142137864) (lf 3449251) (lf 86441664369572614550798358)) (node (lf 1532077) (lf 14832853147) (lf 3359063) (lf 1532077)) (node (lf 9002857885867424759972) (lf 1024109) (lf 1277980) (lf 9002857885867424759972))) (node (node (lf 99516339626117) (lf 12953575611) (lf 2056315) (lf 99516339626117)) (node (lf 53328528744465) (lf 7449747535) (lf 3227943) (lf 53328528744465)) (node (lf 7449485359) (lf 53332690001951) (lf 3391845) (lf 7449485359)) (node (lf 7010591510958326464662) (lf 202317522370640) (lf 109963377180726) (lf 7010591510958326464662))))) (node (node (node (node (lf 1204357) (lf 9076653868811560468630) (lf 1007733) (lf 138550679928886)) (node (lf 30238650343447) (lf 12953575599) (lf 2056411) (lf 30238650343447)) (node (lf 106113677910173) (lf 16040714439) (lf 3457321) (lf 106113677910173)) (node (lf 12819243183) (lf 14967070879) (lf 3457383) (lf 12819243183))) (node (node (lf 4765048839) (lf 16845873339) (lf 2007267) (lf 1884262)) (node (lf 118209782145159) (lf 9445602264933595545776) (lf 17248936127) (lf 118209782145159)) (node (lf 3557072901) (lf 114912858284177) (lf 3506487) (lf 3557072901)) (node (lf 401425) (lf 843875) (lf 3219847) (lf 401425))) (node (node (lf 84122371432581) (lf 106115557187765) (lf 16980582645) (lf 84122371432581)) (node (lf 120407194837147) (lf 12027736550504854511622) (lf 141303956119745) (lf 120407194837147)) (node (lf 127005875298439) (lf 16711868569) (lf 3424585) (lf 127005875298439)) (node (lf 1482805) (lf 128108608413863) (lf 105563317338136) (lf 1482805))) (node (node (lf 29138736029715) (lf 9298023808194401632412) (lf 16577781943) (lf 29138736029715)) (node (lf 18144022470681) (lf 1794253) (lf 3375385) (lf 18144022470681)) (node (lf 11879686309) (lf 53332555702301) (lf 3277149) (lf 11879686309)) (node (lf 1499191) (lf 15906472108) (lf 100066161770526) (lf 1499191)))) (node (node (node (lf 2483101701) (lf 136902151184567) (lf 974947) (lf 123158187999296)) (node (lf 47832447000599) (lf 12819292335) (lf 14020088513050675347516) (lf 47832447000599)) (node (lf 123708011454623) (lf 8781650092566125265038) (lf 3260715) (lf 123708011454623)) (node (lf 16040452263) (lf 8265145767599913156766) (lf 3342703) (lf 16040452263))) (node (node (lf 13356032135) (lf 68723839311931) (lf 2023603) (lf 136353804124246)) (node (lf 10330320810210796666888) (lf 9445602263833815416992) (lf 1153058959534047422) (lf 10330320810210796666888)) (node (lf 3557072901) (lf 1761367) (lf 3408193) (lf 3557072901)) (node (lf 97318457409680) (lf 1603345245595533348) (lf 3441021) (lf 97318457409680))) (node (node (lf 96217938927759) (lf 139100906021045) (lf 8121147479) (lf 96217938927759)) (node (lf 85837127663781805736280084) (lf 963883583378350214) (lf 3252619) (lf 85837127663781805736280084)) (node (lf 3288653833) (lf 123159665246360) (lf 3162443) (lf 3288653833)) (node (lf 11363464594523139899412) (lf 9076870068535266394278) (lf 123155503644696) (lf 11363464594523139899412))) (node (node (lf 29138736029701) (lf 35738356244511) (lf 8121139316) (lf 29138736029701)) (node (lf 53328528793617) (lf 6241787981) (lf 3490073) (lf 53328528793617)) (node (lf 11611185293) (lf 139103322218653) (lf 3408225) (lf 11611185293)) (node (lf 11437512784544503578646) (lf 1648378493358686254) (lf 136350046027806) (lf 11437512784544503578646)))) (node (node (node (lf 10000343173) (lf 136901614280857) (lf 1007699) (lf 1638472)) (node (lf 47832446984199) (lf 35738356260897) (lf 14020088509751603462204) (lf 47832446984199)) (node (lf 123708011454621) (lf 6510223439) (lf 3391797) (lf 123708011454621)) (node (lf 1450033) (lf 1585320401457348688) (lf 3457393) (lf 1450033))) (node (node (lf 1677795333) (lf 35738221977629) (lf 1728691) (lf 138553901154406)) (node (lf 1261025489527668744) (lf 1630279) (lf 17249050849) (lf 1261025489527668744)) (node (lf 6912598055) (lf 12618104422856248672278) (lf 3522881) (lf 6912598055)) (node (lf 3557187603) (lf 61029808136231) (lf 109960827043856) (lf 3557187603))) (node (node (lf 7674638247921714299016) (lf 139101174472885) (lf 7986667575) (lf 7674638247921714299016)) (node (lf 8117414157133615939732) (lf 1477224663142154308) (lf 3326211) (lf 8117414157133615939732)) (node (lf 162730942431240) (lf 8255152219) (lf 3293515) (lf 162730942431240)) (node (lf 93091568025196665124454420) (lf 136904835915977) (lf 100066027552796) (lf 93091568025196665124454420))) (node (node (lf 99516339626131) (lf 11732412989545260630046) (lf 17249018089) (lf 99516339626131)) (node (lf 53328528777241) (lf 15906480269) (lf 3490077) (lf 53328528777241)) (node (lf 1433647) (lf 53332690034775) (lf 3514795) (lf 1433647)) (node (lf 105015642841255) (lf 131407076245678) (lf 123157382692916) (lf 105015642841255)))) (node (node (node (lf 2617319431) (lf 4228341787) (lf 679987) (lf 136352864600136)) (node (lf 100615582834823) (lf 1441187618913386528) (lf 9445872513899808129212) (lf 100615582834823)) (node (lf 8264866511433774596240) (lf 53331750363153) (lf 3522869) (lf 8264866511433774596240)) (node (lf 4362477613) (lf 1585320401457250336) (lf 3391859) (lf 4362477613))) (node (node (lf 40133852274697) (lf 68723839311901) (lf 8121131061) (lf 40133852274697)) (node (lf 6789122479188201341064) (lf 47833655336967) (lf 17248821441) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 14967038103) (lf 3293511) (lf 56628540203047)) (node (lf 12550840499) (lf 13208400242012120989734) (lf 136349106503696) (lf 12550840499))) (node (node (lf 10134659219) (lf 103915996946589) (lf 16712130743) (lf 10134659219)) (node (lf 122606352326807) (lf 14027399367) (lf 3514795) (lf 122606352326807)) (node (lf 1532079) (lf 1810525) (lf 3408215) (lf 1532079)) (node (lf 9002857885867424759956) (lf 893005) (lf 117658213859356) (lf 9002857885867424759956))) (node (node (lf 702645114753925252) (lf 106115691372719) (lf 8389615707) (lf 702645114753925252)) (node (lf 53330676293657) (lf 6375989319) (lf 3309863) (lf 53330676293657)) (node (lf 4228243495) (lf 53332689936415) (lf 3424613) (lf 4228243495)) (node (lf 9076653869361651925158) (lf 202317522370608) (lf 1490998) (lf 9076653869361651925158))))) (node (node (node (node (lf 9798992004) (lf 106115288719541) (lf 958547) (lf 109964048269376)) (node (lf 47830836387863) (lf 12953575583) (lf 2056379) (lf 47830836387863)) (node (lf 88521357598865) (lf 13893165199) (lf 3506473) (lf 88521357598865)) (node (lf 16040468655) (lf 14967038159) (lf 3539303) (lf 16040468655))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 2007219) (lf 2031736)) (node (lf 7895918115861830975622) (lf 9445602264933595545760) (lf 1153058960071049438) (lf 7895918115861830975622)) (node (lf 434213) (lf 1008921229322191048) (lf 3522871) (lf 434213)) (node (lf 4362477585) (lf 7315431461) (lf 3375485) (lf 4362477585))) (node (node (lf 86321394720901) (lf 106115557187741) (lf 16712114357) (lf 86321394720901)) (node (lf 981886983952621714) (lf 127007486189767) (lf 3162371) (lf 981886983952621714)) (node (lf 100067236438150) (lf 16711950537) (lf 3457353) (lf 100067236438150)) (node (lf 33538661834773) (lf 127008828350631) (lf 109961363914776) (lf 33538661834773))) (node (node (lf 29139004465171) (lf 9298010295745849426076) (lf 16577650871) (lf 29139004465171)) (node (lf 53328528793629) (lf 1794255) (lf 3408153) (lf 53328528793629)) (node (lf 12685025453) (lf 68725987057693) (lf 3211615) (lf 12685025453)) (node (lf 34638307581975) (lf 1957999) (lf 105563719991326) (lf 34638307581975)))) (node (node (node (lf 4630585349) (lf 136901614297241) (lf 974931) (lf 126456722931776)) (node (lf 47830836371475) (lf 12819292319) (lf 14020088513050675216444) (lf 47830836371475)) (node (lf 88521223381137) (lf 1712209) (lf 3309867) (lf 88521223381137)) (node (lf 16040583343) (lf 1843297) (lf 3375473) (lf 16040583343))) (node (node (lf 1122313) (lf 33539064504349) (lf 2056419) (lf 138552827412566)) (node (lf 1261025489527685140) (lf 5167980613) (lf 1153056760510791870) (lf 1261025489527685140)) (node (lf 11544076420) (lf 52232641372183) (lf 3440961) (lf 11544076420)) (node (lf 1466419) (lf 13134604257418180853796) (lf 3473789) (lf 1466419))) (node (node (lf 113810124972175) (lf 139100906021021) (lf 8121147447) (lf 113810124972175)) (node (lf 85837127663781805736230924) (lf 1646665) (lf 3260675) (lf 85837127663781805736230924)) (node (lf 162730942447652) (lf 1794139) (lf 3195211) (lf 162730942447652)) (node (lf 11363716799950764785700) (lf 8781695141208057757862) (lf 126454038577176) (lf 11363716799950764785700))) (node (node (lf 29139004465157) (lf 35738356211759) (lf 8121139316) (lf 29139004465157)) (node (lf 53330676293663) (lf 7315529805) (lf 3522841) (lf 53330676293663)) (node (lf 15906218149) (lf 139103053652125) (lf 3440993) (lf 15906218149)) (node (lf 11437512780695877238806) (lf 16040911055) (lf 138549069316126) (lf 11437512780695877238806)))) (node (node (node (lf 11074084997) (lf 136902151184537) (lf 1007667) (lf 117661166649416)) (node (lf 100615582834835) (lf 1441187619047702576) (lf 9445872513900345131228) (lf 100615582834835)) (node (lf 106113677861009) (lf 5436448841) (lf 3424565) (lf 106113677861009)) (node (lf 4362477615) (lf 12986944728738600452128) (lf 3482023) (lf 4362477615))) (node (node (lf 40133852209157) (lf 68723839311925) (lf 9224480056518695862450) (lf 138555109113976)) (node (lf 10268893333) (lf 47834058006599) (lf 17249050817) (lf 10268893333)) (node (lf 3691307015) (lf 12618104419007622332438) (lf 3547567) (lf 3691307015)) (node (lf 3959873587) (lf 13208400242012121219142) (lf 1179664) (lf 3959873587))) (node (node (lf 7674638256168252850312) (lf 106115557073053) (lf 2040055) (lf 7674638256168252850312)) (node (lf 8117414157133615890572) (lf 1477220814650114056) (lf 3350935) (lf 8117414157133615890572)) (node (lf 163831125229612) (lf 8255135771) (lf 3342667) (lf 163831125229612)) (node (lf 11363716799950764670996) (lf 15638249672) (lf 105563585773596) (lf 11363716799950764670996))) (node (node (lf 99516339658901) (lf 106115691405495) (lf 17249018041) (lf 99516339658901)) (node (lf 53328528777233) (lf 5436465223) (lf 3522845) (lf 53328528777233)) (node (lf 3288719399) (lf 53332690034719) (lf 3539297) (lf 3288719399)) (node (lf 100617327796375) (lf 7449976881) (lf 136351522422836) (lf 100617327796375)))) (node (node (node (lf 4764803079) (lf 8254873627) (lf 111830139851395718072385586) (lf 138551887888456)) (node (lf 118209782161559) (lf 106115691421873) (lf 9335178535360133824700) (lf 118209782161559)) (node (lf 1351717) (lf 5436416017) (lf 3359031) (lf 1351717)) (node (lf 401453) (lf 1585320401323032608) (lf 3252619) (lf 401453))) (node (node (lf 4899086345) (lf 33538661785629) (lf 1024117) (lf 4899086345)) (node (lf 10404369013426501148690) (lf 56630687948871) (lf 141304224751841) (lf 10404369013426501148690)) (node (lf 56628540137479) (lf 9076798001593970114710) (lf 3342663) (lf 56628540137479)) (node (lf 12148170899) (lf 131407277777095) (lf 138548129792016) (lf 12148170899))) (node (node (lf 14161191059) (lf 139100905971885) (lf 2023655) (lf 14161191059)) (node (lf 87421577519247) (lf 13490512009) (lf 3547567) (lf 87421577519247)) (node (lf 12483674284) (lf 68725987057755) (lf 3473751) (lf 12483674284)) (node (lf 9002839869819446395028) (lf 8389501005) (lf 126454307012636) (lf 9002839869819446395028))) (node (node (lf 1237015) (lf 106115691372703) (lf 8389615675) (lf 1237015)) (node (lf 53330676293649) (lf 7449862223) (lf 3375401) (lf 53330676293649)) (node (lf 7449468967) (lf 12913153249393756454942) (lf 3457381) (lf 7449468967)) (node (lf 9076653869361651925142) (lf 202317522141232) (lf 117659958689846) (lf 9076653869361651925142))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8231cc2bb0661 0xe7c1cc831906ea 0x7ec21682028c77 0x13a42d0856e83f7) (w 0x76421381e28407 0x18f60dd81fe83b3 0x9ee13d828502bd 0x16442bdc5ab0af5)) (q (w 0xce420783328c7f 0x1394270855b0667 0x1284211849c8673 0x12761bd8332881f) (w 0x1286129821103b9 0x1504320c5b30ab5 0x19162d9851e8c87 0x2bc0f6864789ca))) (q (q (w 0x16ac2d446498362 0x122c326c56d0c97 0x1392328c3990c9f 0xcd2329c3350c82) (w 0x7b232ac411083a 0x125a32bc0930362 0x1e400346598902 0x192c2c8465b80e6)) (q (w 0x197e03581d08cbb 0x198620e8407046a 0x196224ec0870939 0x183232cc4450966) (w 0x184a331c4c1097e 0x198e3318633098a 0x9e613c828302bd 0x1852141c3a5076d)))) (q (q (q (w 0x199e31386658696 0x16ac27946698b92 0x12dc24d44f38ada 0x16ac296466b8902) (w 0x12ec25986128cdb 0x19c6240849a8cdf 0x19ce12a84490cd5 0x145a33ac5b30ad5)) (q (w 0xa1c25545178b42 0x12dc30846778712 0x157a308c66f0c6e 0x7ea31bc5850b2e) (w 0xa3c0ff4679851e 0x19d42ad467b88c6 0x15ca33ec3310ceb 0x1a06299867f8aea))) (q (q (w 0x19b428a4683873a 0xd5c10f80be8d0b 0xd5e33d85f8843f 0x19c2343c4810931) (w 0x16cc2d34689896a 0x1a36322852a8d17 0x127a347c51f03d5 0x732348c35d07b2)) (q (w 0x163a0e6c1d70812 0x13d20ebc5830b66 0x111431344f589ba 0x1a5622485f28d27) (w 0x155231fc63f0801 0x55c170850f0ad2 0x11b621d846c8d2f 0x1a6608482870555))))) (q (q (q (q (w 0x14460ab84d70a21 0x57a34dc46303fd 0x9a414d44838906 0x1a7e03b85f28d3b) (w 0x5940af46a18bb6 0x1a962d585148d47 0x57a353c5750a35 0x1a1414e46a98512)) (q (w 0x115c25984788d57 0x188c08c86088d5b 0x1ac61ec840e8d5f 0x15e4359c5b30b05) (w 0x1ade28781568d6b 0xab235cc367019d 0xa6235dc11104b6 0x145c2d646bd8d1a))) (q (q (w 0xd9c121848f03a2 0x73228bc44100d6 0x1aae09381a30d56 0x68c14e46bf846a) (w 0x1b0e07b839a8d83 0x1b1626c852d0d81 0x1b1e2e482150be5 0x1822362c6c50b51)) (q (w 0x19b42d446c98976 0x14542d585008cdb 0x68c0e7814f0d97 0xf6c24646cd824e) (w 0x140c2d0852e8d9f 0x15162d085448da3 0xe74369c2d90ade 0x1b5e0c481468dab)))) (q (q (q (w 0x1b6e25786d983e6 0x132a36ec481094d 0x1b7e000850b0b3e 0x140a370c25f02bd) (w 0x164e2c986e38b42 0xe52370c24d0dc1 0x128c0ff464f8c9e 0x123a21bc1c3086e)) (q (w 0x123a251c4d90b52 0x1b9e1cf86e58c9a 0x77a374c4130755 0x6c40f546eb8376) (w 0x93c131815e8ddb 0x135626b84d4849f 0xe6226bc075000d 0x15d42b046ef8ada))) (q (q (w 0x53a379c5250de3 0x7040af46f5824e 0x1be6326839e8def 0xa6233ec67d0731) (w 0xc6c1cf46fb8d0a 0x1b9637283988dfb 0x127437fc6750731 0xc0c36d470181d6)) (q (w 0xcec25346db859a 0x12ba381c4790846 0x1c0c36c833b8676 0x1b6a382c02d0c42) (w 0x11e4382832d005a 0xdcc36b84ae8db7 0x149426e85610666 0x23422a813103e2)))))) (q (q (q (q (q (w 0x176c08180568daf 0xe6401d83670b6e 0x3f40c581830166 0x17cc1098609028e) (w 0x15ac29281ef0362 0x158427084dd09ca 0x12bc1b983330ab6 0x115404686d704d2)) (q (w 0x1b5e23c81310bfa 0x14bc26d85030de9 0x3f40d18237053a 0x83410486090be6) (w 0x1b6c16f82dd0dae 0xb409882b508f2 0x11641e283c90e0a 0x1bb4379833285bb))) (q (q (w 0xa3c2fe8455011a 0x12a42f9837304d2 0xb742118447094e 0xf243828131056a) (w 0x195a16ec459078a 0x68c14d42df88aa 0xb7c2fe82810c12 0x138426e852b0a4a)) (q (w 0x3ac24e855b0ac2 0x12a42f985eb04d2 0xb7e22c8423088e 0x12a418184850719) (w 0xb7c23c86d9095e 0xad4382832d05ba 0xf14016838f08b2 0x121c0af42dd8792)))) (q (q (q (w 0xb7616e85c885bf 0x110414e866d0919 0x1bcc0f744db846e 0x15861f0848c8a07) (w 0x141c2a4c5750a91 0xc6c32bc15305b2 0x1b6602086d78346 0x2ca277c4df09dd)) (q (w 0x132c00046db80fe 0x138434744cb899a 0x6240c182a4899b 0x1c1601d80b28d1f) (w 0x1bde0a186f703fd 0x1422383c1bb03b5 0x137c293450989be 0x1c2618d82d88a4f))) (q (q (w 0x137c28e470b8082 0x1b7e36f81568a3b 0x55a375c2090dd5 0x1054245450b8a16) (w 0x1c3e20983a88e1b 0x57a2a8c55105c1 0x92c0af4711848a 0x19b424a424b84ba)) (q (w 0x16562cb859484bb 0xe7c200866d8ae2 0x1c561b984b08e27 0x139a38bc43103c1) (w 0x2d438cc5150b56 0x1c760d186f48e37 0x166a38fc57b0a01 0x137e29a840109be))))) (q (q (q (q (w 0x772390c01b03b9 0x165c2a3472382d6 0x2d4392c4eb0a8f 0xc6c19085b48e4f) (w 0x1cae10487068e53 0x1c9e02087270e11 0x2396c2090c79 0x135a263c4c9098e)) (q (w 0x92c39581dd0036 0x1412264c1bb0412 0x1cbe27584d78b2e 0xcda398c0f50731) (w 0x2340d887338a06 0x17421b473588aa 0x77400d800700be 0x17e0dd82090e56))) (q (q (w 0x1c5221bc37b0e01 0x15cc247839908f6 0x14cc26c84dd0b52 0x132226ec29d0a5a) (w 0x31417444c98286 0x13a62d084e8818b 0x1c0605785738a5e 0x1c5622a827103e1)) (q (w 0x7a239bc4810951 0x1cda0f4c1f10822 0x7c622c83c90312 0x7c40a381f30e6d) (w 0x11141e28479005a 0x18520f8c4590792 0x6c40f747398db2 0x7c625981f08e77)))) (q (q (q (w 0x156c19b841d03dd 0x1b0239ec4550a3e 0x10c4258473f8a56 0x2ca3a0c44703ba) (w 0x1d1614e87438ae6 0x1fc2018407066d 0x6ec147867b09ba 0x13842ad83670412)) (q (w 0x137611e829d0a56 0x13742fe808d0e79 0x3f414e852b09c2 0xd9c21b85eb047a) (w 0xb2439c44378346 0x116415a84370c42 0x18a42e483c90262 0xbe431d443783e2))) (q (q (w 0x13842b5839f0732 0x55a26ec08d0e7a 0x143c14e823b045a 0x155427084d30a56) (w 0x188404684dd0e7a 0x1b640d186150592 0x18a409880fd056a 0x312269c5c903e2)) (q (w 0x40c06b80d50092 0x9c411485eb0b6e 0xa6c14e803b00c2 0x139429580b3015e) (w 0x1884046873d09c2 0x68c30a82c9058e 0x5d4269835d0db2 0x176c26485fd028e))))))) (q (q (q (q (q (q (w 0x4c415a80fd086e 0x1b2422385c9005a 0x1260f8862905ba 0x138411b85a70d9d) (w 0x23420a873d0d92 0x18a2062c4410e6a 0xb720bac1f107b6 0x10de0f886290976)) (q (w 0x182407e81a309b5 0x17cc0f88629086e 0x5d60ba85c90092 0xdcc21bc28f0961) (w 0x156c24e83310bd6 0x68c14e852b09c2 0x11ec36480fd046e 0x11640ba840b082a))) (q (q (w 0xb7406285fd0792 0xad409881f10c52 0x1262e480490be6 0x1b22062c06d0169) (w 0x5d630a82b50db2 0x5d2269c12702a1 0x18a416e85c90262 0x12431082c903e2)) (q (w 0x5d635e86ec8093 0x16a40e88417091d 0x7420f8c4d90a2a 0xb2620184ed0d4e) (w 0xb7619986750739 0xe7a201c7250165 0x43c02b44d98d02 0x43e18d82dc80af)))) (q (q (q (w 0x1b5a022c04500a5 0x16cc27f4053807e 0x12226ec51f09b7 0x12cc36e44e1868a) (w 0x138416683030a1f 0xd2c1e4802d08b2 0x115439945158092 0x145628a86288a3f)) (q (w 0x1b922adc6fb039d 0x16a6220824301ce 0xe522d9c34b0599 0xa24258463b8cea) (w 0xa260ae8487028e 0x16ba2d9c3030b65 0x105c282848d0b2e 0x8dc22086cd0e3a))) (q (q (w 0x1b24098850587b6 0x1c422d7c5f30a2a 0x5ac132467b84a2 0x1324375805f0512) (w 0xf241e3802d08b2 0x15a02fc4bb088e 0x14c36b85b7005e 0x5640ae818304ca)) (q (w 0x51a029c2930262 0x14c181865b00be 0x122418083070c2a 0xd2c16682b50a2a) (w 0x1242d7802d09c2 0x6243a040538d92 0x111c0ee81bb028e 0xd2c166830300a6))))) (q (q (q (q (w 0x138423b85af0cb6 0x1241e4802d08b2 0x15e016814680a7 0xd2c1668303094d) (w 0x83c23c8423068a 0xf241e2802d08b2 0x12ba02fc0530092 0x15c0c4833b0b66)) (q (w 0x1164024805300be 0x188a024c3c9005a 0xc0c1668053868e 0x62419d84af00af) (w 0x7a202fc02d028e 0x17a0a3c29b0d1a 0x17e02483c908b2 0x17d430685050c65))) (q (q (w 0x12bc18182cd068e 0x7cc10487370676 0x1164098805f041a 0x17e02483c9005a) (w 0x1c0c2118057094d 0xb422c805f08f2 0xb602483c9078a 0x15e223820908f1)) (q (w 0x188a02fc59302a5 0xb601684b90092 0xa72024c7010539 0x7fa0b5c23d01e6) (w 0xeaa132c20f0136 0xb360e982898836 0x1040a9872f0169 0xc0e02081528603)))) (q (q (q (w 0xeda183c4470be5 0xf1619b833b8832 0xaac15381a90cf5 0xab40d5827a878f) (w 0x5940ed43c9854e 0x5a424c843108ef 0x1400180a68993 0x161f8815e8007)) (q (w 0x1caa0d6c1670359 0x762270c1bb0e42 0x12aa28ac2ad02ca 0xe0623382810702) (w 0x16be020803b0b69 0x91e123825702bd 0x179a12bc3830955 0x1a2c2c1435786ae))) (q (q (w 0x1fc04383568b67 0x6f409781da86af 0x10641dd45f582b6 0x18ce32182d68c1b) (w 0xaac156827d048d 0x15f62d0857c8d17 0x16122d0c3d90931 0x136c2c145858b2e)) (q (w 0x60c04e814889b7 0x7f22c1c1fd03fe 0x1a3614084a90782 0x1a9e0af81ab0d15) (w 0x1b36098807f0401 0x7622bfc5970afd 0x60c155459780ee 0x94433d82790db3)))))) (q (q (q (q (q (w 0xab40d582788df7 0x1340c94701854e 0x19ec37d82790352 0x7f2026c70104a2) (w 0x9dc0af41938286 0x118c14081fc84ef 0x5400b81d884f3 0x5e25e8380802b)) (q (w 0x6f41c0c1850d45 0x78e15681dd03c6 0x117c1e9842f0951 0x109421981de8d47) (w 0x135626a80008867 0x1bee13e86d903f9 0x1aa2381c1450401 0x6340fe46a9851a))) (q (q (w 0x120414684a90e23 0xe941dc472188c6 0x64e23281928e4b 0x14d2391c72303bd) (w 0xe941dd45358a6e 0x18f2399c4510576 0xc3239ac28108c6 0x1c84370430d809e)) (q (w 0xb7c25447218376 0x1cf60d285ba8e73 0x7f23a0c1a50b6d 0x61c16f47478056) (w 0x964124815e8e93 0x9240c387368493 0x1d3621884a88e97 0xa0415586fb030e)))) (q (q (q (w 0xa9c0d682aa8e9f 0x12aa0d6c2810e9e 0x105c23d81ed04d2 0x9540f182a68e9f) (w 0x12b421484ae8ea3 0x640b6812e895b 0x12be223872a82db 0x1baa395c45d0e59)) (q (w 0x117402b46eb888e 0x1cb6103873480af 0x1382250c0770941 0x117413244e18412) (w 0x18e6228863884cb 0x132238ac0930e29 0x119437b44c984be 0xd5e04683568def))) (q (q (w 0x16a2380c10b0e01 0xa843a545a986ce 0x1a36231868c8543 0x1d3a026c10b0099) (w 0x44c35347358816 0x134626880008d4f 0x55a000c4cf0001 0x153417041578a1a)) (q (w 0x14362a782e0899f 0xb822a6c55305c1 0x155c170454f8aaa 0x16ac2ce841e85c3) (w 0x13b62ba84ec883f 0x13da27cc57509f1 0x168c26744f78a6e 0x14362d2850c899f))))) (q (q (q (q (w 0x14ea27dc59f09f5 0x162400045378b3e 0x55e2c481568003 0x14f229dc5890a99) (w 0x15a4268453d8ad2 0x15362b4854e89a3 0x1322270c44709c1 0x1bdc0fd44c98892)) (q (w 0xa7e14f82a08a9f 0xec2150c1270599 0x15ec1d542cd824e 0x15f414481ce8aa7) (w 0x12342d885ad0a3a 0x1556220812707b6 0x155e138809303d9 0x126a2b4c43f0d9d))) (q (q (w 0x132a2bac3e502e2 0xcd4199832b057a 0x15d62ba84968afb 0x16260aa85930801) (w 0x1d222c9c03b0642 0x6942c9459d82ce 0x14642bf83aa8b27 0x110c2aa81cf0826)) (q (w 0xaaa2cfc3db024e 0xa16124829f050a 0xa9c0d481ab04ed 0x9f4155429f855a) (w 0x168e14f82490352 0x167a142c285054d 0x1bf22aac555082e 0x6c0ed459f81fa)))) (q (q (q (w 0x57c2d2c5f5037a 0xab415384c9030a 0x14e415945ab8ea2 0x17d626781290b5b) (w 0xc6c18a83ab0752 0x1004209847d06c6 0x192c2ca8569092a 0xa7429685310af6)) (q (w 0x1b3e0d183db087e 0x1bde0ec816d01ad 0x192c1d584130915 0xb6a3a4c43f0af6) (w 0x5bc1f2474b8636 0x76c3a8c2f30e9f 0x10a421684990936 0x126c0b484828ea7))) (q (q (w 0x12042554483881e 0x95422485aa8eab 0x6c0b7812e8b57 0x126c21881db03ba) (w 0x16940ee440f881e 0x6a40af45a5837a 0xc6417041ab8356 0x4e43924757862a)) (q (w 0xe7c34884008eb3 0x2cc0f381528d23 0x11c621d847083cf 0x13bc2cd475b8c4e) (w 0x1d7e0d585bc8ebb 0x79e28484ef03cd 0x2043b0c1b903d9 0x1d9613f81fe8ec7)))))))) (q (q (q (q (q (q (q (w 0x17923b3c4610ea9 0x1d9a3b4c281050e 0x1dae25b8389050e 0x4ba271c00109c5) (w 0xbcc24d476d82ca 0x18e03184d08edf 0xb6c0aa83a70801 0x7ba3b8c0410636)) (q (w 0x12dc3aa4773826e 0x1dde10381fe8eeb 0x2ca3bcc319073d 0xf6c1d4477b8082) (w 0x1dfe23f848e8efb 0x1a1a3c0c4610961 0x4c1d84783896e 0x6ec10381dc8f0b))) (q (q (w 0x1e2614787548f0f 0x12523c5c17903d5 0x8b43bf478d82c2 0xbac387848a8f1f) (w 0x138c038479187c6 0x8e01183ba80e3 0x5ee0bd81770e49 0x10ee21d844b08dd)) (q (w 0x112e22482550f0d 0x1e12010c0210045 0x95434340238252 0x95438344e38892) (w 0x126a392c2070892 0x78622481e10862 0xa623c2c28f0bdd 0x1c3c24647878452)))) (q (q (q (w 0x1dde0dd87768e1f 0x1e32188c31105b1 0xd40aa478d82c6 0x119c3bb47938252) (w 0x2d4397815488cf 0x1e5604281ee8eef 0xb1616285370aa1 0x65e0cb819d0d6d)) (q (w 0x54a13ac52904e9 0xe7a294c29b0da2 0x114c3ac46d38da6 0x89611285a48eb3) (w 0x13a4270852f0f0d 0x29405080b3000e 0x1384097478780fe 0x4be10484470e0e))) (q (q (w 0x7a22c3c5270b0d 0x13fa383c0b30c8e 0xe242f544cd899a 0x1e6625986868f2f) (w 0x2ca3cdc0410c29 0x1e760a9872f8e5e 0x7f431e813100fe 0x4c4100463d8376)) (q (w 0x18f413487870a52 0x17f40d181bb0412 0x1b6c100463d88b6 0x14a4297813109d2) (w 0x1e6c31e45298536 0x1d9a31ec6090eb6 0xf6c20046db8966 0x1b6c2cd86290ecf))))) (q (q (q (q (w 0x1dc236dc26903ce 0x14c437185450b2a 0x1b6c14d47878a5e 0x1b6e18d81a30f0e) (w 0x1d6a0f3c1e70535 0x18543cd86090db6 0x14d40f346db8c7a 0x18240d1839d0aee)) (q (w 0x185436d83730636 0x19ea0f3c63d0f36 0x1c0402683c7031e 0x10c40ef404d8216) (w 0x18f614986c883bf 0xa0413c83c10959 0x12b236dc5fd0376 0x94433d827b07e2))) (q (q (w 0x1b6e36d83d68e03 0xfc4218847702bd 0x1c0425684ab054a 0x1d0408982ac88ef) (w 0xd9c3b885db032a 0x1dc61ae86730c52 0xe5c1bb837d0589 0x1c2c16d82af0ee2)) (q (w 0x135c2a385950ade 0x1c1c27584e9026e 0xa1c2f580850166 0x1c042d2847704d2) (w 0x1d6c22382130636 0x1b6c30a80410766 0x111c31e847907ae 0x1d6c0f3821308b6)))) (q (q (q (w 0x80e101839c858b 0x80c0594377816a 0xc6c39685fd010a 0x185402083730f2e) (w 0x79e0f382c5067a 0x762162c0fd0c11 0x1b243ad439784a6 0x16da23bc1e701fa)) (q (w 0x84c026c5eb009a 0x3ac07d8477058a 0x7b20f3c75b03ce 0x11de29582c58c8a) (w 0xe6e200866d0735 0xa7231ec47d0915 0x97611d83e104ba 0xfd236dc139028d))) (q (q (w 0x1dbc3cc4701831e 0x168611485a08e0f 0x79e3ad834303cd 0x4be1048721025d) (w 0x4bc24c816f095d 0x111c25984810e42 0x18823b7c209025f 0xf8c1d441e783ce)) (q (w 0x7b23b8c43f055e 0x7aa3c3c08504e2 0x4f6229826f027a 0xe7209fc13f03dd) (w 0xb41e6437d86fa 0x1942016c4570796 0x14521e5c0f506ce 0xf3625e827b04a2)))))) (q (q (q (q (q (w 0xa1228ac4630e6d 0x1c0a142c28108c6 0x16541ff470388ca 0x124e1f184928f3f) (w 0x19d61cc86750669 0x1cda142c4b70509 0xc8420047a1896e 0x69c19087128f47)) (q (w 0xfa415c83b68f4b 0xffc336839e8573 0x1b9420a86748f4f 0x1be637c84948f53) (w 0x11aa3d5c1d70779 0x183431c47ad889a 0x1ebe22c84788c1b 0x1ec6077837b0739))) (q (q (w 0x1caa388c18f0e21 0x1d1e0dd845d0e8e 0x50c1f8874d04f1 0x1ece01581488e9b) (w 0x1ed6041808b09a9 0x1ede2a882e10afa 0x1ee61998637076d 0x1df61d2843f0ef9)) (q (w 0x1d523ddc6370775 0x1c4416f47bd88ae 0x1efe35484ad0956 0x1f0608581ab0545) (w 0x1d223e1c4bb0955 0x1acc1e247c5823e 0x46c2d143c58c82 0x1f1e1d283aa8b47)))) (q (q (q (w 0xd7c1ba83290ce9 0x1bf432684948f93 0xa7237ec36307be 0xcda3c6c23b0f1a) (w 0x8dc2aa47cb811a 0x1f3e07a839e8f9b 0x2ba3e8c06b015d 0x13bc3bd47d381fa)) (q (w 0xdec07386748fab 0x11aa3ecc0930faf 0x8540ee44398872 0x1f6e10981dc88d7) (w 0xa623dec4b30f79 0x111c235447788ee 0x1f7629a858088d7 0x9c406d84f90a49))) (q (q (w 0x2ca06dc0850f0e 0x1c04255403d807a 0x1c0622b84f9894e 0x7423c3c4470fb5) (w 0x11ba3edc1b10882 0x8ec2b0446f889e 0x111c10984788ac3 0x1f861bd83988fbf)) (q (w 0x11b200bc481002d 0x13ec0a047e3889a 0x10de23184368fcb 0xc323f3c65503dd) (w 0x1aa428a430d864a 0x115432a81ec864b 0x14563208645011a 0x125c0b8822102bd))))) (q (q (q (q (w 0x34415641718936 0x3943e840d183b2 0x125e04a87728443 0xfd23b9c6b709a2) (w 0xcca0c8c1910616 0xc2e15d87330c6e 0x1fa61b3823d0dc9 0xcd2369c31b0da5)) (q (w 0xdcc25647eb880e 0x12ec3ef47ed87ce 0x1fc607587e08fdf 0xf92358c2290d61) (w 0x126a0b9c2f502e6 0x5a41f242f586da 0x1e6622287988fe7 0x1fba3a3c2090e8d))) (q (q (w 0x115c3e147ef88ae 0x155e22a85568f87 0x1c1a166c4430599 0x11543e547078902) (w 0x108621087528f97 0x1d32207c449081d 0x130c2d1474d88ca 0xf1622883c48b47)) (q (w 0x34206dc0e901b5 0x110c15040d184a6 0x1c3e21f870e8543 0x9723a9c43f0f21) (w 0x118c3df41a18342 0x1e4622a87e684bb 0xf3e1e7842b07a1 0x11ba1e8c4b30e0d)))) (q (q (q (w 0xa343a6442b887a 0x1c1e176875288df 0x35a031c06900c5 0x8436f474d82e6) (w 0x73c0bc821b00b2 0x1bb40f7814f03a6 0x6c429385090a3a 0x73a376c13908a6)) (q (w 0x1474376814f02c2 0x58609c81b10a12 0x5ec0c084cd029d 0x5ee3ac813908a6) (w 0x4c010805909a1 0x19140e983ad03de 0x140427f86a50af6 0x114c1d281b10886))) (q (q (w 0x74a009c139024e 0x6c428e81610016 0x16041fb83aa8043 0x5440a780218042) (w 0x4e422186b70026 0x49c0d8817b074a 0x110c01040138eb2 0x4e40a8814f0eb2)) (q (w 0x4b40e94021874a 0x1914320879080b3 0xcac041833682c3 0x1e220bdc4510576) (w 0xf6c37c418188c6 0xaec1db43f78636 0x23405843b7874a 0x1bb60418334899b))))))) (q (q (q (q (q (q (w 0xdfe286856706fd 0x143622882bb066d 0x101c15783dd0751 0x6e40f743dd8832) (w 0x113c2ff45678122 0x115431645ff889a 0x15a22ffc5ff0c06 0x141e946038dd2)) (q (w 0xdb424f400588be 0x5dc0bf83fe87a7 0x127e2bd82a082ff 0x60229fc53f0585) (w 0x3a405944b5896a 0xe623a9c0870dd3 0x17223c4c39d05da 0x1efe3108791868a))) (q (q (w 0x143a29dc53b0ac9 0xc6c1ff450f88ae 0x1f9e26a82e08acb 0xa6414e826b032d) (w 0x1fd609381d2832f 0x15423fbc06b0bb5 0x12c23fcc37906ea 0x2340f647fb8d52)) (q (w 0x16223fec1b108aa 0x10f43d64589824e 0x1eb618d8394887b 0xb0a3ffc12702a9) (w 0x1a5a400c5510a6e 0x115c254480387c2 0x1ecc0ff48058976 0xaec16a47b383fa)))) (q (q (q (w 0x55436581ce85ab 0x201e22181270362 0x582404c45f0951 0x135429f480b811a) (w 0x7bc20e87ca8a7f 0x203e0488334901b 0x2022408c45f0f41 0xaec306481384d2)) (q (w 0x205607e829a8c1b 0x95a1cdc3670735 0x55240bc463051e 0x1acc30648198082) (w 0x14442c6460d8c82 0x206e1f586968b1b 0x4a0e5c1cb0539 0x8c409387c70d6a))) (q (q (w 0x11041ed85550482 0x1ad635e87fc8027 0x15ce14d85730ea5 0x73a35ec3c509c9) (w 0x5523a9c1270886 0x552368c29d0da2 0x7f240ec123033a 0x10416d481f8262)) (q (w 0x142c09b84ca9043 0x11f41a8848a9047 0xe741af875686a3 0xd426548258732) (w 0x1cc61b38730904f 0x2032414c19b0d2d 0x2036046801f003a 0x155a415c4130771))))) (q (q (q (q (w 0x20b61bd80930caa 0x132a226c44d0871 0x940a94095812a 0xffa161c2c3003e) (w 0x12d217cc2ff05f2 0x62c0a442ff8706 0x5dc0a040298052 0x1f20a0c15102aa)) (q (w 0x6e22587250036 0x1bda03ec47f0919 0x62e108807704a6 0xab225ac22d00f9) (w 0x142a392c2550986 0x4440c5482f8fca 0x20c614081fe8317 0x46439248338416))) (q (q (w 0x118c41947258422 0x67c0cc850a9067 0x9b4139850a906b 0x20de20b848a84db) (w 0x100241cc21103b1 0xbc63ab82e105e2 0x1dd623182810ee9 0x20ee23182810955)) (q (w 0xce15e803305ad 0x9e216bc1390779 0x8a434843bd8416 0x1d860488760907b) (w 0x84408c83cd054d 0x32c0648298879b 0xa0437d87b28193 0x1002065c1bb08c6)))) (q (q (q (w 0x9bc35b483f8346 0x210e128827a9083 0x57a422c59507f9 0x64407048478522) (w 0xec61ed83b09093 0xd5a425c0870441 0xc241c643578e5a 0xd5a426c7550e6e)) (q (w 0x1cb42e2807f0376 0x1b8424d435780fe 0xfac1ff484f8892 0x9de13e827687d7) (w 0xffa31bc6370a19 0x12cc338466d8cda 0xbd625f82f48ce3 0x165a3ddc7bb0f95))) (q (q (w 0x92c0ec459784c2 0x14d42cd407780ee 0xf441f2879890a3 0x1f6622a87d887cb) (w 0xde418a82bf05b9 0x2156075867490a7 0xa6a401c3df1005 0xa1c3e1485190a2)) (q (w 0x21561bd885490af 0xff2356c4450d59 0xa6a17dc40105f6 0xfcc25848598336) (w 0x18ce31987ca87e7 0xdc242dc54705b1 0xaf43f3485d86b2 0x217e20586e4857b)))))) (q (q (q (q (q (w 0x1a061cf86810539 0x18e2430c719015d 0x2ba31dc31b0c76 0x1154300486381d2) (w 0xa3c132486588a2 0xb0415f87e684cb 0x9ac13786de8583 0x69e0d387a28dbf)) (q (w 0x1cda3f3c26b1081 0x210622f83f10522 0x219e1b6824f0d11 0x218a434c4e5015d) (w 0x1acc0104863810e 0x140e281833490d7 0xbd20c2c1850905 0x6540aa42f584b6))) (q (q (w 0x15e4284886a8907 0xe9409383ab0b02 0x21b612d866a90d7 0x1c22437c34b07ad) (w 0xc243aa4709807e 0x103a3aac4810952 0x103e12a85ab0746 0x1c12438c5950ac9)) (q (w 0x13ec41a470581f6 0x16ba27dc14102aa 0x1a3c3d945af8b46 0x6340fd487383fa) (w 0xbd622282f490eb 0xa860e686b10541 0x9ea358c16d0e2d 0x1aec34382a702d2)))) (q (q (q (w 0xfd2343c25b0222 0x1c6405846bb831a 0x9ec1f888108e2f 0x732124c24904b2) (w 0x8643d741cd8e32 0xdac24d42198696 0x11e4107834c84b3 0xa2c423481188ba)) (q (w 0x1a261b686888517 0x211e19283f1049d 0x211a0f9c1f3079d 0xc4059484784c6) (w 0x3f4020837690ef 0x1c9e07e872686ef 0x26c39b83c10cf1 0x14542724879851e))) (q (q (w 0x9cc3f2826c90f7 0x9ce1f4881a84db 0xa3c04d8849086d 0x8cc00e826c886f) (w 0xa7414d871d02aa 0x49c0d185350a12 0x9b6341829c8467 0x1aaa341c121039d)) (q (w 0xcbc024471d81e6 0x68c07e872706ee 0x142418143778636 0xf4622283d08fcb) (w 0x1d822b3c4550acd 0x110c02c476188aa 0xede22883b69037 0xec23fdc4630ff5))))) (q (q (q (q (w 0x11141f243b1887e 0x1836228860c87cb 0x32a1e6c4bd0799 0x3fc3d240cb840e) (w 0x1a1e25b86868f4b 0x20323dcc4510f71 0x130c207480d88aa 0x140e22a8502881f)) (q (w 0x82424c46510f1 0x11543b94021824e 0x82e10582848ee7 0x2152142c44310d5) (w 0x10fc1fb4855810e 0x3cc020877687ef 0x133602084cc90d7 0x211217bc2f70a7d))) (q (q (w 0x8243cc53107b2 0xab243ec6b309ae 0x81224cc4990fe6 0xeea102c4290862) (w 0xfbc18644298b0e 0x3cc057430d8716 0x16362c683ec8fe7 0x147a43fc26f0a21)) (q (w 0x23422a87bb0836 0x112412685a48f77 0xe2c14883f2849b 0x35c35883d28523) (w 0x9841b684490e9a 0x13a440680b284c3 0x14ac29786450c82 0x218c043865287a7)))) (q (q (q (w 0x1126408862687e7 0x49c352857b0541 0xb1c0f987548543 0x126c1b582e907de) (w 0x1ebc232848107a2 0x1aac11482350bb6 0x3f434986270be6 0x7cc259862683e7)) (q (w 0x20c43081d283e7 0xce40574465836a 0x127e352849e8673 0x194e02081270eed) (w 0xe3c349832d0891 0x12cc329861c8893 0x112607e81a30892 0xf3c27583e70f3d))) (q (q (w 0xc0415a80b50262 0x68c39380410636 0x3f40f984490be2 0x14e029862683e7) (w 0x176c280836d0541 0x12fc020886b02aa 0x49c31386230c2a 0x17cc02984498346)) (q (w 0x1e6c3bb41f383e6 0x3f41ea81a3024e 0x1204348461d8c4e 0x13ac27785950aee) (w 0xc6c1bb80b50452 0xf540d185f10082 0x1a4c07e861d0bee 0x189c1ea84488be3))))))))) (q (q (q (q (q (q (q (q (w 0x17240f985f30be2 0x8343d741f38bfa 0x17c62fe86090982 0x17c22fbc66d0739) (w 0x18760f9869307aa 0xd32329c2810ea9 0x18741c7866d865a 0x1ddc2d187408c3b)) (q (w 0x83431181270b5e 0x168c2db46ab8bfa 0x140424145a381e2 0xdb412d82a1055a) (w 0x49c2d785a30bb6 0x17f410680e30c46 0x122433186090d56 0x7cc30e80530be6))) (q (q (w 0x120e3b487bc83e7 0x19aa244c1130d15 0x7cc2e442498492 0x14fa0f9c4710c4e) (w 0x61415645a385fa 0x55c13a4185854e 0x9d642d84ea82af 0x1ada1b6c36d0bb5)) (q (w 0x1ada115c22b0472 0x154211cc22f047e 0xcd42be832907ba 0x9c407486b487bb) (w 0x16be22187f48afb 0xe3c1a384490c11 0xc6c240883c8893 0x165407e81a306ee)))) (q (q (q (w 0x1f4c277857709d6 0x12cc10c4377811a 0x188c1bb861507aa 0x79431384490d26) (w 0x16ba10cc47103e6 0x13341bbc4e70d4a 0x86430444498362 0x7cc0d883768433)) (q (w 0x187426686148c3b 0x18763ad834703e6 0x1862224c44903e5 0x1d54174461980a6) (w 0xa1c331c36f06d6 0x3ac2f585db0492 0x130422c80af01ea 0x234224861906ee))) (q (q (w 0x7cc0d884710d26 0x17cc30e82190eb6 0xabc15e41f38b92 0x14fa10cc2db05b2) (w 0x4540c242af803e 0x11c0608006830b 0x21da023c0d501ae 0x4843b940c18116)) (q (w 0x96c261818481ab 0x6160e5815481af 0x13ac27684d70a66 0x35a0e5c1a30166) (w 0x8341ea834d06da 0x17f422286090be2 0x96417440d78bb6 0x3560d880d484b3))))) (q (q (q (q (w 0x72a12dc43d0c4d 0xde415741cb8082 0x612157c335066e 0xe720c2c5350a12) (w 0x152c2bb870b065e 0x3f40d181cb030a 0x15da15ec0410636 0x143a16dc39d0faa)) (q (w 0xe3221ec3ef0716 0x962172c2e305ca 0x210421e824f07a2 0x9662598481088a) (w 0x11a402981cb0c29 0x176c12c85eb01d2 0x8cc2bb405380d6 0x126c1ae87f10397))) (q (q (w 0x35c0748053108e 0x11141d9832d03ca 0x17ac04384b30902 0x7cc03585db04b2) (w 0x15f4304405384b6 0x111434482f50452 0xdac12440d78902 0x155c1348609109a)) (q (w 0x6c42f5832d0ffa 0x7c16982f68467 0x19fc059849d073a 0x8cc29284ed0de2) (w 0x35c31180eb06f6 0x17ac04380530bfa 0xecc2ed84b304b2 0x7cc032806d00d6)))) (q (q (q (w 0x14e12d8459088a 0xca419a40d78be6 0x8ce195880e83e7 0x9b212cc3650d2d) (w 0x172212dc31b0346 0x6940a940d781ae 0x9b613b854e82a7 0x8e4033806f09a1)) (q (w 0x9de0d887528473 0x582169c4630ca5 0x161401042f58272 0x1982010c52309ae) (w 0x212c1f984e70d4a 0x1fac0e842f780d6 0x139c27286a50c82 0x23407a806b015e))) (q (q (w 0x101c0e8438d8362 0x1a9432083350caa 0xcca1f9c4e709ca 0x2ba21ec60d0d9a) (w 0x24c17a43f387e6 0x16ec18e861a85eb 0xa8615084e6863b 0x20b2224c08d0e09)) (q (w 0x36a29fc6450c82 0xb2202dc1b900b6 0x36e1f980af0822 0x36a164c4550719) (w 0xddc110438d80d6 0x1fc185422180d6 0xdde0fe81ff0262 0x139411086410ca9)))))) (q (q (q (q (q (w 0x2d21f9c84b010e 0x16843a9427584ea 0x134a208c1b1050a 0x2d226dc73309b6) (w 0x8d403581cd839a 0x155e0b088688a9f 0x10a2201c40305b1 0x10a628f81ef0832)) (q (w 0x1d6228fc7bb083a 0x9a41f381e90b0e 0x15f609c87bd0a1e 0xeb21d0c3a10959) (w 0xf2094c1290562 0x23428f403d81e2 0xf12078c1390576 0x49c2a7451f87ce))) (q (q (w 0x840f7454f81e6 0x21ec43140218272 0x1074286458784e2 0x3c622a80f08b43) (w 0xdcc272851f0a1d 0x21c22882f71096 0xf9c1b987b885ef 0x16ee13487ec8a3f)) (q (w 0x177e2ef80f50b9d 0xe7a2f8c22b032d 0x9bc42c436586ca 0x1f822f8c5f10c33) (w 0x187629f856b01de 0xd92329c53f0ad5 0x14ec1b443658632 0x10e02180bc86d3)))) (q (q (q (w 0xa0a29dc0350f69 0xcda141c3e9057e 0x19563da84d50656 0xe741cc83610ead) (w 0x15362a685f08cd7 0x2521eec2b707b9 0x1dd42f340918122 0xd942a640958bca)) (q (w 0x17c604687d08bcb 0x1a26036806509a9 0x4fa031c0630455 0x1f9c28584d10122) (w 0xcac376413f84d6 0xeee31b83ba8457 0x39604380e50165 0x1d4a1eec3dd0665))) (q (q (w 0x1c9a11cc5af0472 0x1a7440442bd857a 0x17dc2bb83e70a6a 0x1ec231bc37b0f62) (w 0x72c3d846538ca6 0xe9c0aa41cb81de 0xc6c0d1874b107e 0xe9e2ca854709ae)) (q (w 0x8d414e86850ea5 0xc141fa468581f2 0x1e641e8874e860b 0x1d92257c721095e) (w 0x90c37246ab841a 0x208a358c0f506ce 0x68c34246b58266 0x1ade1b383f68d0b))))) (q (q (q (q (w 0x1f1c1db812b04e5 0x15742af857b0b0a 0x1f420a847d066e 0x11441ed843f091a) (w 0x169c2bc87710576 0x9c407485728257 0x12361ed83fc876f 0x16aa0c4c1890db1)) (q (w 0xf5c23c4573840e 0xd1c22e820d0af3 0x10ec26186930c4e 0x130c2b980d70c4a) (w 0x6c02e872c8877 0x6e21d81150896 0xec05683a30541 0x46c2db80e30986))) (q (q (w 0x1ac08685eb010e 0x4542ed801b0be6 0x188200dc5c90876 0x7f200bc01b002e) (w 0x464105401b8d1e 0x102441b4017802e 0x12442028494815b 0x2cc00580ae8417)) (q (w 0x67411d86d08017 0x2c26a419d81fa 0x14bc32284e90ec6 0x90434142a18a56) (w 0x10161af82e08747 0x10f2204c0a90f7d 0x1c8a21dc6410576 0x7f410086a9016e)))) (q (q (q (w 0xf6c41f40b78376 0xc6c1ce85710b2a 0x12cc364862901de 0x1aa439c420186f6) (w 0x50c1e0865b0e46 0x176a21ec1bb028a 0x1ec41b386090942 0xc6c21d856b072a)) (q (w 0x10f4312837b0376 0x80440884af0c52 0x117413285eb016e 0x188c22381bb041e) (w 0x19a4204832d0692 0x2de1a580a908d2 0x1b22100c7cd0c11 0xf04254443b8f9a))) (q (q (w 0x11e20fac43103ea 0x2dc2f9845d0876 0x10ee10786ad0c52 0xa9c1b382470bb5) (w 0x20cc14087490172 0x1f341fd86090b22 0xf9c388812707b6 0x10942138473005a)) (q (w 0x117435686290876 0x188c18d80b70be6 0x2a423486690692 0x88c3464425841e) (w 0xa9c0b3815f05be 0x59e140846f0556 0x17ac0b381cb0c11 0xecc0f2809b0172))))))) (q (q (q (q (q (q (w 0x17ac07786368397 0x68c31484811092 0x7d40fd42238f9a 0x88c30488330502) (w 0xc6c21284750396 0xd2433487bf0c46 0x83c054845d08d2 0x18a20e5c0b70be6)) (q (w 0x1592111c6090f9a 0x18342b544258f56 0x74221dc7b106f6 0x18a42898441046e) (w 0xdcc03084b30c1a 0x41c25880bd0952 0xbc01f83e70b6e 0x11440d186d7084a))) (q (q (w 0xc6c21d85eb0576 0x99414781af0862 0x1174098843b0bd6 0xc6c05b85f3041e) (w 0x19a40e586250f7e 0xd2431180a908d2 0x13540d182f0816f 0x1064194800f0572)) (q (w 0x74047863905aa 0x190435985450b2a 0x15bc2b886d505ba 0xdec077843b0ad6) (w 0x2dc33c85eb0f62 0xc6c15d8451041e 0x19a40e586250f7e 0xd2431180a908d2)))) (q (q (q (w 0x201418486ba811f 0x20cc0fd84310f86 0x83c04786090502 0xc2c312408f8396) (w 0xdec098807f0396 0x26c2f5809f0c42 0xaaa05bc665011e 0x188c35784c50b06)) (q (w 0x11740fc81f7016e 0x182404781cb041e 0xaac0e081aa816f 0x3b414083bd0b6e) (w 0x2e415d831b05ba 0xdec03f80a90cd2 0x27c310809b0bd6 0x72c312820f08d2))) (q (q (w 0x188c05b8609011e 0x43a05bc6c90692 0x2a423486690576 0x1894077837b00fe) (w 0x17ac04f86210396 0x23e05b808f0136 0x23e04783490c45 0x1ef205bc3a50255)) (q (w 0x56414683250a3e 0x111417b85db10ce 0xe9425c87cd0c52 0x3b604785c90576) (w 0xf9c11b83c5016d 0xe0c17f84ad0c52 0x12e407685eb051e 0xf5c02b40b78576))))) (q (q (q (q (w 0x12e416780b70be6 0x5640a440b78766 0xddc015837304ba 0x12e422e827903fe) (w 0x3b6140820d0766 0x10c43e1851f0951 0x2dc304828101da 0xaec1d284b908ba)) (q (w 0x17cc02084da816f 0x95c102872b0262 0x1fc04385eb051e 0x23c2e4845d016e) (w 0x141430440b78972 0x10c409885f30d56 0x95c102872b0c52 0x21c2f5828f05fe))) (q (q (w 0x23c2e4845d00fe 0x59c23c40ed8972 0x1f34304820d021a 0x117414782570846) (w 0xe840b3410f8972 0x83413c84790782 0x117421187cd0c12 0x91c153412b8972)) (q (w 0x1f34304820d022a 0xfc41f985db0397 0x4ac25584a906e6 0x17ac25c85c908ba) (w 0x71406b8629021e 0xa04100412b811e 0x176c1f881ca83f3 0x6bc21882210952)))) (q (q (q (w 0x43c2f581f90256 0x11740e280d70c52 0x3b425c808f0b92 0x17602e80a681db) (w 0x12b416f83830e46 0x7f40a183c11012 0x6ec22e872b0e8e 0x12e402b8209088e)) (q (w 0x3a40d18528821f 0xa0414786090bd6 0x6ec104810f04d2 0xcb422e80ed0be6) (w 0x1894020808f0b92 0x2de04785c9016e 0x1822074c1130bb5 0x2dc1a640ed841a))) (q (q (w 0x2de047832d059e 0x1432087c1650549 0x139435286410cc2 0x4ae03587f309ce) (w 0x50e0d188510ac9 0x10e20b2c2430aa9 0xd7c31e41cb889e 0x15ec144881a83f3)) (q (w 0x4b609684430d4a 0x806289887d0a31 0x68c2b4865d0919 0x20d401888268443) (w 0x1bd40a881b50366 0x1e1a0d9c1270b5e 0xab20dac1bb0cf6 0xa9a12bc2a70702)))))) (q (q (q (q (q (w 0x97625682ab0b3a 0xa2619081a50801 0xb562058415066d 0x9e216ec0850e09) (w 0x6ec103872d0056 0x25c04e80068057 0x1d843fe8070812f 0xb7e362820a840f)) (q (w 0x1192178c23d01e6 0x55217bc065024e 0xd8c1cf41558e5e 0xc2e09c873a85ff) (w 0x53a0d4c1a9048d 0x8dc2ad43778346 0xaec21443a18882 0x134a1dec4550272))) (q (q (w 0x31a1e2c0410e5e 0x8c435a40c786b6 0xfce17e880086b7 0xffc1ef87f90645) (w 0x162c2ac83ed07fa 0xbf4161853d0a6e 0x5f419b8139029a 0x81c115832b0ace)) (q (w 0xd4018808d00e2 0x14542b587f08457 0x1c1419082028587 0x6dc35a420381f6) (w 0x117405186aa85fb 0xfb60cf84008647 0x6a634581a9053d 0xcfa14fc3210d85)))) (q (q (q (w 0x1b720fbc43503ee 0x12042558171031e 0x15ec325870e82e3 0x172c03585dc831f) (w 0x109607c87e8867f 0xaca0fcc43f03f1 0x8f42ed400f801e 0x1d0c36044298c12)) (q (w 0x162438004886b 0x1d603a807b000d 0x12540bc82ef0d2d 0x1e343c7829d0532) (w 0x5e61a0862080f7 0x26402142ef816e 0x26619681e68087 0x8ca169c4b705a5))) (q (q (w 0x108c112423388aa 0x10ee22a8496844b 0x7d2141c4510505 0x11041d141f58786) (w 0x1621780048747 0x155a023c103008d 0x11043584103811a 0xb0e1bd82c28787)) (q (w 0x53a09fc451027d 0x90c32f414f8f16 0xfcc19a442f8882 0xfce04684550f96) (w 0x84c12984c5054d 0x19ec08781da887b 0xefc1f88431000a 0xb12002c4ad0956))))) (q (q (q (q (w 0x52413c410f835e 0x2740b386fb058b 0xc0c26e81e8813b 0x78e0f1843c877f) (w 0x4fa225c4b9102d 0x1fe4335413f827a 0x10e083804288cb 0x2720efc42303bd)) (q (w 0x12ec23184790172 0x13140f1409d9066 0x45412984470426 0x2bc29d80b48173) (w 0xb843ab82fe83c7 0xb86412837906ea 0x1b0217fc4cf0b59 0x18fc3b844738fba))) (q (q (w 0xc4218bc3db062e 0x6dc23b4311856e 0xa8417041b7845a 0x51c299813b0cfe) (w 0x1154046819b102a 0x2341e9413b81fa 0xf4e38887b2828f 0x11de07c823d0d6d)) (q (w 0x3e411e83670d01 0x125620a84a28923 0x125e1ba83290cf9 0xe7a250c3670f9d) (w 0x1ee1b3823d00f6 0xcca014c0290409 0x6a40d64205810e 0xf841f644a3897a)))) (q (q (q (w 0x1ee07c807a87db 0x30e06980c30f81 0x4cc2938509029d 0x12be33d85f2829f) (w 0x12aa258c2550be5 0xb6a22fc45f090a 0xbf216dc0eb06f6 0x122413342fd8372)) (q (w 0x60c3d0815902ba 0x7f41e988730f66 0x1520aec4630502 0xb940258027064e) (w 0x7ec19e8003014e 0x12240ac818d0216 0xc240c883f50556 0x7043e188050356))) (q (q (w 0xa040ae84310386 0xcf41a640038976 0xfd40c681fb004f 0x10c43e188050612) (w 0xe3c16782810152 0x54c2dc404b8766 0x13ac19e860d09ae 0x12b4059837309ca)) (q (w 0x7fc1e9813100fe 0x6b4071804b03fa 0x2a41d980030082 0xb3c25d84630502) (w 0x9c2564003871e 0x12ec1c782cf0502 0xcf4211883a804f 0xf4c1e0834d08f2)))))))) (q (q (q (q (q (q (q (w 0x2a40fe81ff004e 0x12ec1c782cf0502 0xc6c2fb402788c6 0x47412382a5032a) (w 0x11bc1e081fb01ba 0x38c1c782810152 0x11e41f38373035a 0x17da025c4630976)) (q (w 0xf9c025831d0e7a 0x109c3e1880506e6 0x6b407180270862 0xb3c25d84630502) (w 0x10543eb40038006 0xd9c2d484550126 0x23c2ed837b0bfa 0xe2442b40278bd6))) (q (q (w 0x115401086248097 0x18840d88053011a 0x8202ac1c50bfa 0x762010c1b108a6) (w 0x9543c186730ea2 0x2940508006814f 0x4763fb85f28143 0x1722098c3670bb5)) (q (w 0x2dc30a4153811e 0x60e37f833282bb 0x1b409685430e95 0x1c2a096c0370562) (w 0x150c26984fb004a 0x64609380410a02 0x6b623e83750ca1 0x706107820d0b89)))) (q (q (q (w 0x1cc04b8703000d 0x1442003c1bb00f2 0x45425140738476 0xd1c177861480f3) (w 0x37402e40978bfa 0x59c1e081b5095a 0xac140846f04f2 0x82439684bb0fde)) (q (w 0xa340c9405d8376 0x59e13e819281bb 0x55419785710739 0xc6c02082bd074e) (w 0x68c317861f024e 0x18820c9c7cd01fa 0x64e2f9819301ae 0x172c3e680d70ba1))) (q (q (w 0xc4410c41b58382 0x1f3402986288387 0x82410786210be6 0x8661ec879883fb) (w 0x17f20fec1fd0bf9 0x6d40fe80ed81da 0x17f410485f3041e 0x17f410785c8836b)) (q (w 0xe1c1f784a683fb 0xf4424d836b05d2 0x11642598481108e 0x6d622281b50bfa) (w 0x6d408e86bf0bb5 0x8242f980ed01fa 0x17ca076c1fd0bfa 0x83407682090446))))) (q (q (q (q (w 0x10c402540ed8bfa 0x1c6c2d741b58646 0x47425d86a683fb 0x17cc0ac81af03fa) (w 0x1164001883102b6 0x1cb4075804104da 0x6d42f583430c2a 0x109c0fa87ae8007)) (q (w 0x12ec140869b03f6 0x3b4001879082b7 0x79c2f940038bfa 0x166c4238690836b) (w 0x176c22284b30902 0x153c11185090ae2 0x1042f987ff074e 0x79c07e81a30636))) (q (q (w 0xd0c00186090c2a 0xe3c8832d0bfa 0x10407e81a302a9 0x185403f81270c12) (w 0xc3c880990be6 0x59c33d40998686 0x1dd20b3c1bb09c2 0x9441741f5867a)) (q (w 0x100c1e2815502ee 0x96093831b0082 0x90403f83b30c2a 0x7d431485550462) (w 0x59c2f987910686 0x3b400180a10132 0x3ac2f540998bfa 0x17f400180a30132)))) (q (q (q (w 0x21c16d40038f22 0x15240fc81c28133 0x50428085070c96 0x20c04584d109fa) (w 0x56c30540a18082 0x17f41d9807f0142 0x4b418d800301da 0x1882050c12707b6)) (q (w 0x190c1ee40a38006 0x7e4032840d0386 0x1d2424f83930756 0x644012857b0c96) (w 0x10418d8443024e 0x8c412083db025a 0xecc05080a30aaa 0x16fc30881a8804b))) (q (q (w 0x70c1ba82030143 0x414032806d0082 0x17bc309806b0bc6 0x282096c31b0132) (w 0x4b42a584ef0e0a 0x184c03585e3020a 0x28618d80990bde 0x74c0d981af103d)) (q (w 0x139c27586a509ae 0x17bc13f80a10162 0x71402980990c26 0xc6c22181270152) (w 0x116423486210082 0x64c01280ed0bfa 0x2660e280030152 0x1884029815b0c25)))))) (q (q (q (q (q (w 0x26403f80a9038a 0x64c01280ed0bfa 0x960e280030152 0x176408984bb0351) (w 0x15542c982430b6a 0x185c029861f07b6 0x64c09380250c0e 0xc07685fd0152)) (q (w 0x45c0224025838a 0x17f40128152808b 0x18a41a580d6804b 0x90c07482a68133) (w 0xa042aa85b70452 0x54c30486c90b26 0x3b409387cd07b6 0x9405180990bfa))) (q (q (w 0x12941e74025838a 0x1d40a287470596 0x1b3c114842903ba 0x18241ea80fd00ae) (w 0x23c05b805d0c2a 0x15e0dd844702a6 0x6ec223809d00b9 0x1dbc02b862880bb)) (q (w 0xd9c3a4859080af 0x92c18d85dd107e 0x1bac0ee8617023e 0xf6c2e580070696) (w 0x15c305862f03ce 0x6ec3b780dd00ba 0xc01285f3088e 0x180a001c5fd01da)))) (q (q (q (w 0xf6c21f857b0c96 0x8d4035871c800f 0x25c0018622804b 0x15e0ae86208007) (w 0x1761b5836f05d1 0x123203ac0750bb5 0x6c434240978346 0x2761ba81f28133)) (q (w 0x10d2050c213072d 0x28e079823d0082 0xb84288826f0275 0x9ac0db40b781fa) (w 0x3761a485c881af 0x11ec11040e98c46 0x3b625684ab07ce 0x7a2096c26f0b19))) (q (q (w 0x8e209dc1ed05fa 0x149c28e814f0876 0xd6a0a0c1270362 0x62c09841458482) (w 0x11540a0414f86ba 0x11141ae82488283 0x2ee05d849882b7 0x954053848107a2)) (q (w 0x57610b84c1088a 0xdec24088570bd5 0x5042bb839506e6 0xc6c0ad815d0be6) (w 0x1efc33486290bb6 0x1824074800308d2 0x18a422286868283 0x5063048141042e))))) (q (q (q (q (w 0x56e1e48843078d 0x38c08b87410e25 0x1a8408f80a082bb 0x164407b87490bb6) (w 0x16dc3a087a30e26 0x56a050c3db038a 0xf6c0ae80a10d92 0x50418d8217029e)) (q (w 0xf22050c0e90c12 0xfc2c4414f8d92 0x8a40a785b70e82 0xc6c30482170aaa) (w 0x53e0a083db01d2 0x53c0848111004d 0x18240a0840901d2 0x172433280a10be6))) (q (q (w 0x2861678668804f 0x2820a0c2c70619 0x8ec43f414f88d2 0x68c367829b05c2) (w 0x57623585f282b7 0xe820b3c31b0ca5 0xa5a0bbc1b1024e 0xb411484751026)) (q (w 0xb60ef843303b2 0x1d24114835d008d 0x1da023c3db000e 0x11c08f802d07e2) (w 0x176c2cd85910a6a 0x199418d8477107e 0x172407485b70086 0x1f342f983db0346)))) (q (q (q (w 0x12d40ad402d804e 0x166429a864b0cfe 0x3fc0d3859b0b22 0x10fc07483db005a) (w 0xb600180270f7e 0x1f3430a84770d41 0x9c074834b005a 0x1f342f9402d8b92)) (q (w 0x9c2e4802d042a 0x11a40b38668805b 0xc07480270f7e 0x5c2016c02d0bd6) (w 0x86441f40438966 0x201c28482290b36 0xc01381a30ffe 0x176a023c0e90636))) (q (q (w 0x5bc389859701f2 0x57c3cc835d07b2 0x17ac42086e1109e 0x9340d1831b02ce) (w 0x9c07485f30d8e 0x185425984810006 0x14203bc02d0c52 0x5cc0b4805d009e)) (q (w 0x93c3cc83e50936 0x17ac08085b71082 0x59c2ed802f007e 0x9c0748099008e) (w 0x12cc24084450006 0x1dc01686290c2a 0x9e0a785c90f7e 0x14ac1b1864107e5))))))) (q (q (q (q (q (q (w 0x135436082df0656 0x2dc170823b07c2 0x115407e87c901ae 0xb60188035011a) (w 0x16540b5822b0fa5 0x149c27785090c82 0x15dc2b585710a6a 0x23422a803b005a)) (q (w 0x15dc05b402d8346 0x2cc21a84ef0476 0xb607e80d7005a 0x1582017c1e7004d) (w 0x1ad425c83830e6a 0x116429285070606 0x68c0018027011a 0x4dc3f2854a8077))) (q (q (w 0xe0c07640338066 0xfe13482950972 0x149c27782070166 0xc013808d08b2) (w 0x1c1c1a8837e808f 0x16042d888210466 0xadc023854b0ac6 0xe3c038832b0c66)) (q (w 0xedc1ed808d0146 0x9c0d180330082 0x1c7c3c940338006 0x68c01380330046) (w 0xc4c096402387b6 0x1e4c41080970276 0x151c2ca84b50476 0x192c0c7864509ae)))) (q (q (q (w 0x133427384e509d6 0x23422a83b30046 0xf6c0d180270006 0x1d8c17c812c8047) (w 0xec1ee881d012e 0x190426b8595096a 0x13b42bd864b0c8a 0xecc27384e509d6)) (q (w 0x104001808d08aa 0xce1ed81a3004e 0x166c3e582d10801 0x1c4023832b0ac6) (w 0x23405181a30082 0xac41ed8003004e 0x4dc01f83be8077 0xcc05984cd0076))) (q (q (w 0xedc2f580230562 0xc0468459087e 0x8e0d180270082 0x38c07982610bb5) (w 0x18c1b681e08067 0x47c09b81330452 0xcc0aa879d0e8a 0x1ef201dc08d00c2)) (q (w 0xf741b9813b04d2 0x9c001808d08aa 0x190426b881d0f26 0x214374403f8c8a) (w 0x13e1a08622808f 0x18401980230c51 0x17cc27380b10166 0x1040018621011a))))) (q (q (q (q (w 0x9c31183470c2a 0x139401f84ea8067 0x18a425f803b099a 0xcc2bd81a30046) (w 0xc31085f30082 0x188c1a38615004e 0x1b72011c04f0c12 0x4a2019c3ef070e)) (q (w 0xee0f6813b0836 0x1201fc1470541 0x9a41b984ad0782 0x1914320803b07ba) (w 0x39427384e50af6 0x17cc109844708b2 0xc23a808d08aa 0x1621f80270082))) (q (q (w 0x160403484ef0999 0x23422a803b0276 0x76c08784e48077 0x1841348381099a) (w 0x2e421e82ad0b4a 0x18542ed811504a6 0x111c2628213068e 0x115431180230be6)) (q (w 0x1460018027011a 0x1860cf81231031 0x61c16c82b50d45 0x16dc33d831f0312) (w 0x84c1e382ab054e 0x8c2f984c50082 0x9c31183470c2a 0x1d043c9800480c7)))) (q (q (q (w 0x18c086811b0bd6 0x151c030803b04d2 0x1394275864509ae 0x11643ef80270006) (w 0x84c2078629087e 0x13141a3861500a2 0x1631180230be6 0x14072803d0099)) (q (w 0xd1c10986150082 0x188c01185f3098a 0x1440018027011a 0x1631183410c42) (w 0x1e8a011c5f3005e 0x19b4011402f87b6 0x141c780270152 0x11f4327403b859e))) (q (q (w 0x182201ec37506be 0x1401d83b3005a 0xc013808d08aa 0xd32016c5f30fde) (w 0x2a4016805187aa 0x9c1968005071e 0x18541a18620805b 0xb601d802d00c3)) (q (w 0x1d5c134803f0a99 0xd3c1c2845f0bb6 0xc540a082e900ba 0x1e9438985b70632) (w 0x213c1e8879907b2 0x17ac0d188410dc2 0x3f404684550be6 0x18400286090c3a)))))) (q (q (q (q (q (w 0x120400180270076 0xcb41c780a9069a 0x9c01d8061000a 0xfc02887ee807f) (w 0x17cc01380a90966 0x1841968005071e 0xee01d802d0c52 0x8c2ba832d05c9)) (q (w 0x12040b8884f1082 0xec1ae86290966 0x111c002838f005a 0xba2002c4590be6) (w 0x11141e8849b06b2 0x182011c4810966 0x2a400281c500a6 0x14c310402d804e))) (q (q (w 0x9c0548005038a 0x31438c881a8077 0x1040fe4037806e 0x4742ed80f5007f) (w 0xc0d881c500ba 0x12cc019802d004e 0xec1a0862308b2 0x3f412d4033800a)) (q (w 0x126c30483730452 0x188c019824902e2 0xec1a084b30902 0x11140138459005a) (w 0xce0368036805b 0xde04481370789 0x19142d780ab03dd 0x134c28084ff0d4a)))) (q (q (q (w 0x16ba01dc0410362 0xf8c00740518e2e 0x131c29c83ad0756 0x146401880350afe) (w 0x11040d885af00a2 0xd8c249400f824e 0xacc1ed83ae8063 0x131c0a285390062)) (q (w 0x15fc2d8843b03de 0x144c28c851d0c8a 0x188c09384410362 0x3c0368415068e) (w 0x115404684190656 0xb3c016862900c2 0xc601380050006 0x7bc29083db0aa5))) (q (q (w 0x1b401881cf028a 0x6c420c832b001e 0x49c01686290882 0x1840468455000a) (w 0x3e0018027059e 0x19403682af02a1 0x1a9426b86f103a6 0x7bc29085230a4a)) (q (w 0x18a422081b10766 0x188c0028127005a 0x1840468455068e 0x3c0018027059e) (w 0xcdc2d183348063 0x51413b85130c82 0x142029c13708aa 0x1002031c06d006a))))) (q (q (q (w 0xfcc1ed82cd05d6 0x19042bf8595013a 0x1442898519029a 0x18c02980650b5e) (w 0x2340078031026e 0xecc030862308aa 0xd1c01380030362 0x14167802d0c52)) (q (w 0x13c410f8516801f 0x20404480090002 0x2bc35c80cd010a 0x146c27684f5016a) (w 0x6c4217824306ce 0x3d4002806b0006 0xc60168629004e 0xc601881790c45))) (q (w 0x1b7a029c02d0c51 0x5dc01b8065033a 0xcc020803f024e 0xc30a81b101fa) (w 0x18240078005004e 0x3780a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(1,16711999542),(2,16711999540),(3,229256563490852),(5,1261025489527685125),(7,16711999689),(9,68726389399605),(10,846777897163235461),(11,139103321989303),(13,5192905983371837441557511305314479),(16,56628540252182),(17,1139547609889358012),(18,35737684910105),(19,16711999512),(20,9261301457382376915087),(21,106115154485383),(22,16980582631),(23,1657393388859031569),(24,136904700510237),(25,2693463353031783555077),(27,136904701378657),(29,35666005150993441362288665),(30,37783211994024354503123024),(33,9335174032860554969308),(34,62871263752303636082950277),(35,10330469445491778330632),(36,19647258394216945212899348),(37,1126036810470269087),(38,9445602261634589638672),(39,16711868512),(40,1955580065539952902152),(41,16711999612),(42,9335016371683049512985),(43,136903560593591),(44,11363716796102272516101),(45,292182261426435133267654123539),(46,139103053660317),(47,202863116861448),(48,16710811720),(49,238718269719232517),(56,1918587496001439842308),(57,15089999637986056552494),(58,99515802632220),(60,9076811500296479367325),(61,63145470000283397705507921640647303197),(62,14020088509751603200059),(71,16711606425),(72,1787976884513071108),(74,9335052387280023371806),(76,436884901674262557),(78,12618104424505784590358),(80,13489864728),(83,9335151485721333112980),(86,1711436585126035507),(93,42540427933790803450366594580787437717),(96,1261055726567235591),(97,32071479521656860513864413860519354508),(99,995397782834733202),(100,11806335077677747380245),(101,9445768899768740126880),(104,633892100386920383311192031389),(106,6287762396230307252567782931447812),(109,232759023736076107084845989908),(110,16711950360),(120,463918595274367001),(129,28412966742131483441569812),(149,255041944922882352690147565590),(151,1139547607271923893),(152,85770296369245),(158,11437445232199360462895),(159,51509674140275880401838574466934915076),(161,4058720585516493291552),(162,37781182613461273455771652),(169,16711606296),(171,2324550991755692310558),(174,9187325323304106098740),(176,15237433991081509568534),(178,8389042205),(181,11806479192864883712025),(182,1351821),(186,292173496603584993958035767328),(188,16711950422),(189,12618036865012607426579),(191,202315508604967),(192,1153060607727427743),(193,29319919527919614054105110),(194,130868618288730361081012232),(196,9445602261634188107936),(197,990898033041580185),(203,14906410399176231149600),(208,4612208486566060204064),(212,77378373727311666556936337),(213,106115355779217),(214,309520072655047512639608119328),(218,53332085735449),(224,1121498024322269208),(229,8389599287),(230,18135842811238431282331656),(235,3023207),(236,846777897163456660),(241,15090697708020980457492),(248,126035128903311657187844116),(251,74357129229051205103542439),(253,855785096552431766),(256,169881459154997),(258,12617996332615759814681),(261,1711436585126035516),(274,138001260150965),(281,1540282755446136851),(291,106115557081245),(299,77378373745327715944538272),(300,240188478467435059386320781341),(301,3579091728801162821664),(302,77380513720766502276628640),(306,1121496924475875481),(313,4095641104608263618604),(314,24181209932196912868524040),(315,169328817659957),(316,869295895434641574),(317,12953575596),(321,196819494297679),(322,59380540563509),(324,202317388062737),(325,12819202207),(328,1126035160665809055),(335,12986944728738600034321),(348,13208400238163494821961),(352,31133160660864922755940356),(353,29319845718411576177057817),(354,69520355899816578129444998),(356,240188780588128432159266676761),(361,139102114029751),(362,1540298698364862486),(363,13208400242012120989751),(366,10330613560679854186513),(368,15054128499941815541792),(376,4612172457769041109017),(378,15237474527328594223135),(379,4280036467407403032595),(381,202317387915312),(383,3320765255824928448516),(384,2693440828436576935956),(386,131407076188334),(387,16712114228),(389,11437512807084491972630),(395,563003834659053616),(402,1153060608801169580),(412,28412966809682178847457300),(413,13208400242012121096262),(415,7895909108658213396501),(427,55617340025839021009141783),(434,1585320400316006429),(436,4575211414528572620828),(443,162732083298340),(446,12986944721041146249247),(454,232759023736076107085114449942),(461,309517654397566396360810561565),(465,1387177408264028205),(472,195721458909220),(477,2393579378500882581724951430348822),(478,3800421132487614677014),(481,37783433305411991298613273),(482,2693463346434713788438),(485,309521886338974382107604000793),(486,8301904131263621701780),(488,139104932700348),(498,139104932561068),(501,1657381293090275375),(502,202318528774189),(507,4612122918173677158432),(514,15053106167432971141196),(516,16711360598),(520,762648444787428120956248711221),(527,126035018231867610875183154),(528,9445872512247319167157),(530,37783433390982036237852701),(533,8120623157),(539,75566350228087963141791897),(540,8389599350),(548,10330613578273650843665),(549,1126036811141275807),(550,8389599319),(562,1010278768699956877495216898077),(563,7932969250889076744342),(566,991350),(568,121),(569,196267188125728),(577,9335174019662991507486),(584,4612122911576070422557),(586,15385147571205036466236),(587,35666890761363059643039776),(590,12618009843414641926169),(592,12987070831176628543513),(598,140753462083774),(599,106115557081140),(600,139101174472756),(612,9445872477612233072813),(613,218254266122244),(614,10330568534580795744276),(616,222652312633348),(619,3481897),(620,1445708812874547232),(623,176478864670768),(625,1153060608667033781),(628,3449113),(630,3514649),(631,3547417),(633,2892061),(635,3547421),(636,9445859000901500125390),(641,28412966863738020437475350),(645,217707194990636),(647,139104932970718),(654,3547445),(666,3547457),(671,15237447501881062907935),(674,3449161),(675,3481929),(676,3514697),(680,217709342736460),(682,8389099573),(691,1396163716931960851),(692,208915598884924),(700,77380440041904638726308024),(701,3416421),(702,9335174019656951717910),(707,28412966787176825497002004),(713,486442088486084625),(714,3481969),(719,12986944727637813633049),(720,12618036865012607639574),(729,3121511),(733,140744938217535),(751,8486204919017993150497),(754,7140200491430302523509901852147741),(760,84628017354219986402648089),(762,3320765255824928448549),(767,136353804632183),(776,141295566651456),(780,1441187618577834016),(796,12618036868861838114889),(797,31133418946815949248544841),(800,3383639),(802,3383607),(803,2547993),(804,292172589650934328110566522900),(805,3416445),(806,3121505),(810,1012738319646841568709541150724),(811,2951807853052454813704),(812,139104932954332),(817,9445872511699777994909),(819,10268639304),(820,8053653528),(823,141303955292224),(824,1139547611298758844),(825,139102986444981),(826,292183169190877664491052728342),(827,9445859000900493254815),(830,292183169190877664491053039648),(831,3514721),(836,1842001386330562566),(842,16980549684),(844,9445602261634255151257),(845,855785096552530070),(846,1441256888481480736),(847,86321931657268),(850,3416373),(854,139104932921528),(857,3383655),(858,2140070034721686568964),(859,4612122907727444049949),(861,131407076245671),(862,10367565622014466637846),(864,175926223011872),(867,136901613223960),(868,17249017920),(869,2531625),(873,3579082721602243395592),(877,31132238211059700178616342),(880,139100905971886),(881,3449129),(882,309521886338924840862301519904),(883,309521886338924839761984585760),(887,1873550777609060384),(889,2810167),(891,66497856883338167377436820),(892,309520072655047512638869700640),(894,37783211944473762277589024),(896,9445859002550767567054),(900,1477234008990990353),(901,1477234008990990361),(902,14020088509751603462227),(904,9076874545743393079471),(905,3984933619668022067232),(906,11437373174605322436639),(908,2531609),(914,9335065917328211706009),(915,3578997151559720312852),(916,109960827248721),(920,12987070831177568067609),(923,1153060609338491070),(927,226503757889568),(928,1179697),(931,1121500773102297223),(932,1878069771338743844),(938,1153060609338237118),(939,224306882363473),(941,248),(942,3023129),(943,9150454357554480742416),(947,202318528774192),(948,106115690315806),(949,139102650900639),(950,11879620740),(954,139103120662711),(956,1585320401323008032),(957,1261048029985841174),(958,195721459195972),(959,14020088509750529458235),(960,1126030763626258622),(961,1139544861982597308),(962,1135012121739755550),(964,1585320401457225760),(969,162730942341125),(970,93696104699460626340372505),(971,14967037982),(972,139104932954300),(977,1657384043010195473),(979,4058720595962860273696),(980,20771581045703950444968154482511970326),(982,1585320401457348681),(986,1842020078028251140),(987,56826890376898315890425389822840610820),(990,139104932839614),(991,16710811672),(993,1126036810940031166),(994,1878091762712281180),(995,1603345246266908708),(998,8389140533),(1004,29319845718422571293335581),(1005,11363757332347545362452),(1009,991319),(1015,136904768495797),(1017,10330469431197724491796),(1021,1126030763625996460),(1024,30830929165428868883472390),(1025,4612176960270029504558),(1029,15237433991081509568537),(1034,11806353092076257017881),(1036,1333105625097601049),(1044,27203708975713964821717036),(1045,13208422764408774385702),(1052,7121289988698641997972),(1053,1153058958460068023),(1058,233653603762224),(1065,3800466176182080241686),(1066,35666890761360860283920409),(1067,1126036810940031135),(1070,1008928926910218396),(1071,309520979644560129890420490272),(1074,126456051982423),(1078,1139544860908855453),(1079,136904835907737),(1080,1914090321282146352),(1082,8818399452329718177942),(1084,176487521959984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743184,get4 s2743184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x51201fc04100a1 0x3ac01f83c500ca 0x9da028c1b1010a 0x14627380510d4a) (w 0xb72034c00f0c29 0xcc2db85eb00a2 0x6c40718113020a 0x18c028877a80ef)) (q (w 0x1460d8808501d6 0x164c15481ab0b6d 0x121c1f883db048e 0x1e5c0258287095a) (w 0x176c03b80510bd6 0x1425d812700d2 0xdc01380530006 0xc6310804f0062))) (q (q (w 0x15541e282f70289 0x6c40198441011a 0x1400180270062 0x1f6a007c00f0c2a) (w 0x2062019c0af0e32 0x67c09083a30d96 0x8c403286b4806f 0xec01b8063007e)) (q (w 0x23422a81b10aaa 0x1400180270062 0xb43148069001e 0x100417682728007) (w 0xc312400587fa 0x9e09c8376801f 0x17ca016c2530be5 0x11040f840318426)))) (q (q (q (w 0xee1af8496806f 0x1b9201fc1bf0be5 0x17ca025c47d06be 0x2426840518422) (w 0x2d406780890102 0x13bc27b8197015e 0x55a004c0f30a6a 0x1fcc0cd821d01b2)) (q (w 0x684004816b0532 0x13dc06684ef0a6a 0x17ca004c23d01e6 0x8242f9405383ba) (w 0x19612285f280c7 0x17ca034c2510be5 0x6ec2f9407783b2 0x2260de85f28103))) (q (q (w 0x17ca04bc25f0be5 0x13242f94015802a 0x2ae37085f28147 0x17ca05bc4210be5) (w 0x19cc2f940b988ce 0x13602685f2818b 0x17ca06bc7470be5 0x3442f940d98dee)) (q (w 0x3963f785f281a3 0x17ca074c7250be5 0x62c2f940ed879a 0x32e06585f281ff) (w 0x17ca080c3570be5 0x20e42f94105825e 0xae01585f2821b 0x17ca087c2250be5))))) (q (q (q (q (w 0x138c2f9407580ea 0x29e05385f2822b 0x16208dc00f0c4d 0x68c36d405980da) (w 0x4861a38626823b 0x4a636080370a59 0x36403b835d0f89 0x1dc114800680ef)) (q (w 0x68c248407787b6 0x4b6205882a81b3 0x1092039c22d00e5 0x46a097c407082a) (w 0x191c3bd413388e2 0x50622286708277 0x18b20a2c23702e9 0x113c23641478812))) (q (q (w 0x17541218604829f 0x5560cc83ea82a3 0xde1218367006d 0xca0abc36104b1) (w 0x3d4121806b011a 0x78c06086888067 0x1acc19d833082b7 0xde41f482bf0c82)) (q (w 0xf7c386885482bf 0xdec3c4864d06c6 0xe6427980cc82cf 0x4160318104819b) (w 0xfea021c4570085 0x5fc096416b8626 0x5c62388120825b 0x17240b9c3490c4d)))) (q (q (q (w 0x18520bbc42b02eb 0xd0402a418b81e2 0x5dc31380a903ca 0x3c409940558856) (w 0xa9c051827a82ef 0x130c08c805101d2 0x188202ac0550962 0x185402a85c902ee)) (q (w 0x53c31340a382e2 0xce2051c0a30682 0xaec16b40e9811a 0x174411b86c0829f) (w 0x3dc1cf41718b8a 0xd40e640f78642 0xb9c1b8403580da 0x21c4275417785c6))) (q (q (w 0x1c9c18080b5076a 0x2d607e81a30082 0x1e0a053c695014d 0x1a5425880c505e6) (w 0x16dc3a0802e831f 0x27c14080b8805f 0x27e31081cb0bfa 0x12040c780bb014d)) (q (w 0x18a434a84b1096e 0x189a04fc051013e 0x27e04f8621068a 0x144143876d0545) (w 0x11205cc10d0212 0x224087822701be 0x10042de875f061e 0x1d242b6859101ee)))))) (q (q (q (q (q (w 0x144151819506ce 0x16f2022c3db0212 0x1dc06185910f46 0x2f41ed80450bc2) (w 0x18c405c80150032 0xa8c0ca810d023e 0xa1c15384b70c52 0x27a00ac10900a2)) (q (w 0x21bc07240198fc6 0xf6c1cd40458006 0x29c19081a50c52 0x44408b85e10b7a) (w 0xdec044825701c6 0x18c404f80150bda 0x4340768051008a 0xd9c3a486ee80ef))) (q (q (w 0x18c404f837b01ce 0x31c07f40a787b6 0x29c2f0811101a6 0x17b4086811f02da) (w 0x11403b8611002a 0x3b41498089007e 0x540ae8626802b 0x18a4226809e802b)) (q (w 0x5600c8014807f 0x116311837b0bd5 0x18a403bc4390c4d 0xd242ff80150962) (w 0x82a044c09f065a 0xa7c2b6864b07b6 0x114053c5b70262 0x8a404f86230bb6)))) (q (q (q (w 0x45c2588629005a 0x22402886990556 0x2e600a806904f6 0x176a05dc4390c51) (w 0x12b41b98623014e 0x9ec05c81ab030e 0x1a40168229095e 0x54258862900ca)) (q (w 0x113431340658112 0x542588629013e 0x189a032c0650976 0x19603280a902a6) (w 0x19400a84b1007d 0xecc25e80ca802b 0x15405d403f8232 0x27c228803f0bfa))) (q (q (w 0x114403b403f82e6 0x13e202ac34b013e 0x63c0bb885d016e 0x12c425b80c50902) (w 0x1a7c02880550c52 0x5600a803f0766 0x189c04f845108d9 0xfc1eb80e4807f)) (q (w 0x46a00ac0150766 0x1f0a00ac0150032 0x195a00cc4bb04ba 0x21bc356403f8272) (w 0x1463148003042e 0x46c04780130bf9 0x1460288469002a 0x58202ac0370ad9))))) (q (q (q (q (w 0x3bc2e940658126 0x12dc08a406981f2 0x22621681f680ef 0x1c02021c4450085) (w 0x44c0d440938006 0x29e228815e813f 0x59a05bc35f0359 0x49406a40b981d6)) (q (w 0x2f60b188288177 0x1b4058800d03a5 0x173c028860e801b 0xfa40b5406d8006) (w 0x9c13580ba8187 0x135c0f58567027a 0x114c28985190c8a 0x12013c1390362))) (q (q (w 0xbc403e847d0246 0x10fc1ed8569000e 0x1654296864b0346 0x8f407986c10a62) (w 0x1961bd8064800f 0x182405180170bf9 0x173c0a785c6802f 0xca402c87b680fb)) (q (w 0xdf2051c639083a 0x21d43fd40bb862a 0x222063c159051a 0x7ec34d8781060a) (w 0x1de2044c431018e 0x56c17040c786c6 0x1d5c40086548197 0x10da069c3150632)))) (q (q (q (w 0xa604d80e10052 0x1dfa04dc7850c09 0x2240ff40d58462 0xfdc2e8408988c2) (w 0x179a06fc5cd0b8e 0x1a603485d701ce 0x1f1a070c1850aed 0x3bc093844308e6)) (q (w 0x5041ec87970452 0xd7431486590086 0x13c08d86270f9a 0x9f400d40438c4e) (w 0xd0c2bc401b841a 0x111422d8003041a 0xa142fe404f8982 0x46c32c83d9009e))) (q (q (w 0x13e021835d0c12 0x29421887110589 0xc044883b095a 0xa0410684bb08b6) (w 0x10c435d84a88113 0xcf4052c69b03f6 0x8341408089070e 0x22625d845b0006)) (q (w 0x2242fe80130c51 0x1824076c0030c4a 0x10e3138043009e 0x19da027c0510c11) (w 0x4d402f40ef88c2 0x182202fc1550332 0x3ac07e85eb01de 0x21409d879481df))))))) (q (q (q (q (q (q (w 0x17f40d884530272 0xc31280ef0bd6 0x2243b584b30902 0x382042c32d0f7e) (w 0x167c044c0b50346 0x10431280ef0c12 0x2d625984810006 0xf9c29a869d0e6d)) (q (w 0x3861cf87a70aee 0xcb404280b50f7d 0x3f4044408581da 0x10431286090b3e) (w 0x2d626c81708113 0xcb404280890f7d 0xd0431186150006 0x17f2021c6270086))) (q (q (w 0xd0c3134085811e 0x80420840438086 0x120422280030c4a 0x4a2044c5fd0966) (w 0x8d41c6408f846e 0xfe414e40ed81fa 0x7240e3839d0f8e 0x15ec20f856b015e)) (q (w 0x1574320853509de 0xd541a9809d0ac6 0xe94221845106d2 0x27607680fd10a6) (w 0xb04277851d0019 0x1074194832b0aee 0x2740c186750732 0x36221845101fa)))) (q (q (q (w 0x74204ec4df0539 0x139435286410b42 0x1ea2058c0b109ce 0x12542b640ed90be) (w 0x3be18d83950c76 0x96a079c43706e6 0x4bc33e40f786e6 0xfa07fc0f906ce)) (q (w 0xd9c373403f8576 0x1af2084c4410486 0x1b4a086c5f1011a 0x60404a410f8082) (w 0x2560f2837306f6 0x189a088c0430699 0xf9c0a14113809e 0x3dc3de850f04d2))) (q (q (w 0x189c0888113046a 0x3dc07c860881ef 0x176c313811100a2 0x36a07bc1110cce) (w 0x296052822900fe 0x128206dc0f70c45 0x172c317831b00aa 0x1560218147067e)) (q (w 0x3de2e780330c69 0x43407485bb0c91 0x37a074c06b011a 0x3a42e8824306ce) (w 0xc07b82bb0976 0x234095861281bf 0xd9c05a40e98066 0x3dc06f80e90ba2))))) (q (q (q (q (w 0x1b205ac31b0006 0xc6c001863501b2 0x37e12186b681b3 0x264074c0510c26) (w 0x1f204cc627016a 0x11ec1f3848f0b66 0x3bc1b987c3095a 0x90c1b384bb050e)) (q (w 0x17442e285c10882 0x39c02780d90006 0x219404c80f501f2 0x189c00180db00aa) (w 0xaec07a810e80fb 0x9cc1ff409986ce 0xf841ef80bd0b2a 0x42437c857108fe))) (q (q (w 0x1442fc80f9073e 0xdd41bc80990b86 0xc6c220836701de 0x1f4300860502a2) (w 0x36c313800300aa 0x200c139812c80ab 0xf8435985950572 0x102c209847d08fe)) (q (w 0x1be437e856b0ae2 0x90c1b3839f0212 0x18bc18d80f50882 0x10c0a3862b0b96) (w 0x18d203ec6270006 0x9d204cc00301be 0xc6c15d806b0082 0x16540bf83b8816b)))) (q (q (q (w 0xde440182730d66 0xf841ef856b0ae2 0xe7c077841308fe 0xd9c084803b0df2) (w 0x2d42e884410486 0xc6c04c84510576 0x3bc1b980188133 0x110412183670502)) (q (w 0x177c2e885c50382 0x26407180f501f2 0x1f402a86270006 0x2a406c409981b6) (w 0x1c2408385be816b 0x26c2f785450052 0x1b041b9837b0a5e 0x8d415d800304b6))) (q (q (w 0x36c03e80b501d2 0x189c02a81e50132 0x2f42ca87668053 0x11fc1bc857107be) (w 0xec07f839f0df2 0xa422083670212 0x114418d80e9046a 0x1f404c80b50576)) (q (w 0x3ca014c62701b6 0x110412183670862 0x3e4034861304ca 0xc05a802901c6) (w 0x264028807d00aa 0xa62ed80db0c4e 0xce30b80330b8d 0x19c0378645027d)))))) (q (q (q (q (q (w 0x1b0404781450a56 0x181c07c81a10272 0x11440d8803300a2 0x185c31380030c36) (w 0xd9c12184410086 0xa406d861f0bb2 0x42c39481088067 0x83442b801908f6)) (q (w 0x16c403d4019851e 0xdc004852d0ada 0xdec2f480190c0e 0x11041b9837506f2) (w 0x2607a806b06ce 0x75406780110001 0x2fc28e84f709e2 0x11fc041808b010e))) (q (q (w 0x3b40668577082e 0x24398804b0786 0x189c2e3806b01ea 0x90c22080430c2e) (w 0xcc2fd808506ce 0x189c014861f0bb2 0x189a000c62301b6 0x2600082cf00c2)) (q (w 0x18d2008c1250069 0x19143de81ef0272 0x17c432484e504d2 0x189c00181b1011a) (w 0x120c2fc401980d6 0xdcc1bd80190c0a 0x66313800310ca 0xe641ce831502ad)))) (q (q (q (w 0x1924277817d0aee 0x17c4117823f0206 0x17f403582c9011a 0x189c00188650032) (w 0x14cc2bb85e48033 0xdd42f884ed09de 0x8d42fe82c906f2 0x19a200cc0a10032)) (q (w 0xb3c00c802981ea 0x119200cc0090002 0x22c04187b50996 0x294011403386ca) (w 0xa04106877505a6 0x19bc31480950c12 0x1ac313845d0006 0x14cc33f8032806b))) (q (q (w 0x1ac0d186c10092 0x19a401a82350022 0xb3c00c8029059e 0x1722000c0090002) (w 0x5940004009809e 0x4633f80ca8003 0x1b04297853309d2 0x188c00085da8033)) (q (w 0xa602186208003 0x400bc0170c51 0xc2c266861a8067 0x144c28d864509da) (w 0x1ac2fe808d0fb6 0x189c001802910ca 0x17aa019c0330486 0x1da40ff84310896))))) (q (q (q (q (w 0x1894058807f010e 0x79403580030082 0x834121844108ba 0xa430480170c2a) (w 0xce00080330c4e 0x189c01ac01300d9 0x5c31380510b86 0xd201bc0010066)) (q (w 0xdc2fc86270066 0xcc0a98001002e 0x200bc0250c4e 0x200bc01702ea) (w 0x62ed80170242 0x21b402e82d30111 0x43148609088a 0x8409940178c4e))) (q (q (w 0x14c41f388448043 0x98c1ec86c1064a 0x68c0a086590452 0x11400640258966) (w 0x3843aa8319051e 0x17f4012835d00ba 0x422b84b30042 0x4cc31181a301fa)) (q (w 0x189c31080170c52 0x12cc331400d8086 0x17ac22e8025051e 0x3404680870bfa) (w 0x18a400b800101fa 0x10c31386210c46 0x12042598410801b 0x342e48085004e)))) (q (q (q (w 0x18843148133088a 0x3600b80430c4e 0x185407880570bf9 0x189c31080030c4a) (w 0x3431383470086 0x36313800d01ba 0x5e14181d70185 0xb5402c808b0995)) (q (w 0x142c401848b015a 0x1104065839301aa 0xd8c051402186ea 0x5ec1f680210f5a) (w 0x190405385990ae2 0x151c277851d0c96 0x152c2a185410a92 0xc6c020870b00be))) (q (q (w 0x8622884410576 0x32008c4ed0021 0x8431140258f9a 0x189c014800f0c2a) (w 0x943138009001a 0xc0098624801f 0xbc00885988027 0x1b2404f85b701f6)) (q (w 0x182400985fd041a 0xa400680010c4e 0x4631380090c46 0x188411b80fd0031) (w 0x188c021800d0022 0x1e2006c00f0142 0x3c42fe845d041a 0x1852007c0030c4a)))))))) (q (q (q (q (q (w 0x24304800f068e 0x431380430c42 0x2142e44001801a 0x11c401280008013) (w 0x361b184048003 0xef420d841d0775 0x12007c2bb0272 0x163c36083990476)) (q (w 0x4e4405852b0ad6 0x47413788030346 0x1607e808d10a6 0xe4400680730139) (w 0x460008052801b 0xc1a009c0010061 0x404040198002 0x9600084b08043))) (q (q (w 0x1b1a013c001012d 0x405540298002 0xc600080c4805f 0x6d2019c00100e1) (w 0x402640358002 0xee00080d6806f 0x392020c00101a1 0x408040438002)) (q (w 0x1260008104808b 0x1d2015c0010055 0x403b404b8002 0x13e0008062809b) (w 0x52016c0010059 0x62c31040018002 0x182400085c8802b 0x1461a183d68003)))) (q (q (q (w 0x14fc2c3852b0191 0x14e138837b0586 0x139402d800b0065 0xdec029853f0b0e) (w 0x1c52029c0fd011a 0x7c00e82050de6 0x14c29f84e5008e 0x24a00ec45506f6)) (q (w 0x126c1e8817710ba 0x7e25984810032 0x1df414185f50f8d 0x3c401a404787b6) (w 0xa2c013802280a7 0x115c28784a90716 0x19a2013c4b30902 0x21e43cc405588e2))) (q (q (w 0xa44134802f102a 0x115c24081a30eaa 0x9e01383e70966 0x11c1d4840d01a5) (w 0x1d9c17d80c705fe 0x165433f87930182 0x1acc2bd86e309d2 0x14bc29885330c82)) (q (w 0x10fc05b852b0a5a 0x1cfa017c3db006a 0xdcc011880b0452 0x4e42f5857d004e) (w 0x1242fe801d011a 0x3f4238811b0eb6 0x7602a8623006a 0x1cc00687570e25))))) (q (q (q (q (w 0x23430c800510a6 0x3f4360821b006a 0x42002c1a3102a 0x84027803b0096) (w 0x9a411480050bfa 0xbc05b88150d82 0x18a421f800707b6 0x188c01a80fd003a)) (q (w 0x11c408d80550346 0x18541a3875b0032 0x5c2a840058eb6 0xc5c01c8091007a) (w 0xfc007843f07b6 0xa435687bf0c52 0xe940d1805308a6 0x188c18d84710236))) (q (q (w 0xb3c3ad800307ae 0xcb401a4007800a 0x1c2fe800900ae 0x14167875b0c46) (w 0x263ad80dd000f 0x1e3ad8179000d 0x46c02b80150bf9 0x11a40048007065a)) (q (w 0x1600282cf0eb6 0x165417d82ff0761 0x157c0a6814b0af6 0xcac11985030aba) (w 0x2c05780330372 0x2341ed80b30182 0x4dc05d8800800f 0x19417a8577093a)))) (q (q (q (w 0x1c27284ef0c82 0x3ac1bd80b9016e 0xa22003c43f07b6 0xf2a004c4490eba) (w 0xd9c1bd87d9082a 0x3600286088017 0x3431080510085 0x102006c75b0006)) (q (w 0xf9400f816f02d2 0x1b24012804d0062 0xc02183d7068e 0x1d6c00286090026) (w 0xdc0058006801f 0x114436480010012 0x188c16784690236 0xc02183d7068e))) (q (q (w 0x1d6c00286090026 0x18a41ed843f001a 0x4c40764007801e 0x12b4114802d06e6) (w 0x6240c6801b01c6 0xa0413c80450292 0x1c2fe80210056 0x188c0078629087e)) (q (w 0x2a400983d7068e 0x182436484570086 0x1d6c001800d0002 0xa) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h42 h52 h56 h63 h64 h106 h108 h114 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u127 := (R (R (R Z4123 u42 42) u63 63) u106 106)
  have good : Claims4 f s2743184 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1391,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4058⟩,⟨Z515,(R u127 Z1586 127),(R u127 (R u121 Z3132 121) 127),Z515⟩,⟨Z804,(R u101 Z1985 101),Z3509,Z804⟩,⟨(R u21 Z1144 21),(R u127 Z2414 127),Z3783,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1475 85),(R u121 Z2930 121),(R (R Z4114 u42 42) u106 106)⟩,⟨Z554,Z1647,Z3210,Z554⟩,⟨(R u20 Z894 20),(R u56 Z2031 56),Z3574,(R u20 Z894 20)⟩,⟨(R u56 Z1197 56),(R u108 Z2468 108),Z3861,(R u56 Z1197 56)⟩⟩,⟨⟨(R u20 Z161 20),Z1518,(R u57 Z2953 57),(R u20 Z161 20)⟩,⟨Z645,Z1785,Z3303,Z645⟩,⟨(R Z962 u17 17),(R u108 Z2255 108),Z3652,(R Z962 u17 17)⟩,⟨(R u121 Z1274 121),Z2627,Z3919,(R u121 Z1274 121)⟩⟩,⟨⟨Z459,Z1545,(R u127 (R u121 Z3037 121) 127),Z459⟩,⟨Z775,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3341,Z775⟩,⟨(R u21 Z1078 21),Z2333,Z3722,(R u21 Z1078 21)⟩,⟨Z1339,(R u56 Z2768 56),Z3958,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1424,(R u57 Z2918 57),(R (R Z4068 u42 42) u106 106)⟩,⟨Z520,(R u127 Z1592 127),Z3158,Z520⟩,⟨Z809,(R u101 Z1998 101),Z3515,Z809⟩,⟨(R u85 Z1166 85),(R u127 Z2427 127),Z3823,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1500,(R u121 Z2935 121),(R (R Z4122 u42 42) u106 106)⟩,⟨Z565,Z1656,(R u127 Z3259 127),Z565⟩,⟨(R u50 (R u20 Z899 20) 50),(R u57 Z2076 57),Z3610,(R u50 (R u20 Z899 20) 50)⟩,⟨Z1216,(R (R u50 Z2562 50) u52 52),Z3874,Z1216⟩⟩,⟨⟨Z288,Z1530,(R u121 Z2979 121),Z288⟩,⟨Z684,Z1799,Z3318,Z684⟩,⟨(R (R Z985 u81 81) u84 84),(R u108 Z2268 108),Z3658,(R (R Z985 u81 81) u84 84)⟩,⟨Z1296,Z2639,(R (R Z3929 u42 42) u106 106),Z1296⟩⟩,⟨⟨Z470,Z1553,Z3052,Z470⟩,⟨Z783,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3434,Z783⟩,⟨(R u85 Z1106 85),(R Z2354 u42 42),Z3756,(R u85 Z1106 85)⟩,⟨(R Z1362 u28 28),(R u56 Z2812 56),Z3969,(R Z1362 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1432,(R u57 Z2922 57),Z4076⟩,⟨Z528,(R u127 Z1599 127),(R Z3182 u64 64),Z528⟩,⟨Z815,Z2016,Z3525,Z815⟩,⟨(R u85 Z1171 85),Z2437,Z3827,(R u85 Z1171 85)⟩⟩,⟨⟨(R u20 Z149 20),Z1507,(R u121 Z2941 121),Z4138⟩,⟨(R (R Z589 u28 28) u44 44),(R u50 Z1728 50),(R u127 Z3263 127),(R (R Z589 u28 28) u44 44)⟩,⟨Z936,(R Z2191 u44 44),Z3617,Z936⟩,⟨(R u57 Z1239 57),(R (R u50 Z2567 50) u52 52),Z3879,(R u57 Z1239 57)⟩⟩,⟨⟨Z400,Z1537,(R u57 Z3013 57),Z400⟩,⟨Z710,Z1819,Z3325,Z710⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z2278 37),Z3665,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R Z1311 u28 28),Z2645,Z3938,(R Z1311 u28 28)⟩⟩,⟨⟨(R Z484 u42 42),Z1559,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64) u188 188),(R Z484 u42 42)⟩,⟨Z788,(R u37 Z1911 37),Z3446,Z788⟩,⟨(R u85 Z1111 85),(R Z2377 u106 106),Z3761,(R u85 Z1111 85)⟩,⟨(R Z1366 u28 28),(R u127 Z2850 127),Z4038,(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1441 u84 84),(R u57 Z2926 57),Z4105⟩,⟨Z543,(R (R Z1629 u28 28) u64 64),Z3206,Z543⟩,⟨Z822,(R u56 Z2025 56),Z3568,Z822⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z2458 u44 44) u64 64),Z3831,(R u56 (R u20 Z1189 20) 56)⟩⟩,⟨⟨(R u20 Z157 20),Z1514,(R u57 Z2947 57),(R u20 Z157 20)⟩,⟨(R u108 Z598 108),Z1771,(R u127 Z3296 127),(R u108 Z598 108)⟩,⟨(R u20 Z945 20),(R Z2195 u44 44),Z3632,(R u20 Z945 20)⟩,⟨(R u57 Z1251 57),(R Z2616 u52 52),Z3908,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1541,(R u121 Z3027 121),(R u1 Z408 1)⟩,⟨Z736,(R (R Z1843 u44 44) u52 52),Z3331,Z736⟩,⟨(R u85 Z1060 85),(R u101 Z2304 101),Z3691,(R u85 Z1060 85)⟩,⟨Z1335,Z2753,Z3949,Z1335⟩⟩,⟨⟨Z499,Z1582,Z3100,Z499⟩,⟨Z793,(R u37 Z1960 37),Z3465,Z793⟩,⟨(R u21 Z1131 21),Z2387,Z3775,(R u21 Z1131 21)⟩,⟨Z1384,(R u56 Z2875 56),Z4050,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1392,(R u57 Z2914 57),Z4062⟩,⟨Z516,Z1587,(R u121 Z3138 121),Z516⟩,⟨Z805,(R u101 Z1995 101),Z3510,Z805⟩,⟨(R u85 Z1156 85),(R u127 Z2418 127),Z3784,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1478 85),(R u121 Z2931 121),(R (R Z4115 u42 42) u106 106)⟩,⟨Z557,Z1653,(R u127 Z3241 127),Z557⟩,⟨(R u50 (R u20 Z896 20) 50),Z2033,Z3577,(R u50 (R u20 Z896 20) 50)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u108 Z2474 108),Z3866,(R u56 (R u20 Z1200 20) 56)⟩⟩,⟨⟨Z172,Z1519,(R u57 (R u50 Z2955 50) 57),Z172⟩,⟨Z647,(R Z1788 u33 33),Z3306,Z647⟩,⟨Z980,(R u108 Z2257 108),Z3653,Z980⟩,⟨(R u121 Z1277 121),Z2629,Z3924,(R u121 Z1277 121)⟩⟩,⟨⟨Z460,Z1546,(R u127 (R u121 Z3038 121) 127),Z460⟩,⟨Z777,(R u101 Z1889 101),Z3417,Z777⟩,⟨(R u21 Z1080 21),Z2343,Z3724,(R u21 Z1080 21)⟩,⟨Z1340,(R u50 Z2770 50),Z3959,Z1340⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1426,(R u57 Z2919 57),Z4069⟩,⟨Z521,(R u127 Z1595 127),(R Z3179 u64 64),Z521⟩,⟨Z811,(R u101 Z2000 101),Z3521,Z811⟩,⟨(R u85 Z1167 85),(R u127 Z2428 127),Z3824,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1503,(R u121 Z2936 121),Z4126⟩,⟨Z566,Z1657,(R u127 Z3260 127),Z566⟩,⟨(R u50 Z901 50),(R u57 Z2080 57),Z3614,(R u50 Z901 50)⟩,⟨Z1222,(R (R u50 Z2563 50) u52 52),Z3875,Z1222⟩⟩,⟨⟨(R Z298 u69 69),Z1532,(R u57 Z3001 57),(R Z298 u69 69)⟩,⟨Z690,Z1801,Z3321,Z690⟩,⟨(R u20 Z992 20),(R u108 Z2269 108),Z3660,(R u20 Z992 20)⟩,⟨Z1305,Z2641,Z3930,Z1305⟩⟩,⟨⟨Z471,Z1554,(R (R (R (R Z3073 u44 44) u52 52) u64 64) u188 188),Z471⟩,⟨Z784,(R u37 Z1906 37),Z3436,Z784⟩,⟨(R u85 Z1107 85),Z2365,Z3758,(R u85 Z1107 85)⟩,⟨(R Z1363 u28 28),(R u56 Z2813 56),(R (R Z3970 u42 42) u106 106),(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1433,(R u57 Z2923 57),Z4077⟩,⟨Z531,Z1606,Z3183,Z531⟩,⟨Z817,(R u56 Z2017 56),Z3563,Z817⟩,⟨Z1180,Z2439,Z3828,Z1180⟩⟩,⟨⟨(R u20 Z151 20),Z1511,(R u121 Z2943 121),Z4139⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1734 u33 33) u42 42),(R u127 Z3291 127),(R (R Z590 u28 28) u44 44)⟩,⟨(R u20 Z941 20),(R Z2192 u44 44),Z3618,(R u20 Z941 20)⟩,⟨(R u57 Z1242 57),Z2594,Z3881,(R u57 Z1242 57)⟩⟩,⟨⟨Z401,Z1538,(R u57 Z3014 57),Z401⟩,⟨Z718,Z1825,Z3326,Z718⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z2281 37),Z3666,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R Z1312 u28 28),Z2646,Z3940,(R Z1312 u28 28)⟩⟩,⟨⟨Z488,Z1561,(R u108 Z3090 108),Z488⟩,⟨Z789,(R u101 Z1939 101),Z3452,Z789⟩,⟨(R u85 Z1112 85),Z2382,Z3762,(R u85 Z1112 85)⟩,⟨Z1372,(R u127 Z2852 127),(R (R Z4039 u42 42) u106 106),Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u21 Z1449 21),(R u57 Z2927 57),Z4107⟩,⟨Z544,(R (R Z1631 u28 28) u64 64),Z3207,Z544⟩,⟨Z823,(R u56 Z2028 56),Z3569,Z823⟩,⟨(R u56 Z1191 56),(R Z2459 u64 64),Z3832,(R u56 Z1191 56)⟩⟩,⟨⟨(R u20 Z158 20),Z1515,(R u57 (R u50 Z2948 50) 57),(R u20 Z158 20)⟩,⟨(R u108 Z604 108),Z1773,(R u127 Z3297 127),(R u108 Z604 108)⟩,⟨Z953,(R u108 Z2201 108),Z3645,Z953⟩,⟨(R u121 Z1265 121),(R Z2618 u52 52),Z3911,(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z411 1),Z1542,(R u121 Z3028 121),(R u1 Z411 1)⟩,⟨Z747,(R (R Z1844 u44 44) u52 52),Z3333,Z747⟩,⟨(R u85 Z1062 85),(R u101 Z2311 101),Z3716,(R u85 Z1062 85)⟩,⟨Z1336,(R u56 (R u50 Z2764 50) 56),(R (R Z3950 u42 42) u106 106),Z1336⟩⟩,⟨⟨Z502,(R u127 Z1583 127),Z3105,Z502⟩,⟨Z795,(R u37 Z1961 37),Z3501,Z795⟩,⟨(R u21 Z1133 21),Z2389,Z3776,(R u21 Z1133 21)⟩,⟨Z1388,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4053,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1393,(R u57 Z2915 57),Z4063⟩,⟨Z518,(R u127 Z1588 127),(R u127 (R u121 Z3143 121) 127),Z518⟩,⟨Z806,(R u101 Z1996 101),Z3512,Z806⟩,⟨(R u85 Z1157 85),(R u127 Z2424 127),Z3789,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1482 85),(R u121 Z2932 121),(R (R Z4117 u42 42) u106 106)⟩,⟨Z558,Z1654,(R u127 Z3246 127),Z558⟩,⟨(R u20 Z897 20),Z2044,Z3578,(R u20 Z897 20)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R u57 (R u50 Z2490 50) 57),Z3868,(R u56 (R u20 Z1201 20) 56)⟩⟩,⟨⟨Z178,Z1527,(R u121 Z2973 121),Z178⟩,⟨Z648,(R Z1791 u33 33),Z3309,Z648⟩,⟨Z982,(R u108 Z2259 108),Z3654,Z982⟩,⟨Z1288,Z2630,Z3925,Z1288⟩⟩,⟨⟨Z462,Z1550,(R u121 Z3040 121),Z462⟩,⟨Z778,(R u101 Z1891 101),Z3432,Z778⟩,⟨(R u85 Z1103 85),Z2344,Z3746,(R u85 Z1103 85)⟩,⟨Z1341,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3965,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1427,(R u57 Z2920 57),Z4070⟩,⟨Z522,(R u127 Z1597 127),(R Z3180 u64 64),Z522⟩,⟨Z813,Z2009,Z3522,Z813⟩,⟨(R u85 Z1168 85),Z2430,Z3825,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1504,(R u121 Z2938 121),Z4130⟩,⟨(R Z586 u28 28),Z1658,(R u127 Z3261 127),(R Z586 u28 28)⟩,⟨(R u50 Z903 50),Z2170,Z3615,(R u50 Z903 50)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R u50 Z2565 50) u52 52),Z3876,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨Z334,Z1533,(R u57 Z3002 57),Z334⟩,⟨Z694,(R Z1813 u97 97),Z3322,Z694⟩,⟨(R u20 Z995 20),(R u108 (R Z2271 u106 106) 108),Z3661,(R u20 Z995 20)⟩,⟨(R Z1309 u28 28),Z2642,Z3931,(R Z1309 u28 28)⟩⟩,⟨⟨Z473,Z1556,(R (R (R (R Z3075 u28 28) u44 44) u64 64) u188 188),Z473⟩,⟨Z786,(R u37 Z1907 37),Z3437,Z786⟩,⟨(R u85 Z1108 85),Z2371,Z3759,(R u85 Z1108 85)⟩,⟨(R Z1364 u28 28),(R (R Z2832 u53 53) u63 63),Z3978,(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1436,(R u57 Z2924 57),(R (R Z4103 u42 42) u106 106)⟩,⟨Z532,Z1609,(R Z3184 u64 64),Z532⟩,⟨Z819,(R u56 Z2019 56),Z3564,Z819⟩,⟨Z1182,(R (R Z2456 u44 44) u64 64),Z3829,Z1182⟩⟩,⟨⟨(R u20 Z155 20),Z1512,(R u121 Z2944 121),Z4152⟩,⟨(R (R Z591 u28 28) u44 44),Z1765,(R u127 Z3293 127),(R (R Z591 u28 28) u44 44)⟩,⟨(R u20 Z943 20),(R Z2193 u44 44),Z3619,(R u20 Z943 20)⟩,⟨(R u57 Z1245 57),Z2613,Z3906,(R u57 Z1245 57)⟩⟩,⟨⟨Z402,Z1539,(R u57 Z3015 57),Z402⟩,⟨Z720,(R (R Z1839 u44 44) u52 52),Z3327,Z720⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z2284 37),Z3668,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨Z1313,Z2681,Z3945,Z1313⟩⟩,⟨⟨Z491,(R Z1579 u63 63),(R u108 Z3095 108),Z491⟩,⟨Z790,(R u101 Z1941 101),Z3456,Z790⟩,⟨Z1129,Z2383,Z3763,Z1129⟩,⟨Z1378,(R (R Z2855 u117 117) u120 120),Z4041,Z1378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u21 Z1461 21),(R u57 Z2928 57),Z4111⟩,⟨Z546,(R (R Z1632 u28 28) u64 64),Z3208,Z546⟩,⟨Z825,Z2029,Z3570,Z825⟩,⟨(R u20 Z1193 20),(R (R Z2460 u44 44) u64 64),Z3835,(R u20 Z1193 20)⟩⟩,⟨⟨Z159,Z1516,(R u57 Z2950 57),Z159⟩,⟨Z612,Z1774,(R u127 Z3300 127),Z612⟩,⟨Z954,(R u108 Z2203 108),Z3649,Z954⟩,⟨(R u121 Z1268 121),(R Z2619 u52 52),Z3915,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1543,(R u121 Z3029 121),(R u65 Z434 65)⟩,⟨Z757,(R u108 Z1849 108),Z3337,Z757⟩,⟨(R u85 Z1066 85),Z2329,Z3718,(R u85 Z1066 85)⟩,⟨Z1337,(R u56 (R u50 Z2765 50) 56),Z3951,Z1337⟩⟩,⟨⟨(R Z507 u106 106),Z1584,(R u57 Z3111 57),(R Z507 u106 106)⟩,⟨Z796,(R u37 Z1969 37),Z3505,Z796⟩,⟨(R u21 Z1140 21),Z2391,Z3778,(R u21 Z1140 21)⟩,⟨Z1389,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z4054 u42 42) u106 106),Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1421,(R u57 Z2917 57),Z4067⟩,⟨Z519,(R u127 Z1589 127),(R u127 (R u121 Z3144 121) 127),Z519⟩,⟨Z808,(R u101 Z1997 101),Z3514,Z808⟩,⟨(R u85 Z1159 85),(R u127 Z2425 127),Z3792,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1496,(R u121 Z2934 121),(R (R Z4121 u42 42) u106 106)⟩,⟨Z560,Z1655,(R u127 Z3258 127),Z560⟩,⟨(R u50 (R u20 Z898 20) 50),(R Z2058 u120 120),Z3579,(R u50 (R u20 Z898 20) 50)⟩,⟨(R u56 Z1202 56),(R u50 Z2560 50),Z3873,(R u56 Z1202 56)⟩⟩,⟨⟨Z284,Z1529,(R u121 Z2976 121),Z284⟩,⟨(R Z670 u69 69),Z1797,Z3317,(R Z670 u69 69)⟩,⟨(R (R Z983 u81 81) u84 84),(R u108 Z2266 108),Z3656,(R (R Z983 u81 81) u84 84)⟩,⟨Z1294,Z2636,Z3928,Z1294⟩⟩,⟨⟨Z465,Z1551,(R u121 Z3041 121),Z465⟩,⟨Z781,(R u101 Z1895 101),Z3433,Z781⟩,⟨(R u85 Z1104 85),Z2345,Z3752,(R u85 Z1104 85)⟩,⟨Z1358,Z2806,Z3966,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1430,(R u57 Z2921 57),Z4072⟩,⟨Z525,(R u127 Z1598 127),(R Z3181 u64 64),Z525⟩,⟨Z814,Z2011,Z3524,Z814⟩,⟨(R u85 Z1170 85),Z2435,Z3826,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,Z1506,(R u121 Z2939 121),Z4131⟩,⟨(R (R Z588 u28 28) u44 44),(R u50 Z1724 50),(R u127 Z3262 127),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z2188,Z3616,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨Z1235,(R u50 Z2566 50),Z3877,Z1235⟩⟩,⟨⟨Z335,Z1536,(R u57 Z3003 57),Z335⟩,⟨Z697,Z1818,Z3323,Z697⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2276,Z3663,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R Z1310 u28 28),Z2643,Z3933,(R Z1310 u28 28)⟩⟩,⟨⟨Z476,Z1558,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u188 188),Z476⟩,⟨Z787,(R u37 Z1908 37),Z3439,Z787⟩,⟨(R u85 Z1109 85),Z2375,Z3760,(R u85 Z1109 85)⟩,⟨(R Z1365 u28 28),(R u127 Z2849 127),Z3979,(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1439,(R u57 Z2925 57),Z4104⟩,⟨Z541,(R (R Z1628 u28 28) u64 64),Z3205,Z541⟩,⟨Z820,(R u56 Z2023 56),Z3566,Z820⟩,⟨(R u20 Z1187 20),(R Z2457 u44 44),Z3830,(R u20 Z1187 20)⟩⟩,⟨⟨Z156,Z1513,(R u121 Z2945 121),Z4165⟩,⟨(R u108 Z595 108),Z1770,(R u127 Z3294 127),(R u108 Z595 108)⟩,⟨(R u20 Z944 20),(R Z2194 u44 44),Z3620,(R u20 Z944 20)⟩,⟨(R u57 Z1248 57),(R Z2615 u52 52),(R (R Z3907 u42 42) u106 106),(R u57 Z1248 57)⟩⟩,⟨⟨Z404,Z1540,(R u127 (R u121 Z3026 121) 127),Z404⟩,⟨Z723,(R (R Z1842 u44 44) u52 52),Z3328,Z723⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2296 37),Z3670,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1314 u28 28),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3946,(R Z1314 u28 28)⟩⟩,⟨⟨Z497,Z1580,(R u108 Z3097 108),Z497⟩,⟨Z792,(R u37 Z1959 37),Z3458,Z792⟩,⟨(R u21 Z1130 21),Z2386,Z3764,(R u21 Z1130 21)⟩,⟨Z1381,(R u56 Z2863 56),Z4047,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u21 Z1467 21),(R u57 Z2929 57),Z4112⟩,⟨Z548,Z1634,Z3209,Z548⟩,⟨Z883,(R u56 Z2030 56),Z3572,Z883⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z2461 u44 44) u64 64),Z3854,(R u56 (R u20 Z1195 20) 56)⟩⟩,⟨⟨(R u20 Z160 20),Z1517,(R u57 (R u50 Z2951 50) 57),(R u20 Z160 20)⟩,⟨(R Z644 u5 5),Z1782,Z3302,(R Z644 u5 5)⟩,⟨Z956,Z2222,Z3651,Z956⟩,⟨(R u121 Z1271 121),Z2626,Z3916,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z441 65),Z1544,(R u127 (R u121 Z3036 121) 127),(R u65 Z441 65)⟩,⟨Z761,(R u108 Z1853 108),Z3339,Z761⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2332,Z3721,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1338,(R u56 Z2767 56),Z3954,Z1338⟩⟩,⟨⟨Z512,Z1585,(R u57 Z3112 57),Z512⟩,⟨Z797,(R u37 Z1972 37),Z3508,Z797⟩,⟨(R u21 Z1142 21),(R Z2406 u63 63),Z3780,(R u21 Z1142 21)⟩,⟨Z1390,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4055,Z1390⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
