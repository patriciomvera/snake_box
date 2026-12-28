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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 2080835) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309471) (lf 15101321437)) (node (node (lf 900803497552822404) (lf 3506533) (lf 900803497552822404) (lf 900803497552822404)) (lf 1532067) (lf 127008023044231) (lf 140203773452495)) (node (node (lf 99516339626117) (lf 117657945423896) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 1712209) (lf 7986667575)) (node (node (lf 33537050976269) (lf 1925155) (lf 33537050976269) (lf 33537050976269)) (lf 12685107355) (lf 8255152219) (lf 141304224751841))) (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (lf 106115691421881) (lf 1892455)) (node (node (lf 113811198713999) (lf 3441009) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 876621) (lf 958563)) (node (node (lf 84022336846697872777953286) (lf 13087506460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916265447589) (lf 123709085556881) (lf 991350)) (node (node (lf 86441664369572614550798358) (lf 12080414772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311925) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 3691307015) (lf 15435915366) (lf 3691307015) (lf 3691307015)) (lf 9445602264933327044768) (lf 9076870068535266164902)) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 6241787981) (lf 2007267)) (node (node (lf 7896026205551489900690) (lf 10603749406) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 105015777091751) (lf 1098999269451923604) (lf 9372081034554964132026)) (node (node (lf 18144022470681) (lf 15772074038) (lf 18144022470681) (lf 18144022470681)) (lf 106115557138589) (lf 1826911) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288637449) (lf 13490495621) (lf 8389501029)) (node (node (lf 15944596496389) (lf 9664495632) (lf 15944596496389) (lf 15944596496389)) (lf 401425) (lf 6376005711) (lf 8121131061)) (node (node (lf 6789122479188201341064) (lf 12886237248) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 2040023) (lf 141304358985967)) (node (node (lf 53330676293657) (lf 13422362691) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211759) (lf 140202699579599) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 8264866511433774596240) (lf 13422592072) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833775) (lf 17248821457)) (node (node (lf 86321394720901) (lf 3424615) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 8486466157489704943750) (lf 1076488969238724782)) (node (node (lf 1237015) (lf 10201423896) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 53331750395977) (lf 16712130743)) (node (node (lf 103914386186381) (lf 16644333688) (lf 103914386186381) (lf 103914386186381)) (lf 12550824091) (lf 14967087323) (lf 1157564759124410592))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 6778429477) (lf 126458870415456) (lf 6778429477) (lf 6778429477)) (lf 106115691389089) (lf 13208400238163494748198)) (node (node (lf 927837190414786694) (lf 3539313) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 1695949) (lf 974947)) (node (node (lf 100615985504407) (lf 10469802012) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424759956) (lf 1728595) (lf 141303956185273)) (node (node (lf 122606352326807) (lf 136351522422836) (lf 122606352326807) (lf 122606352326807)) (lf 33538661785629) (lf 123709890977949) (lf 3514795))) (node (node (node (lf 2617434119) (lf 3293515) (lf 2617434119) (lf 2617434119)) (node (lf 56628540203047) (lf 17047535718) (lf 56628540203047) (lf 56628540203047)) (lf 680003) (lf 15638249672)) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715618958) (lf 7315628109) (lf 2023651)) (node (node (lf 13745439023113) (lf 123155906297886) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 65426780905495) (lf 14020088513050675347516)) (node (node (lf 35736342749209) (lf 12885450816) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 53332690001951) (lf 3277083))) (node (node (node (lf 4899020807) (lf 3408225) (lf 4899020807) (lf 4899020807)) (lf 162730271342600) (lf 47834058006599) (lf 8389500973)) (node (node (lf 10182728842672787832836) (lf 138548129792016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 105564995961004) (lf 7449862223) (lf 16980582645)) (node (node (lf 10404369013426501148690) (lf 1597603) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136902151184537) (lf 1843401) (lf 9445881521099734106334)) (node (node (lf 88521357631633) (lf 15033172035) (lf 88521357631633) (lf 88521357631633)) (lf 34638307647519) (lf 8265145767599913156766) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 136352864600136) (lf 303139) (lf 303139)) (lf 9371810785588751483038) (lf 106993846205060452603936802)) (node (node (lf 95118293049477) (lf 3309933) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 1477220814650114056) (lf 202317522370640)) (node (node (lf 30238650343447) (lf 17046896664) (lf 30238650343447) (lf 30238650343447)) (lf 11363464594523139899412) (lf 6510223433) (lf 16577781975)) (node (node (lf 8117288054694580748428) (lf 2080931) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026805) (lf 16846119067) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 138553498501216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557171361) (lf 135805324288167)) (node (node (lf 97316511015053) (lf 3252619) (lf 97316511015053) (lf 97316511015053)) (lf 7449600047) (lf 1695939) (lf 1007699)) (node (node (lf 100615985488019) (lf 136349911810076) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 1794259) (lf 2056315)) (node (node (lf 122608365592731) (lf 12214362166) (lf 122608365592731) (lf 122608365592731)) (lf 95507501207548606221221916) (lf 16980386013) (lf 3490065))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 16913358972) (lf 127005875364007) (lf 127005875364007)) (lf 1728707) (lf 909419)) (node (node (lf 14161207443) (lf 10939924496) (lf 14161207443) (lf 14161207443)) (lf 4362477615) (lf 14832738501) (lf 2056403)) (node (node (lf 1261021641035644936) (lf 136350046027806) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9076626847213796245654) (lf 12618104419007622332438) (lf 14020088509751603462204)) (node (node (lf 53330676293663) (lf 123158187999296) (lf 53330676293663) (lf 53330676293663)) (lf 139100905906333) (lf 12913153249393756454942) (lf 3359007))) (node (node (node (lf 1677860873) (lf 3514795) (lf 1677860873) (lf 1677860873)) (lf 483375) (lf 56629748359175) (lf 139104127393965)) (node (node (lf 99516339626131) (lf 10200834072) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 14027448463) (lf 16980549813)) (node (node (lf 102814874558611) (lf 14362632278) (lf 102814874558611) (lf 102814874558611)) (lf 1116998273120780440) (lf 1646745) (lf 9445881518900173848766)) (node (node (lf 106113677910169) (lf 15435874371) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405471) (lf 53332689952801) (lf 3195179)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351843) (lf 14362116182) (lf 1351843) (lf 1351843)) (lf 1441187619047702576) (lf 13134604257418382426180)) (node (node (lf 918828892453707908) (lf 3309935) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 15638012103) (lf 202317522141232)) (node (node (lf 47832447000599) (lf 98966515908636) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025196665124454420) (lf 101553310987325458780586000) (lf 8121139316)) (node (node (lf 8117414157133615890572) (lf 13087703092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860085) (lf 53332555816989) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 98967120789636) (lf 1925220) (lf 98967120789636) (lf 98967120789636)) (lf 7121298999747529801888) (lf 9076870068535266394310)) (node (node (lf 7674638247921714299016) (lf 3375485) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 1925339) (lf 679987)) (node (node (lf 118208171532423) (lf 10940039198) (lf 118208171532423) (lf 118208171532423)) (lf 11437512784544503578646) (lf 1728661) (lf 16980599003)) (node (node (lf 8191210140627843104918) (lf 123157516910646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 16980353229) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3539287) (lf 13355835527) (lf 13355835527)) (node (lf 1035923583015338118) (lf 17047683192) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55530236715013) (lf 1958123)) (node (node (lf 1220629) (lf 13087408144) (lf 1220629) (lf 1220629)) (lf 4362477613) (lf 15906480269) (lf 1728691)) (node (node (lf 10805780631) (lf 12080930868) (lf 10805780631) (lf 10805780631)) (lf 101717107974297) (lf 14430036119) (lf 9445872513900345000124)) (node (node (lf 53328528777233) (lf 15772155968) (lf 53328528777233) (lf 53328528777233)) (lf 9298010295745849426076) (lf 140202833862863) (lf 3178789))) (node (node (node (lf 84122371432583) (lf 3375461) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 127007486189767) (lf 1957999)) (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 16040845519) (lf 8121147479)) (node (node (lf 981886983952621714) (lf 1335396) (lf 981886983952621714) (lf 981886983952621714)) (lf 8254890043) (lf 1117015867253129368) (lf 141304359002305)) (node (node (lf 88521223381137) (lf 16643981379) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117047) (lf 1585320401457348640) (lf 3326251))))) (node (node (node (node (node (lf 155655) (lf 3473717) (lf 155655) (lf 155655)) (node (lf 106113677861009) (lf 2080963) (lf 106113677861009) (lf 106113677861009)) (lf 140200551866551) (lf 17248821469)) (node (node (lf 900803498022609030) (lf 3539301) (lf 900803498022609030) (lf 900803498022609030)) (lf 1925307) (lf 8486466157489772093634) (lf 140203773452463)) (node (node (lf 10537312389) (lf 123155503644696) (lf 10537312389) (lf 10537312389)) (lf 12550856883) (lf 53331750412361) (lf 17114800375)) (node (node (lf 51131384569877) (lf 1335403) (lf 51131384569877) (lf 51131384569877)) (lf 16845873339) (lf 6241869851) (lf 141304224751809))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 3557138469) (lf 138552827412566) (lf 3557138469) (lf 3557138469)) (lf 106115691421873) (lf 61029808136231)) (node (node (lf 96217938911367) (lf 3457393) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 745551) (lf 958547)) (node (node (lf 87421443301523) (lf 109961632350236) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447573) (lf 123709085524113) (lf 991348)) (node (node (lf 105014166282395) (lf 126455917625396) (lf 105014166282395) (lf 105014166282395)) (lf 35738221912093) (lf 68725718491165) (lf 3416479))) (node (node (node (lf 1543577607) (lf 3195211) (lf 1543577607) (lf 1543577607)) (node (lf 6912663591) (lf 15772467302) (lf 6912663591) (lf 6912663591)) (lf 9445602263833815416992) (lf 9076870067985174806694)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 12819226767) (lf 7315529805) (lf 2007251)) (node (node (lf 7896026202252887867526) (lf 13087522846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091735) (lf 1761367) (lf 2072701)) (node (node (lf 35736342749213) (lf 136351656640566) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472885) (lf 53332690034775) (lf 3473689))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 1333091880531165192) (lf 13758931077) (lf 7315693645)) (node (node (lf 29139004497941) (lf 126453501706256) (lf 29139004497941) (lf 29139004497941)) (lf 4362477585) (lf 7449747535) (lf 8389566565)) (node (node (lf 1269787) (lf 548899) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 1761433) (lf 141304358985919)) (node (node (lf 53330676293649) (lf 13423370312) (lf 53330676293649) (lf 53330676293649)) (lf 35738356211743) (lf 140202699579551) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773784) (lf 126457259802696) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551833759) (lf 9445746397716005126304)) (node (node (lf 95117487743109) (lf 3457383) (lf 95117487743109) (lf 95117487743109)) (lf 4094042157) (lf 1646665) (lf 1144045712696787118)) (node (node (lf 30238247673875) (lf 15771828248) (lf 30238247673875) (lf 30238247673875)) (lf 33538661834773) (lf 5436448841) (lf 17114783975)) (node (node (lf 121508719730843) (lf 16912449571) (lf 121508719730843) (lf 121508719730843)) (lf 16845856923) (lf 14832853147) (lf 1157564759124213952))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 6778298373) (lf 15033262176) (lf 6778298373) (lf 6778298373)) (lf 141300197744817) (lf 13208400242012120989734)) (node (node (lf 927837191354310790) (lf 3359091) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 1679555) (lf 974931)) (node (node (lf 118208171548823) (lf 126454307012636) (lf 118208171548823) (lf 118208171548823)) (lf 9002839869819446395028) (lf 6107619411) (lf 17249018041)) (node (node (lf 122608365609119) (lf 138550545711156) (lf 122608365609119) (lf 122608365609119)) (lf 68723570810925) (lf 16980353243) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (node (lf 56628540137479) (lf 16643981419) (lf 56628540137479) (lf 56628540137479)) (lf 811075) (lf 16644907208)) (node (node (lf 12013707411) (lf 85771570872336) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 14027432133) (lf 2023635)) (node (node (lf 18143619751945) (lf 10604019742) (lf 18143619751945) (lf 18143619751945)) (lf 7010591510958326464662) (lf 12618104422856248672326) (lf 14020088513050675216444)) (node (node (lf 53328528793625) (lf 13087801408) (lf 53328528793625) (lf 53328528793625)) (lf 103915996946589) (lf 53332689936415) (lf 3293467))) (node (node (node (lf 1677795333) (lf 3440993) (lf 1677795333) (lf 1677795333)) (lf 162730942447624) (lf 56630151028807) (lf 68726792429645)) (node (node (lf 10182836931262867980292) (lf 17046831120) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 97318457409680) (lf 14027448519) (lf 2040053)) (node (node (lf 87421711769747) (lf 13422362659) (lf 87421711769747) (lf 87421711769747)) (lf 864792845495992472) (lf 2040033) (lf 9445881521099734106302)) (node (node (lf 106113677910173) (lf 15033983072) (lf 106113677910173) (lf 106113677910173)) (lf 11732417495893935505438) (lf 1843297) (lf 3506473)))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 138551887888456) (lf 319523) (lf 319523)) (lf 1581121) (lf 1053968771877191842)) (node (node (lf 112710479093893) (lf 3211631) (lf 112710479093893) (lf 112710479093893)) (lf 12685025453) (lf 1477224663142154248) (lf 202317522370608)) (node (node (lf 47830836387863) (lf 86871887822876) (lf 47830836387863) (lf 47830836387863)) (lf 11363716799950764785700) (lf 53331750363153) (lf 16577781943)) (node (node (lf 8117414157133615939732) (lf 100067638165556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026781) (lf 9224371956933029675162) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 17047486560) (lf 99517413499013) (lf 99517413499013)) (lf 141300197728433) (lf 128108608413863)) (node (node (lf 114910844559501) (lf 3449251) (lf 114910844559501) (lf 114910844559501)) (lf 7449468943) (lf 1794255) (lf 1007667)) (node (node (lf 118208171532435) (lf 138548935098396) (lf 118208171532435) (lf 118208171532435)) (lf 34638307581975) (lf 1728659) (lf 8389615707)) (node (node (lf 122608365592719) (lf 13087719478) (lf 122608365592719) (lf 122608365592719)) (lf 106115557187765) (lf 15101304989) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 127005338427527) (lf 2080875) (lf 127005338427527) (lf 127005338427527)) (lf 1859779) (lf 876643)) (node (node (lf 12013756563) (lf 98965710602256) (lf 12013756563) (lf 12013756563)) (lf 3288719377) (lf 15906480325) (lf 2056371)) (node (node (lf 1261025489527685128) (lf 138549069316126) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9076653869361651826838) (lf 12618104422856248573974) (lf 141304224522429)) (node (node (lf 18143888220177) (lf 12885721152) (lf 18143888220177) (lf 18143888220177)) (lf 7084401006900703232156) (lf 140202833862875) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318609442) (lf 56630687948871) (lf 138554371817644)) (node (node (lf 10537312403) (lf 10939990040) (lf 10537312403) (lf 10537312403)) (lf 3691421747) (lf 14966972615) (lf 2007221)) (node (node (lf 120409073885339) (lf 15033172003) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120764056) (lf 2039961) (lf 9408965512754617893054)) (node (node (lf 106113677910161) (lf 15436636262) (lf 106113677910161) (lf 106113677910161)) (lf 140200686117051) (lf 53332555735073) (lf 3244331)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 126458199326806) (lf 1368227) (lf 1368227)) (lf 1441187619047702560) (lf 13134604257418382426148)) (node (node (lf 87420906365063) (lf 3342703) (lf 87420906365063) (lf 87420906365063)) (lf 11611185293) (lf 14027399365) (lf 202317387923504)) (node (node (lf 47832446984211) (lf 100066027552796) (lf 47832446984211) (lf 47832446984211)) (lf 11363716799950764670996) (lf 114912858284177) (lf 8121139316)) (node (node (lf 1302559) (lf 109963242962996) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 68725718605853) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 16643981412) (lf 1368103) (lf 1368103)) (lf 9445602264933595545776) (lf 9076870068535266394278)) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 1053962173398220994) (lf 111830139851395718072385586)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (lf 11437512780695877238806) (lf 1810629) (lf 16980598971)) (node (node (lf 8191210140627843104910) (lf 12214632502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100906021045) (lf 14832738461) (lf 3211543))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 3288653861) (lf 17047715964) (lf 3288653861) (lf 3288653861)) (lf 11953832472922519257092) (lf 1925347)) (node (node (lf 15944596496403) (lf 109960827043856) (lf 15944596496403) (lf 15944596496403)) (lf 3288702993) (lf 8707854109071898083468) (lf 9224480056518695862450)) (node (node (lf 101715094462601) (lf 12214255651) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297269) (lf 9076798001593970114710) (lf 9445872513899808129212)) (node (node (lf 53330676293661) (lf 136352327729216) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 140202833862815) (lf 3211559))) (node (node (node (lf 110510650499207) (lf 3391845) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 127008023060679) (lf 7449927759)) (node (node (lf 10537345173) (lf 10201096216) (lf 10537345173) (lf 10537345173)) (lf 3691405331) (lf 14966972559) (lf 8121147447)) (node (node (lf 1286173) (lf 15435874339) (lf 1286173) (lf 1286173)) (lf 4228341787) (lf 1794139) (lf 141304358969569)) (node (node (lf 106113677893785) (lf 16644595832) (lf 106113677893785) (lf 106113677893785)) (lf 106115691307167) (lf 12986944728738600452128) (lf 3391789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454617) (lf 117661166649416) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866527) (lf 15101304993)) (node (node (lf 900803498022609028) (lf 3359079) (lf 900803498022609028) (lf 900803498022609028)) (lf 1053944579064430754) (lf 7896134315035445444742) (lf 131407143362735)) (node (node (lf 12147990677) (lf 10201366552) (lf 12147990677) (lf 12147990677)) (lf 12282388627) (lf 5436465225) (lf 16712130791)) (node (node (lf 85837127663781805736280084) (lf 1925283) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819325083) (lf 6376087579) (lf 141304224555201))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 6778363941) (lf 17047404630) (lf 6778363941) (lf 6778363941)) (lf 141300197744829) (lf 13208400242012121219142)) (node (node (lf 113810124955783) (lf 3482023) (lf 113810124955783) (lf 113810124955783)) (lf 1433647) (lf 876635) (lf 958515)) (node (node (lf 100615582834835) (lf 117658213859356) (lf 100615582834835) (lf 100615582834835)) (lf 6936804533563976614036) (lf 1008921229322191048) (lf 141303956299961)) (node (node (lf 122606352326811) (lf 12080472116) (lf 122606352326811) (lf 122606352326811)) (lf 68723839311917) (lf 12839366271999406604316) (lf 3449251))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (node (lf 6912532487) (lf 136354877866086) (lf 6912532487) (lf 6912532487)) (lf 565315) (lf 136904835915977)) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 6241755205) (lf 2007219)) (node (node (lf 1253401) (lf 109961766567966) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 52232641470535) (lf 68726792364093)) (node (node (lf 53328528793629) (lf 138550679928886) (lf 53328528793629) (lf 53328528793629)) (lf 106115557073053) (lf 53332690034719) (lf 3490073))) (node (node (node (lf 1677795335) (lf 3318163) (lf 1677795335) (lf 1677795335)) (lf 162730942447652) (lf 918844288368394372) (lf 7315693613)) (node (node (lf 29138736029701) (lf 15771762704) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783057) (lf 6375989319) (lf 8389566517)) (node (node (lf 50029859676187) (lf 1597475) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184565) (lf 16711950551) (lf 141304358953199)) (node (node (lf 87046201075363972919820304) (lf 14362001475) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356146207) (lf 140202699514015) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 8265006124671490523280) (lf 13422649416) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551768223) (lf 1859683)) (node (node (lf 95118293082253) (lf 3506535) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 44535120453641) (lf 7449976881)) (node (node (lf 47830433718291) (lf 136349643374616) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 6510223437) (lf 17114783959)) (node (node (lf 121508719730829) (lf 16912769148) (lf 121508719730829) (lf 121508719730829)) (lf 9224227824150620029082) (lf 14967070875) (lf 1157564758855778496))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 15772418144) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744801) (lf 131407277777095)) (node (node (lf 82209907429036952849072136) (lf 3391859) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243495) (lf 1794253) (lf 974899)) (node (node (lf 100615582834823) (lf 10469859356) (lf 100615582834823) (lf 100615582834823)) (lf 9002857884217955877012) (lf 5839151123) (lf 16712016057)) (node (node (lf 87421577519247) (lf 17047126068) (lf 87421577519247) (lf 87421577519247)) (lf 68723570810909) (lf 14832853149) (lf 3383707))) (node (node (node (lf 4765048839) (lf 3244369) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 16644923512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1614019) (lf 1925227)) (node (node (lf 14161191059) (lf 86871082516496) (lf 14161191059) (lf 14161191059)) (lf 4362477615) (lf 15906513101) (lf 2023603)) (node (node (lf 10330320810210796666888) (lf 126454441230366) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9076653869361651925158) (lf 12617996332616565440534) (lf 14020088513050138345532)) (node (node (lf 35736342749201) (lf 109964048269376) (lf 35736342749201) (lf 35736342749201)) (lf 139100905971885) (lf 52232909938719) (lf 3391773))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 40133852209157) (lf 40133852209157)) (lf 162730942431240) (lf 56630687899719) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 85772107743256) (lf 86321931657363) (lf 86321931657363)) (lf 105564995960976) (lf 14966989007) (lf 16712114357)) (node (node (lf 102815008792731) (lf 13423108168) (lf 102815008792731) (lf 102815008792731)) (lf 1116998273120780468) (lf 1843353) (lf 9445881521099733975230)) (node (node (lf 123705863954589) (lf 819267) (lf 123705863954589) (lf 123705863954589)) (lf 11732412989545260630046) (lf 53332690051153) (lf 3522857)))) (node (node (node (node (lf 1335443) (lf 3211583) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 17047289928) (lf 417827) (lf 417827)) (lf 35738356260897) (lf 55531981545509)) (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 1477224663142137864) (lf 1657385143260282928)) (node (node (lf 30238247673863) (lf 10469269532) (lf 30238247673863) (lf 30238247673863)) (lf 11363716799950764785684) (lf 5436416017) (lf 16577650871)) (node (node (lf 8117414157133615939724) (lf 105565196386356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311931) (lf 1810525) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3375433) (lf 11074117765) (lf 11074117765)) (node (lf 98967590576290) (lf 15435874404) (lf 98967590576290) (lf 98967590576290)) (lf 141300197728417) (lf 127008828350631)) (node (node (lf 6493974569610265067656) (lf 3187075) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 1925327) (lf 811091)) (node (node (lf 118209782145171) (lf 17046929436) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 14430134419) (lf 8389615675)) (node (node (lf 7010483411371519295630) (lf 109963377180726) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557187741) (lf 123709890863261) (lf 3358995))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (node (lf 127005875298439) (lf 2081003) (lf 127005875298439) (lf 127005875298439)) (lf 1613893) (lf 1007723)) (node (node (lf 14161240211) (lf 100065222246416) (lf 14161240211) (lf 14161240211)) (lf 4362477613) (lf 13758931085) (lf 1859795)) (node (node (lf 1261025489527668744) (lf 17046945822) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9076653868811560468630) (lf 14967038163) (lf 9445872513900345131228)) (node (node (lf 35736342732825) (lf 126456722931776) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401697964) (lf 123710025195679) (lf 3211553))) (node (node (node (lf 4899086345) (lf 3162467) (lf 4899086345) (lf 4899086345)) (lf 1433773) (lf 56630687883271) (lf 130307833036972)) (node (node (lf 12147925139) (lf 98966247473176) (lf 12147925139) (lf 12147925139)) (lf 3959857203) (lf 16040714439) (lf 2023543)) (node (node (lf 981871590655615122) (lf 15033720928) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228358203) (lf 16711950537) (lf 141304359002361)) (node (node (lf 123705863954577) (lf 1925187) (lf 123705863954577) (lf 123705863954577)) (lf 106115691372719) (lf 1585320401457348688) (lf 3260715)))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 14362173526) (lf 1466531) (lf 1466531)) (lf 1441187619047604256) (lf 13134604253569890156580)) (node (node (lf 96217938927759) (lf 3375473) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 15638012101) (lf 974965)) (node (node (lf 47832447049751) (lf 105563585773596) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447603) (lf 123709085573265) (lf 8121139316)) (node (node (lf 34636696870935) (lf 117659824472116) (lf 34636696870935) (lf 34636696870935)) (lf 35738221977645) (lf 68725987057741) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3490121) (lf 13221798021) (lf 13221798021)) (node (lf 3691372583) (lf 16912449636) (lf 3691372583) (lf 3691372583)) (lf 9445602264933595545760) (lf 8781695141208057757862)) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 1679437) (lf 2023669)) (node (node (lf 118209782145159) (lf 100066161770526) (lf 118209782145159) (lf 118209782145159)) (lf 11437512784544503480342) (lf 1810581) (lf 17114816731)) (node (node (lf 8191210140627843072142) (lf 126456051843126) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100906021021) (lf 16980353181) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (lf 2617548809) (lf 11953940561512599404548) (lf 2056427)) (node (node (lf 29138736029715) (lf 117657408552976) (lf 29138736029715) (lf 29138736029715)) (lf 4362477585) (lf 1695823) (lf 8389599349)) (node (node (lf 12416393367) (lf 12215148598) (lf 12416393367) (lf 12416393367)) (lf 106115288719513) (lf 1843415) (lf 9335178535360133824700)) (node (node (lf 35736342700049) (lf 138551351017536) (lf 35736342700049) (lf 35736342700049)) (lf 35738356244535) (lf 140202699612375) (lf 3227943))) (node (node (node (lf 84122371432581) (lf 3424613) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 127007083520135) (lf 7449927727)) (node (node (lf 99516071190661) (lf 13087473688) (lf 99516071190661) (lf 99516071190661)) (lf 12282405043) (lf 16040714383) (lf 7986798679)) (node (node (lf 33537051025429) (lf 15436374118) (lf 33537051025429) (lf 33537051025429)) (lf 12819341499) (lf 6376104027) (lf 141304358969537)) (node (node (lf 106113677893777) (lf 16912449603) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117039) (lf 1585320401457250336) (lf 3375413))))) (node (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 123158724870216) (lf 123708011454609) (lf 123708011454609)) (lf 105015642808479) (lf 141302345474257)) (node (node (lf 9887797112474236461060) (lf 3408231) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1417261) (lf 8486466154191170060422) (lf 140203773255855)) (node (node (lf 12147925125) (lf 126454038577176) (lf 12147925125) (lf 12147925125)) (lf 6863008549520194945170) (lf 6510223439) (lf 16712130775)) (node (node (lf 85837127663781805736230924) (lf 16643981347) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845889723) (lf 104576584825608357357961242) (lf 141303956119745))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 3557072901) (lf 15033204832) (lf 3557072901) (lf 3557072901)) (lf 106115691389105) (lf 13208400242012121219110)) (node (node (lf 113811198828687) (lf 3506545) (lf 113811198828687) (lf 113811198828687)) (lf 3288719399) (lf 12175328519692063703106) (lf 1007735)) (node (node (lf 87421443301511) (lf 123155772080156) (lf 87421443301511) (lf 87421443301511)) (lf 9002857885867424759972) (lf 941365585509941392) (lf 17249018089)) (node (node (lf 88521357582479) (lf 15772057652) (lf 88521357582479) (lf 88521357582479)) (lf 68723839311901) (lf 12839492372788972978204) (lf 3482023))) (node (node (node (lf 4764803079) (lf 3260747) (lf 4764803079) (lf 4764803079)) (node (lf 30239724199943) (lf 138553901154406) (lf 30239724199943) (lf 30239724199943)) (lf 581699) (lf 16644907238)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452239) (lf 7315497029) (lf 2056439)) (node (node (lf 18143619768341) (lf 117658348077086) (lf 18143619768341) (lf 18143619768341)) (lf 105015642841255) (lf 52232641372183) (lf 14020088513050675347548)) (node (node (lf 18144022437905) (lf 17047142454) (lf 18144022437905) (lf 18144022437905)) (lf 139101174472877) (lf 53332690001999) (lf 3522841))) (node (node (node (lf 40133852209159) (lf 3375457) (lf 40133852209159) (lf 40133852209159)) (lf 1333091880531165192) (lf 1630279) (lf 8389501005)) (node (node (lf 29139004465157) (lf 136349106503696) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766673) (lf 7449731143) (lf 7852564533)) (node (node (lf 10404369013426501156891) (lf 1335363) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614280857) (lf 16711868569) (lf 141304358887647)) (node (node (lf 88521357631641) (lf 14362894422) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148511) (lf 9371954918371161194702) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 15772221512) (lf 1335331) (lf 1335331)) (lf 7084410014100092207262) (lf 6913040483)) (node (node (lf 112710479126669) (lf 3539303) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307602444) (lf 1477224663142154308) (lf 7315529777)) (node (node (lf 17044108140551) (lf 138548666662936) (lf 17044108140551) (lf 17044108140551)) (lf 33538661720085) (lf 53331750395921) (lf 17114783927)) (node (node (lf 6936696433977169445004) (lf 2080803) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548349) (lf 14698569883) (lf 1157563659344150720))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275589) (lf 136354475212896) (lf 55528894275589) (lf 55528894275589)) (lf 106115557171377) (lf 131407277777063)) (node (node (lf 82209907429036952849055752) (lf 3506547) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 1925325) (lf 1007715)) (node (node (lf 118209782161559) (lf 15771861020) (lf 118209782161559) (lf 118209782161559)) (lf 9002857885867424645268) (lf 1761491) (lf 9445854497302812360888)) (node (node (lf 122606218076303) (lf 105565330604086) (lf 122606218076303) (lf 122606218076303)) (lf 68723570745373) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 16912449643) (lf 100617059360903) (lf 100617059360903)) (lf 1630403) (lf 893035)) (node (node (lf 10403111059) (lf 9663963152) (lf 10403111059) (lf 10403111059)) (lf 401455) (lf 14027432077) (lf 2056419)) (node (node (lf 1261025489527685140) (lf 15771877406) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9076653869361651925142) (lf 12618104422856248672278) (lf 114852565098911132447113276)) (node (node (lf 53328528793617) (lf 117660629778496) (lf 53328528793617) (lf 53328528793617)) (lf 139100905971869) (lf 52232641437727) (lf 3522845))) (node (node (node (lf 4899020805) (lf 3490145) (lf 4899020805) (lf 4899020805)) (lf 385069) (lf 47833655336967) (lf 110016824868412175078228012)) (node (node (lf 99516071190675) (lf 86871619387416) (lf 99516071190675) (lf 99516071190675)) (lf 105564995944592) (lf 16040730831) (lf 2072821)) (node (node (lf 120407194837147) (lf 14362001443) (lf 120407194837147) (lf 120407194837147)) (lf 1116994424628740248) (lf 2040009) (lf 9445881521099197104318)) (node (node (lf 88521357598865) (lf 1597540) (lf 88521357598865) (lf 88521357598865)) (lf 106115691405495) (lf 53332690051105) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3277119) (lf 1597587) (lf 1597587)) (node (lf 811043) (lf 123159664394326) (lf 811043) (lf 811043)) (lf 11806208975238779502624) (lf 59930162274341)) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 13490512069) (lf 1657385143260282928)) (node (node (lf 47830433718279) (lf 10940022812) (lf 47830433718279) (lf 47830433718279)) (lf 11363716796102272647188) (lf 6510223377) (lf 2039929)) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064504349) (lf 68725987057755) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3408201) (lf 13221601413) (lf 13221601413)) (node (lf 94569074278532) (lf 876644) (lf 94569074278532) (lf 94569074278532)) (lf 141300197695665) (lf 131407143297191)) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 1794243) (lf 811059)) (node (node (lf 100615985488007) (lf 10603487262) (lf 100615985488007) (lf 100615985488007)) (lf 11437512784544503578662) (lf 1728709) (lf 17114833147)) (node (node (lf 8191075032088930599054) (lf 117659958689846) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472891) (lf 139103322218653) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 819750800901554310) (lf 138555109113976) (lf 819750800901554310) (lf 819750800901554310)) (lf 55530505183301) (lf 1941739)) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 401453) (lf 15906611405) (lf 1859763)) (node (node (lf 10268893333) (lf 12080021539) (lf 10268893333) (lf 10268893333)) (lf 106115288719541) (lf 14967038151) (lf 9445872513900345131196)) (node (node (lf 53328528777241) (lf 12885778496) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401632412) (lf 140202833862871) (lf 3293473))) (node (node (node (lf 4899151881) (lf 3309923) (lf 4899151881) (lf 4899151881)) (lf 1417379) (lf 98531217785703672605851654) (lf 1135037413930401964)) (node (node (lf 86321931657349) (lf 100065759117336) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 13893165199) (lf 8121147495)) (node (node (lf 981886983818403986) (lf 819235) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124083) (lf 16711753881) (lf 141304359002337)) (node (node (lf 123708011454623) (lf 1597547) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372703) (lf 12986944728738600452128) (lf 3309867)))) (node (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 1859747) (lf 15772336214) (lf 1859747) (lf 1859747)) (lf 1441187618913386528) (lf 13134604257418382180388)) (node (node (lf 113810124972175) (lf 3408241) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 8560226109437932765320) (lf 1007733)) (node (node (lf 47832446984199) (lf 10469531676) (lf 47832446984199) (lf 47832446984199)) (lf 103915996995749) (lf 114912724066449) (lf 8121139316)) (node (node (lf 52231030431771) (lf 123157382692916) (lf 52231030431771) (lf 52231030431771)) (lf 35738221977629) (lf 53332555702301) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 3539273) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6912598055) (lf 2080868) (lf 6912598055) (lf 6912598055)) (lf 9445602264933595480224) (lf 9076843046387410583718)) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 5436448837) (lf 2056437)) (node (node (lf 7895918115861830975622) (lf 105563719991326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091763) (lf 1613973) (lf 17114816699)) (node (node (lf 1318945) (lf 12214689846) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 9298167940976811278492) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3244381) (lf 13356032135) (lf 13356032135)) (lf 3288653833) (lf 13758963909) (lf 1941613)) (node (node (lf 29139004465171) (lf 123154966773776) (lf 29139004465171) (lf 29139004465171)) (lf 532529) (lf 5436465223) (lf 8121131109)) (node (node (lf 12416393353) (lf 12885426211) (lf 12416393353) (lf 12416393353)) (lf 136902151184567) (lf 1761481) (lf 9445872510601273245884)) (node (node (lf 53328528744465) (lf 17047224384) (lf 53328528744465) (lf 53328528744465)) (lf 35738356244511) (lf 140202699612319) (lf 3309863))) (node (node (node (lf 110510650499205) (lf 3457381) (lf 110510650499205) (lf 110510650499205)) (lf 1925295) (lf 127008023109831) (lf 13503516619794991923246)) (node (node (lf 12147957909) (lf 109961363914776) (lf 12147957909) (lf 12147957909)) (lf 12550840499) (lf 8781650092566125265038) (lf 7986798647)) (node (node (lf 51129505521685) (lf 876579) (lf 51129505521685) (lf 51129505521685)) (lf 12685107379) (lf 6241869907) (lf 141304358772929)) (node (node (lf 123705863938193) (lf 16913031292) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117023) (lf 1585320401323032608) (lf 3391797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24c252ec46d0a95 0xe3c1cf875d0b7a 0xd2c366835294bf 0xd4e459886a8697) (w 0x1b141974a618f82 0x8cc1e58325864a 0xbf41a74a638202 0xa6414d818e94cb)) (q (w 0xfcc1fe828494cf 0x29ae45e887a94d3 0x1aac2a64a6d913e 0x1eb4427854d8aa6) (w 0x1aae0a985538f7a 0x135404b4a6f8b92 0x1d7c35f875a812f 0x1d7e2e4854c8eb7))) (q (q (w 0x213a538c3630651 0x29d641a8a73918e 0x1adc19d4a778a9a 0x1ea4445880f0c52) (w 0x153442a88570f4e 0x1ea6380846d0486 0x1ef453cc8c71011 0xbcc0a7833914f7)) (q (w 0x29fe45e88ba94fb 0x2a0e3a38a8190d2 0x1ac0024a858bf2 0x1b5c31d4a8780ca) (w 0xe040bc4a898d9a 0x1ef2545c1910332 0x153a546c54f14e6 0xce2547c6ad0d72)))) (q (q (q (w 0x1d52548c11d05e6 0x2a563778a938e6e 0x2a5e0b580f1031d 0x1d1c54cca7f113d) (w 0x38c18a4a9b8d22 0x1ae4351839f153b 0xc141818176953f 0x2a8e089875e9543)) (q (w 0x2a4e37487751525 0x2a964d489ab135a 0x2a9e3c1878113a1 0x2a9c518878713b9) (w 0xfc41fd82849553 0x2ab630786249557 0x26a4557c56f1335 0x276c2b789cc9563))) (q (q (w 0x2ad62b88a109567 0x15bc47f4ab78ae6 0x2aee55b890d1573 0x21a43e6c8bd0f99) (w 0x1cdc3bc8758957b 0x25440fb89da957f 0x22f440e4ac1945e 0x1df43ba89dc9587)) (q (w 0x296c3c189de958b 0x22dc4214ac7958a 0x2b2e39b87589593 0x2b361e186f1157d) (w 0x1aea567c8c710cd 0x1d62455c7ad1156 0x2b463bb8737079a 0x276a400c8b31001))))) (q (q (q (q (w 0x2b1c52b8a590ef2 0x222c452885495a7 0x2b5e53c87fc95ab 0xd3a56cc40b0695) (w 0x213a56dc70f0816 0x2b7e2a58add959e 0x208c437c87110dd 0x1ffa571c5fd15c3)) (q (w 0x2b6c4d74ae59586 0x1cdc3ab4ae793be 0x2bae3bb8aca95d3 0x482576c8c71171) (w 0x29e440d41218f76 0x2bbe07f89188f77 0x6da578c6cd0651 0x202419b4af383ce))) (q (q (w 0x165432f875c95eb 0xc6c352831095ef 0x1c0c3838a248623 0x2214463889c8637) (w 0x2be6536869a8e0f 0x212257dc8670bf9 0x9cc25387f710ca 0x3d4180832895fb)) (q (w 0x2c0607a801895ff 0x1d62581c6df0e39 0xffc2204b058786 0x1e843fc4b0783e2) (w 0x1c3c1a747f984e6 0x2c2e1ff81bc9613 0x1d62586c6b70c39 0xa12587c3cf0de2)))) (q (q (q (w 0xf6c20e4b118e76 0x2bbe07d8aee9627 0x2c562fe8ae10839 0x1ffa58bc2910509) (w 0x27ec00c4b19917a 0x21c440249fb9312 0x2c76370871c9637 0xa1258fc3cf0651)) (q (w 0x2b9420f4b218806 0x2c9636c85409647 0x2c9e38187750e5d 0x2212594c65f0eb5) (w 0x2cb643c8b2b918e 0x2cbe36586d906a1 0x9ca598c70f06a1 0x16c457547f78fee))) (q (q (w 0x16dc5874b338dde 0x7dc2ed8b0a966b 0x2cde35f876c9617 0x250e49c89430031) (w 0x2c7e17e86f1163d 0x2ce623f84791409 0x22fa59dc7bb0835 0x1d2c18a88019002)) (q (w 0x1b9407185a1075a 0x2cfe45988be967b 0xc42580c1071601 0x2c8e11482df1646) (w 0x273c5a0c77d1449 0x2d163b9878a9687 0x107a5a3cae50629 0x7642fd4b4985be)))))) (q (q (q (q (q (w 0x2d3640e8b489697 0x23da5a7c8bb0f46 0x264a5a8c8f506b6 0x2d465a8836106ce) (w 0x22ea5a9c81b0835 0x2d5620d8ac39586 0x2d5e3ff88bd0fc9 0x8a416f831304ca)) (q (w 0x2d6e171841e96b3 0x1acc5aec6610e91 0x22cc40f4b5f8626 0x16342f34b618fce) (w 0x179e0de81b509e6 0x24425b1c6e71209 0x7444774b658eea 0x129c564889296cf))) (q (q (w 0x214e45988529593 0x21ac5b4c8b31071 0x17f45b6c49316d7 0xd0415e825696df) (w 0x24445b9c77116e3 0x1da25bac21b0e0a 0x1cac5ba4b778e6e 0x2de603a88c896eb)) (q (w 0x1fcc5bdc8b10f2d 0xf341424b7d800a 0x2e0645987e696ff 0x2e161328b839142) (w 0x2dfa5c3c5950a81 0x2e261948b7f8776 0x129c0028b7b1089 0x2a0e54185f496f7)))) (q (q (q (w 0xc1436d8763069d 0x1e8c45d874a9717 0x2e3e540874a971b 0x2b3c4044b918bfe) (w 0xe3c19388f49727 0x186c3a482210452 0x227c3d1887b1176 0xc4a43dc6610d36)) (q (w 0x18542474b9585e6 0x21ec3f3883904ca 0x228436987310f4a 0xb7c15e869b0ee6) (w 0x198411d821b04ae 0x22c442246158dc6 0x2e5e357861a90f7 0x185628886151221))) (q (q (w 0x2c045ccc2fd0655 0x994110822911ea 0x1a6c45087a50fce 0x2414330861505be) (w 0x1df448788f90a22 0x2dd439789110eea 0x23fc2b0848509e6 0x119c22786eb0ade)) (q (w 0x17c11d821b0e0a 0xcda30ac6370c66 0xf441424b7585e6 0x1e843cf4b9b877a) (w 0x100414c82848f3f 0xbf4532832b0652 0x2e7607880188f43 0x17e25cfc3030db5))))) (q (q (q (q (w 0x29cc45c4ba190d2 0x215e43888569747 0x8a41324ba5901e 0x2ea61818284974f) (w 0x23dc47a8b5114c9 0x2eb628885fc9757 0x1d1c5d7ca810bfd 0x17e4570841a9763)) (q (w 0x2b7e56f85f89767 0x17fa5aacb550e95 0xe844e94bb58a22 0x1d1c3a586611342) (w 0x2ee65c785f8976f 0x2a8c5ddcadd0bf1 0x13cc5b94bbd8396 0x1bac397856f090a))) (q (q (w 0x2dce02f821b089e 0x1cbc35f85570ed1 0x2dc42ab8770977f 0x17c10d8b73177e) (w 0x155e38286330c6e 0xa12548c7011521 0x2b0c3a44b718e7e 0xe84372841f16e7)) (q (w 0x2f065d2833a977f 0x2f0e08c82f30a9a 0x204424987ab107d 0x285419d851100ee) (w 0x15bc380811905e6 0xd944d68467138e 0x29ba5e2c23b06be 0x21c441e4a6f8226)))) (q (q (q (w 0x124c5e3c7eb107b 0xb7c2888bc984d6 0x28545e6c0771797 0x277c5e8c56f179f) (w 0x289411d8467178a 0x1f1e3d587c6978b 0x15845e24bd382aa 0xb7c3308bbe978b)) (q (w 0x155c5e28614977f 0x11041e28aaa978b 0x54a5eac1eb0886 0x145c2fe4bd78212) (w 0x2f6e375872e97b3 0x2f163198705178a 0x2f763cc87970009 0x10ea57ac7ad15e9))) (q (q (w 0x6e25efc2bd056a 0x19845044be182da 0x2f96038815297c7 0x17e25f3c0770921) (w 0x2fa63d285c110d6 0x86c1288ba9069d 0x2fae17e83269753 0x1b6a1a9c3530fcd)) (q (w 0xa145d48303070e 0x1fb21c3c2510436 0x1eac40847ed8f56 0x2fb628884929023) (w 0x5b40ca4bef80ee 0x2fce3d5880697e3 0x2e625becb7d04e5 0x2dac2ff4b9986b6))))))) (q (q (q (q (q (q (w 0x1dc5e5899497eb 0x1fce3f9827297ef 0x18625fcc6b10e8d 0x21142534bfb8d5e) (w 0x2ffe1d9828497fb 0x30061e583b90509 0x1d42601c9d9123a 0x22944514ac39586)) (q (w 0x1a6c602c86d1147 0x28fa604c5ff180f 0x164a605ca3d0eea 0x303639e85df02de) (w 0x1efa607c06302a9 0x554608c7ff117a 0x305653588369827 0x282460bc2df174d))) (q (q (w 0x1fb41344c199336 0x273403b8bed107e 0x1a6c3d588a89837 0xe419447ab904a) (w 0x307e0188080983b 0x20ea610c2990651 0x30963e18c23914a 0x552069c0d3060d)) (q (w 0x145c46d4c27984a 0x2240cc4c298a22 0x30b65e689ae9857 0x1072617c35b17d5) (w 0x309c5f64c31903e 0x1e5c5434c2780ee 0xd6c5324c338f32 0x7840eb891c986b)))) (q (q (q (w 0x1e4c3c88004986f 0x1e4e0b581b88f23 0x30bc19480391739 0x2e7617e835b1802) (w 0x1f0c61cc8a50fd1 0x30f60eb85f89877 0xbcc61fcbc10aa1 0x2e2a620c7010232)) (q (w 0xe400c80cd0192 0xbf41ad8c2f0652 0x2e2e2e48bbc819b 0x2e725b8c65d16e1) (w 0x1dca5cec21b04a2 0x98c51287e717d2 0x2d0c03881df05ba 0x6401a80b911ba))) (q (q (w 0xc9436983010442 0xafc11d821b0652 0x54a131c2b5057a 0x72c5374b43822a) (w 0x1f0645987c0977b 0x310e0a78be9903e 0xc0c1c64c45883a 0x1c041f1833c988f)) (q (w 0x312e39b876a9893 0x31365128aa312a9 0xcd619e86ad0669 0xcf64e7835f136d) (w 0x1212627c1131279 0x119c5e74c518ade 0x314e2b78bcf8476 0x18dc15e8c4b13be))))) (q (q (q (q (w 0xc5a62ac7050c2a 0x31660aa8c579822 0x185262dc06d02a9 0x95c1a08c4b18a6) (w 0x1cbc02f821b18aa 0x1c1431b86e90c66 0x95c1a08c4b13be 0x1cbc02f821b18aa)) (q (w 0x1c1431b86e90c66 0x31561148c1a98a7 0x1c0462ec2f30675 0x20244e389ad0232) (w 0x1dc5f688350f5a 0x15bc5128a1508ce 0x95c15e8c4b0ac2 0x1cbc629836506be))) (q (q (w 0x17c11d821b0e0a 0x1ba430a86370c66 0x273c5e68a0498a7 0x315662a899498bf) (w 0x28525e1c7011785 0x2f445634c618ade 0x1d0c30a823b08ce 0x2e225e8cc530eea)) (q (w 0x2e2610d825705fa 0x314e2a886b90675 0x1c143a0872b0ee1 0x13cc2598bd10c6e) (w 0x318e02f844f090a 0x1dcc5e7cbcf13bd 0x18dc382836518c6 0x13cc15e827d0c2a)))) (q (q (q (w 0x9fc2b7844f090a 0x213c6264c6380be 0x2fbc41a8c4d8f5a 0x5dc0dd8467142a) (w 0x31963c583c1086a 0xcac36983010ee6 0x13cc2598b010bd6 0x1bb4397844f090a)) (q (w 0x1dcc2998c6498cf 0x121427984b30db6 0xc7c376872f089e 0xaf42b78c6318ce) (w 0x2f442f5827d057e 0x18cc31b86350c2a 0x3196382821b00be 0x314a634c6b90aa1))) (q (q (w 0x314e3808809109e 0x314c3d6881b1691 0x306c62f81e10232 0x88463287410efa) (w 0x119c631872f18ce 0x18cc11d821b0e0a 0x2f4437686150c6e 0xe3c15e82bf04fa)) (q (w 0x15bc22784850966 0x271a60dc05f04fe 0x119c6168c638efa 0x8ec60d89b5178a) (w 0x15842b782510c2a 0x1cac3b88bce9837 0x121427986370e0a 0x2f3e30a805f089e)))))) (q (q (q (q (q (w 0x1cbc19486d31689 0x18cc3828bcf0dda 0x2f4410d8b010c6e 0x13cc60d82bd0bd6) (w 0x15bc2278561090a 0x2e2c4aa4bcf80be 0x16fc0f5826308ce 0x6401e85410b2a)) (q (w 0x1df436c8301183e 0x10e45ef8329064a 0x12cc2758bcf06ca 0x306c2b084850952) (w 0x1c1415e82b50ade 0x2c0437686150c6e 0x2f44227821b00be 0x2fa40a942638bd6))) (q (q (w 0x2d125efc41f179f 0xa141d9838306fa 0x15bc24284b509e6 0x1cbc19482990ac2) (w 0x95c1ad82fd1732 0x1c142278b0104c6 0x18cc02f821b0bd6 0x98e3768bd10c6e)) (q (w 0x2ec2319c11918a5 0x22ec3a34b018b42 0x2d1637186610f46 0x5525d8c40b0ee5) (w 0x8a41344c1b81ca 0x1eb4404833a98cb 0x31ae0b5819298cf 0x31b602f844f18a1)))) (q (q (q (w 0x2ea637c0630179 0x1acc3a54c71811a 0x1e8c3ff88bb062a 0x11e461689b48fff) (w 0x31b2616c23b08ce 0x1df46168c738ac2 0x2ce2616c615138e 0x98420f4c758a22)) (q (w 0x1ff440d81530626 0x46462987ad0f7a 0xe8437281e105e6 0x185411d846718be) (w 0x30b4639847908fe 0x31de2b08a2498bf 0x2c6e3e28b1b0629 0x2f345094c798d3a))) (q (q (w 0x317c6398c7b88f2 0x2f4430a823b08ce 0x19c2ce8b7a98bf 0x53c0a985ff01ca) (w 0x2dec2f78bb696f7 0x31cc23c89cd0a22 0x1eb43de88671172 0x1ac429685c718a6)) (q (w 0x31045e181190b86 0x98c30a823b08ce 0x1b944eb89c912be 0x273a5dbcbd113ba) (w 0x30b462f8bb70ac2 0x314c56785fe976f 0x289450a81190a22 0x119c639847f08f2))))) (q (q (q (q (w 0x2dea567c6150476 0x314c3d687bd10ce 0x310408c85110a5a 0x11fc23c8a25142a) (w 0x2b3c2cb8c7309ba 0x294c30a823b08ce 0x28fa567ca01131e 0x1eb445c87470cc2)) (q (w 0x46435885ef18a6 0x11fc5128c411786 0x2b1c3728acf18e6 0x30b45db84130efa) (w 0x2b3e30a823b08ce 0xa1404882e70175 0x6ec098816d0032 0x255447583f70bce))) (q (q (w 0x17c10d844f126a 0xf14048819896f7 0x640b68103050a 0x179a5dbc1310376) (w 0x77c5bd45e787ee 0x13cc0df81d70396 0x121425a84f709d6 0x30b62f5805f089e)) (q (w 0x31062a68add0bf9 0xb8433085951811 0x24d45bd8a3f176e 0x66c02f821b089e) (w 0x14442f585e707ee 0x13ac25a8251142a 0x113c24284f709e6 0x1f343df4b7b80be)))) (q (q (q (w 0x16841d6814f030a 0x58c0848b7b01c6 0x17ac1fb81bb0bce 0x113c24284f309ee) (w 0x2e2c4a2416380be 0x179e2338c750a22 0x179c2ff8c4d10cd 0x30940a945e788ce)) (q (w 0x2dee03b8bef0f9b 0x1ef454380dd029d 0x213c3cc87ad0f2e 0x129c5518a6f108a) (w 0x28344f08b39128a 0x16742cb8b7b12d6 0x179e26e84670bce 0x25523cbc1131289))) (q (q (w 0x179e2f38a250226 0x2fbc28885a117e9 0x58c0f58a15126a 0x15bc2428c2d0bce) (w 0x119c227877d0ac2 0x2b3c128861500be 0x11e462a89d282c7 0x185411d846718e6)) (q (w 0x58e563816304c6 0x58c11d846718f5 0x179e6398bd10c2a 0xd3c13c87630e81) (w 0x1b4c368865d070e 0x1d065f78c18870f 0x1f0c3d387e91076 0x1dc5f1479988ce)))))))) (q (q (q (q (q (q (q (w 0x7843a4879902a6 0x1d023ccc1090e62 0x22ec3d187e5106e 0xe8437284670f32) (w 0x1d0439583868e83 0x1c1463684b308f2 0x98c5e886350476 0x179c30a8acf0dd6)) (q (w 0x30621c3c56102c6 0x207c3d287e7179a 0x1e2c3b983db0836 0x784209823b0bd6) (w 0x1e6608481bc8e83 0x1b6a3d1c07718c9 0x1d023d2c533060a 0x1c142f383a1070e))) (q (q (w 0x98c5e8863708ce 0xe1e30a847909e6 0x179e079816b01ad 0x266a3a0c533060a) (w 0x8ec209838717ee 0x11e4131861508ce 0x26543be89ac870f 0x2f14131838702c6)) (q (w 0x113c2b08c5082c7 0xe1e5e9887284c7 0x58c131461581b2 0x1dd44d6416380be) (w 0x58e2b981628f4f 0x2d405e808f0a49 0x2b842ff47ad83f2 0x3102422c41d1077)))) (q (q (q (w 0x1f405b484f8a22 0x2d426785249177 0x231c3f14a6f817a 0x64a404c809150f) (w 0x1c0461f4acf82de 0x2dee0b581b49673 0x1d225c5c6610e8d 0x17d25dbc6690756)) (q (w 0xafc05a4bc595ba 0xe061c083d4979b 0x1cfc12b84030ee5 0x2a21eac21b04fa) (w 0x229446040a9857e 0x305c35987e90e92 0x19841d086e516b2 0x2f461df8bfe8807))) (q (q (w 0xf545e9c29907ad 0x86c5ce8b99019a 0x18d402f844f0e0a 0x3363be86ed0c6e) (w 0x17c12bc21b04ad 0x10743dd833487ab 0x18de2018a268c6b 0x155c3ddc56b1465)) (q (w 0xd6c397455782c6 0x58c3dd4b9d8dda 0x2ffe5c1826a97ef 0x99231bc637133d) (w 0x33431b4c198fda 0x28c4516815101b2 0x22943e184f30eea 0x231c31989b90fd2))))) (q (q (q (q (w 0xb7c03b826b0fc6 0x11e4503877d13a2 0x15cc481847f142e 0x1dec0b1823b08ce) (w 0x107a066c55717ee 0x30d40df899f0742 0x44c4a4840b037a 0x18cc4dc80cd0212)) (q (w 0x1f8c45988c7103e 0x281c03b826b0fce 0x13dc23f8479142e 0x119c382823b09e6) (w 0x274416f87751462 0x1dec2b989030efa 0x3360b1855717ee 0x98a2abcc43083d))) (q (q (w 0x107a066c05f019a 0x186a131c3a703aa 0x18de18b86338d6e 0x209c459880710fa) (w 0x2aa3f3c8c5117e 0x30ec0aa47e9857e 0x9aa403c07704d6 0x4409f4bf780ee)) (q (w 0x1ad43124c25802a 0x2f4261fc551185b 0x310e220843d05ca 0x10f422182e714d1) (w 0x1b4c1488326989b 0x6ea628c2970eae 0x1c09f4c53814e 0xbf40a04c558012)))) (q (q (q (w 0x1bb414c83290602 0x31546128239046e 0x317e04681988283 0xbaa636c6830509) (w 0x10f415d8c738526 0x2cfc43e4c758882 0xbf460e8c2e967f 0x110c1488324983b)) (q (w 0x1dc03888da98f7 0xed41e2828498fb 0x31fe2ed876c878b 0x2212573cae7127d) (w 0x189c3a48aed95da 0x1542640c60f0cc2 0x2b9a641c62b15aa 0x3202573c1090226))) (q (q (w 0x8dc1934c818dc6 0xc92642c27905fe 0xe44fd4c878442 0xbf41948beb0192) (w 0x322e35a86289913 0x323634987070c49 0x1a4c647c8b31141 0x1a4a444c6271112)) (q (w 0xfd41e24c9194da 0x21f2649c4410886 0x2cfc30d487d9166 0x325632f87569167) (w 0x2212445c8a51115 0x122c3244885950e 0xad40968258950f 0x325e1a6834f0436)))))) (q (q (q (q (q (w 0xd3264cc4670c85 0x326e1fc876b0c5e 0x327611d810906a1 0x2f4a43fc8a510fd) (w 0x2296195832906fa 0x1a6c41ccc8f1071 0x1454647c49517a7 0xad42204c9f80ea)) (q (w 0xefc5e88aab1943 0x110c1738aaa9947 0x2741644ca5887a 0x2f446518aab05ca) (w 0xd32651cca5077e 0x14a42a84ca784a2 0x32ae64585509953 0xe32656c3ef0509))) (q (q (w 0xfe41a64caf82da 0x115430e4cb18e1e 0x32d61fc89109967 0xbe01780310649) (w 0x18fa58bc2b7162d 0xbfc58b4cb780a6 0xcbe2218329065e 0x32e63a38a990d35)) (q (w 0x190c65dc6cf0ed5 0x115424a4cbd8e16 0x330628a8494997f 0x330e36086d70655) (w 0x12662c4d90131 0x32841a6479f8f3e 0x9541a84ca187ea 0x11041fa8bd0998f)))) (q (q (q (w 0xb844754cc98886 0x3336236862a9997 0x1042667c09b0179 0x1024590441186fa) (w 0xf5e13e83d69643 0x1dac668c2c10699 0x334e38787370812 0xbf453282bd06a1)) (q (w 0x20e641c849299ab 0x329a66bc60f0c4d 0x33542084cd98e26 0x3084195441194ca) (w 0x336e33c87729843 0xd2a412c8271049 0x145434d4cdd856a 0x33865908a6499bf))) (q (q (w 0x18a2671c0350331 0xba2672c46d0c1e 0x1e842084ce78522 0x104617e832919aa) (w 0x3392670c70f19c1 0xb844644ce58dfa 0xfe43878a6499d3 0x33b604f84fe99d7)) (q (w 0x33be17e8cd316fd 0x2d2678c2e111d1 0x236a679c05100ae 0x16c1a64cf585c2) (w 0x33e628a88c899ef 0x86c10e8cb11321 0x33f615d8b7099f7 0x33fe1e383b70509))))) (q (q (q (q (w 0xf6613a827d07b1 0x340667f82bb1895 0xaec681c6d30ed5 0x34161fc84411942) (w 0x341421e8c730881 0x33742204c7387f2 0x1be452c4cdd87ea 0x284c1d389229a0b)) (q (w 0xce41ed876c9a0f 0x20aa684c6b30e62 0x2b6a43dc4a710f6 0x1db2685c2fd0252) (w 0x34365b88285080a 0xcbc36986570ead 0xcbe1e1843d0652 0x1dbe3b786c70ee1))) (q (q (w 0x1dc601a829b046d 0x1fa204bc037012d 0x15c05447e980ae 0x1dc610c87708153) (w 0x1222183c21d060d 0x19643444489889e 0x120e22784828d13 0x1212309c4530c25)) (q (w 0x11342324485889e 0x96610d825888cb 0x1a2a243c44f090d 0x195c33a468b8cb2) (w 0x19de32b86768ceb 0x8da339c6570ce5 0x86411c42378432 0x8d610c82348473)))) (q (q (q (w 0x30d2617c6ed185d 0x1bb45cc4c358e12 0x34e1c480d29733 0x33aa1c4c7091739) (w 0xd646854b9d86ae 0x2c5e10c8b1699d7 0x932337c64f0cdd 0x111422e424d8426)) (q (w 0x11de223847688bb 0x19fa22dc44508b5 0x194c308467f8ca2 0x8c610882308c23) (w 0x300a568c6f115a1 0xd6c60e4c0392c2 0x297637e8a5c983b 0x3142624c11d1891))) (q (q (w 0x1c4c5d44c51879a 0x2b9e08c8ae69753 0x32123f3c6e70fcd 0x7cc65242818502) (w 0x297e3778a5e990b 0x2e22641c6fd1905 0xb8464f4b898de2 0x32962198d00993f)) (q (w 0x328a64dc70f1935 0x1a9c6844ca383e6 0x1e8666a87a09a03 0x123cec79d0009) (w 0x1e6c00247958f2a 0x31e3da80c6800b 0x9ca3cdc7ef04e5 0x1fd413947b58fe2))))))) (q (q (q (q (q (q (w 0xa3e3fd828e84e7 0x129a3f7c841094d 0x211c25347f19086 0x1fee42484a68feb) (w 0x161a253c84b094d 0x21dc308458790b6 0x184643a86109083 0x1aea421c8ad0d75)) (q (w 0x231c3e846bb915e 0x31e46380c68fa3 0x161a147c8bd051d 0x22f44214587917a) (w 0x1ec643887b09087 0x1f4a3e2c8710f89 0x209c3e747d390e2 0x1ece41387b28f9f))) (q (q (w 0x1fba3cdc8b50f35 0x22d430847ef916a 0x1e5645b87948c23 0x1fc23dac8b70f69) (w 0x22c43ee47f1916e 0x209e458882a8fbb 0x12415c8b1105d 0x225c1394005912e)) (q (w 0x1fd644b87f484e7 0x1f5a3e5c8650f95 0x219441847d790ca 0x1e76432879c905f) (w 0x1f823fdc8650ff5 0x20643d747e19032 0x12c625880188f5f 0x62228c4510031)))) (q (q (q (w 0x259400c444d889a 0x20c64fb80189033 0x62227c44f0031 0x12ac00c445388a6) (w 0x12de25b80188957 0x62423c9ef0031 0x272c00c484993c6 0x216e4ff80189097)) (q (w 0x62432ca030031 0x26cc00c487193ce 0x21de4f9801890eb 0x6244bc8fd0031) (w 0x266400c48ad93d6 0x22c646c8018915f 0x12ea00cc9210031 0x25a425d4017802e))) (q (q (w 0x3600684ba916b 0x22d2009c0130975 0x87c30944bb930a 0x34e10e80d28c27) (w 0x20c240cc20f1031 0x87c22948319306 0x22d63768c1c88a7 0x1842420c2171081)) (q (w 0x25e44234611842e 0x21264b68848908f 0x216a425c9611095 0x2644432485b931a) (w 0x21c64b8887090cb 0x21da43ac95d10e9 0x23cc44b487792fa 0x22b64ba88ac912f))))) (q (q (q (q (w 0x22c2457c959115d 0x245c00c48b191a2 0x22de3788c508033 0x2d6245ecba90695) (w 0x108c65248c78dce 0x18de114863691a3 0xc4a46cc2290c3d 0x2df247ec229161a)) (q (w 0x89c490c2f705ea 0x8da4b2c311062a 0x25a61958c210062 0x1b9c58c8a6b11f9) (w 0x4c00b89fa91fb 0x186a4ccca4d001a 0x107c357881d14d6 0x1b9c1148661177e))) (q (q (w 0x4b4092844c9367 0x4b409289fa9397 0x279e319831293c7 0x231445f8bf310fa) (w 0x1b9411486610e92 0xf8c08e833893d7 0x27ce3718b5c93df 0x27de2e985d90025)) (q (w 0x19d44ffc2a10eb1 0x2c365908b089407 0x2d66171866119bd 0x2d764cd846d1345) (w 0x2ddc3b682c5081d 0x11bc5ee4ba98e6e 0x2efe2a7854d0a5a 0x30762e785cd0ff5)))) (q (q (q (w 0x28f2501ca030ea9 0x1a6a628c6dd0dbe 0x337e1368ca59706 0x33f2684c0710a2e) (w 0xb846844cfd8526 0x200c43f861a9a13 0x1b9c4f583130d5e 0x1102685c6610452)) (q (w 0x234667f88d107fa 0x10f417282e71959 0xfd42204cad8886 0x343e6568cff05ca) (w 0x10f2688c4550a81 0xe844d948d191a2 0x344e0f089b385be 0x27ae4f586b31a15))) (q (q (w 0x2ed2685ccf306a1 0xe41934d1583c2 0xa0614082ff1a2f 0x10f445b82b7050a) (w 0x116a197c32f0886 0x1fbc11588b79052 0x1444283861b0c32 0x1a6c35787330b3a)) (q (w 0x29fc45189f30ea2 0x107c40e882114d6 0x346616f86610dc6 0x346e19287710331) (w 0x29fc30d86af0e8d 0x125268ec6e314d6 0x2fd424a4d1f8a22 0x185c3f6826c97eb)))))) (q (q (q (q (q (w 0x34545fa8c0910e6 0x144403b82df03c2 0x348e14e86749a43 0x348a692c1e11a31) (w 0x1d641938d2789ae 0x34a636386cd0eae 0x1d6c3ac82971621 0x8fc1228b7c9623)) (q (w 0x34b639b876c9a57 0xcba697c6790d25 0x8da197c3c30de2 0xca401c8d31853a) (w 0x1d6c3ac86d3064e 0xbfc14083289a67 0xb9c17282848503 0x34de0858bdc9a6b))) (q (q (w 0x11ee321847b0c95 0x34e6283850d094d 0xcb433a86d30eb9 0x6643b8808d011e) (w 0x198c3484d3b8de2 0x34fe07081549a7b 0x1a6a6a0c24319ad 0x32ba57bc5ff15ee)) (q (w 0xccc1354caf85fe 0x17043b44d4382a6 0x11ec31d4d458cf2 0x8ec12d861b0c1a) (w 0x11ee38886790d1a 0x351e32786510d25 0x3526109821104c9 0x35a6a5c7c71151)))) (q (q (q (w 0x5ac18085350266 0x34d447340d781e2 0x350a29ac989149a 0x246a6a1c7ed0f8e) (w 0x19ba6a6c8d503fa 0xce2337c7fb1122 0x353e085889185f6 0x4ec6a8c3f7069d)) (q (w 0x254438a82fd06ae 0x1c3469647159386 0x271c1ff893c9aa7 0xfdc1fc89549aab) (w 0xd5c5f54d559aaa 0x356626b86749aaf 0xffc4a84d5b8eae 0x13e42ee89989abb))) (q (q (w 0x17763868c4b1aa6 0xce26a9c6790d31 0x8841964d5f8d72 0x1cec3ac4d6181b2) (w 0x359604d81bc9ac7 0x1f040aa8d6104d9 0xa8c04b4d619702 0x1d740cc85411a76)) (q (w 0x25e37885bd020a 0x4140cc87710659 0x25a69dc6f10b7a 0x1ee204bcd3b0da6) (w 0xa4411b47b9800a 0x1c8434e87229a77 0x235c0f4891c8e43 0x42c06d814e9acf))))) (q (q (q (q (w 0x350c61987f29ad3 0xe8c20e83dd07c2 0x1fb46a48825083e 0x18a2619c7c71ad2) (w 0x25c4984d698486 0x1d6204bc1bf03ae 0x2ba42ee8d6b89ae 0x16ac4cc45dd8e6e)) (q (w 0x1cdc574875909ae 0x197c22a8c8e9adb 0x16f4082875d0a82 0x35742ee4d6f8de2) (w 0x54c4ed8ad30222 0x292c3a187c71866 0x22a457b4c3393f2 0x35bc4988c3310e6))) (q (q (w 0x157c50880770a22 0x25c3788a590e6e 0x1c8452c4c338a5e 0x21ac4508af69abb) (w 0x284403b85111ac2 0xbf46ae87370abe 0x25c3788c331386 0x25e3908a210a5e)) (q (w 0x1a52619c0db0f39 0x5c4254d619a96 0x1a6a6b7c00d0026 0x144424a826d0c2e) (w 0x157c5084d7180ee 0x228c51d8d711ae7 0x207c4108b8116d2 0x1c8451089db083e)))) (q (q (q (w 0xe3c1e183cf186e 0x90419d4097812e 0x3400988649aeb 0x1fc05f4d7794aa) (w 0x1de46964d798112 0x333e03d8cce9af7 0x17fa6bec3ff087d 0x19443484d7f8a1a)) (q (w 0x186c4bb4d818c9e 0x34da6c1c211042e 0x1dc0a94d37822a 0x115406c8b869b0b) (w 0x144424a81550bfe 0x11ec5224d8780ee 0x13c017808088f7 0x156c05d80b90852))) (q (q (w 0x2ddc27784f509fa 0x16e433a85e10546 0x2afc57485dd1ada 0x2964569870d0abe) (w 0x276c47383c30a5e 0xb8416f87211442 0x1d0c37880970596 0x198430c4097828a)) (q (w 0x112c4f689fd0bbb 0x204c1d845e1888a 0xde61bc879b0763 0xdd41f58273102d) (w 0x1d1c32a83789027 0xdc23243798ea2 0x6642a084d589aa 0x1d1a4fec6f3020a))))))))) (q (q (q (q (q (q (q (q (w 0x7f467a4d898caa 0x362e297855f13fa 0x362e6c5848b13f9 0xe6c6c6c7350e95) (w 0x9a4307847a9b1f 0x52c19682210c36 0x27ea0a5ca3b01b2 0x54223dcd79199e)) (q (w 0x1dcc08486d30296 0x296438683ff0ab6 0x284403b8bef08ce 0x1a442e086790abe) (w 0x254429786f30bea 0x24c41e08a210396 0x23143f687c713b6 0x228c45f887d16d2))) (q (q (w 0xde4461886f1182 0x198416b82cf130e 0x28ec37181d705be 0xc2404b872114ae) (w 0x144423d8a108297 0x14bc6c5447b8a02 0x16540a54ccf8782 0x254406b847b199e)) (q (w 0x6fc0eb81cb1262 0xb8447382cb1442 0x35e39082df13b6 0x2da44378d871ae5) (w 0x231445f88c30f8e 0x19844c3830906f2 0xb5c1678a3b0dc6 0x52e29786f305be)))) (q (q (q (w 0x1444508855f1441 0x270a6bcc5ff08f7 0x4245ee8b9d022a 0x5540a98a5901b6) (w 0x363c130822b0fe6 0x21a43e38a7f1a3a 0x261c0a58d7910e6 0x198451089f91496)) (q (w 0x25c52b8a3b0dc6 0xb7c4ed82d7059e 0x333a06bc0d70e42 0x16542d0893103fa) (w 0xb7c47389db01ae 0x1c8452b8a2105c2 0x8f41bc40d7812e 0x1fb468e826b044a))) (q (q (w 0x2844454889f00ee 0x1dcc33c855f0d26 0x296438683ff0bc6 0x261c18487470e62) (w 0x276c51d86e30cc2 0x228c23d869a8297 0x254438a814b1182 0x75c0f081cb13b6)) (q (w 0x35c52b86611442 0x52e39080971476 0x27ea1bcc5111811 0x35ca23dc1330272) (w 0x1984510814b06f2 0x25c3908a571476 0x1444647414b81ae 0x157c22a8a1100ee))))) (q (q (q (q (w 0x1bcc29781050a82 0x52c2ca85a11262 0x288452b866101ae 0x25e04b87211476) (w 0xdc206bc77915d1 0x52e192832d05fa 0x10fa38ac1eb1af9 0xa430f4c8f9556)) (q (w 0x116c3cf882c999f 0xca26bcc4450052 0x34b26bec2fd06ae 0x11145f34d878816) (w 0x194c30d4d8b888e 0x364e15483369b23 0x1d426c4c64f1b11 0xe546c64d958516))) (q (q (w 0x36665fd87469b2f 0x18a2075c7b901d5 0xa9c66b47b98096 0x1bdc38f4d9b8556) (w 0x1ee602487b89b3b 0x23ac4aa81f3191d 0x1862647c99114aa 0x1dc1344d9f8c1e)) (q (w 0x333e1158cce9b43 0x368e37883c315d1 0xd5c37883c317d5 0x218406d85a69b4b) (w 0x369e5fe87f517ba 0x36a619686d30eb1 0x36a26d5c6f10786 0x14bc2a04da98de2)))) (q (q (q (w 0x36be32f87549b5b 0x36426d8c0770925 0xa2c3a44d918c9e 0x2fec3a44db38cda) (w 0x36d6281849297f7 0x11326dbc0c301d5 0x1dc0aa4db9807a 0xe541ef841a9b77)) (q (w 0x19b45cb8db29b7b 0x2d0e0328b429b67 0x3400b8013108d 0x36561468d949b7f) (w 0x3706115806b04d9 0x54c0aa80491b6d 0x216a6a4cd4904d6 0x30e41354dc3820e))) (q (q (w 0x30ec1364dc58f86 0x7ac0bc4dc782aa 0x36e610c8db89b93 0x1f1c3f68dc11a91) (w 0x35be4ec8d6e9a93 0x23a26e5c1110675 0xd526e6c8cb0b7a 0x1fda6e7c1090476)) (q (w 0x21c2166c2cd05aa 0x287c00b800d0026 0x2dae5b584949ba3 0x205c1f64dd38bfa) (w 0x10745b0826a87db 0x375e36787729bab 0x17fa6ecc52f0ab5 0x207c20d4b6d96da)))))) (q (q (q (q (q (w 0x2fa40aa4ddb8f82 0x377e43785fe9bbb 0x9aa6a0c6ff1a81 0x308c24a4de1910a) (w 0x4146be4de38f86 0x37963798d7d8782 0x54a6f3c24304d1 0x69c05c4de98f8a)) (q (w 0xf6c21d41a7817e 0xe0c1404deb871e 0x2fac45a82369bdb 0x11926f7c35b0dda) (w 0x20444474df1801a 0x16841d38b549be7 0x2dce5b9841a96ab 0x29ee0a98a7b0669))) (q (q (w 0x35da57acaf50fc5 0x17e26bbca55002e 0x37843144df595c2 0x378630786ff0486) (w 0x54a6fbc77515d1 0x37ee1358df99876 0xd34532823b0212 0x2f5c1a84a6585fa)) (q (w 0x375440f823b0f82 0x158404b4bd7883a 0x37fe33f86929bfb 0x35c2700c6610d35) (w 0x20845c08b691146 0x350c20e4d71903e 0xb7c2fe8873104a 0x381627a87729c07)))) (q (q (q (w 0x328c62182c517a1 0x17fa651c1f3190a 0x1da452a450f8a1e 0xcaa703c6590cba) (w 0x29842fe4e098da6 0x3422706c1551c17 0x1cc43b54e0f8442 0x384e70581529c23)) (q (w 0x625b5cb6b0be9 0xc9270ac105020e 0x328c46d4e178782 0x38664b68a0f128a) (w 0x34926b4c6ff1ad1 0x1dc40c74e1b874e 0x29fc6cc4e1d865a 0x29e419c4d9994d6))) (q (q (w 0x30142fd4e1f9036 0x1ccc3a345fb8d36 0x19a4561841e9c43 0x3d470a4ac3874a) (w 0x18e416082569c2b 0x1f046184e238c7e 0x184e32d86129863 0xca2712c2430c69)) (q (w 0xb143444d179a2e 0x38a66b58df69c4f 0x1d4264ac38f1929 0x23c0cc48b39166) (w 0x1a6c6a188a89c57 0x288c5328661136e 0xf6c38187750e56 0x22a46a9876e9c5b))))) (q (q (q (q (w 0x26dc7018d430b82 0x10741ed8e2d0712 0x25c28882df1ae2 0x281403b89cf03c2) (w 0x26da6a9cdfd1432 0xf6c4548a651a86 0x35c4330841d0d36 0x1ca4511851105be)) (q (w 0x1c0c03b81e10eea 0x350e206876a94cb 0x38b61ad8cef1bdd 0x386c34d8d491151) (w 0x144403b81e10cc2 0x2b2c5114d4985be 0x165420f838f1a92 0x299416f8d211ae2))) (q (q (w 0x25c37683091aa6 0x273c0f08a1d13ca 0x29966fe8a19140a 0xca2653c407194d) (w 0x2892690c1051802 0x30ba532cdfd14ca 0x33bc7168757053a 0xd6c37687750e6e)) (q (w 0x354e5118a251a93 0x35c63b886d90659 0x299604b856f14c9 0x251a70dc2430cfd) (w 0x328c46e4e2d8222 0x35f458089249c5f 0x2992580ca050a22 0x35f604b8dfd1682)))) (q (q (q (w 0x19243988c9b1449 0x198437182fd1602 0xe246fe856f1432 0x29941b286ed1afa) (w 0x38bc4a34b01812e 0x2c04717c1cb03be 0x37f44b88a1f1afa 0x354c04b8a6506ca)) (q (w 0x37f404b8971143e 0x354e277868a9603 0x27f468481fd11b9 0xca419286d90442) (w 0x168449283c1020a 0x29941b286ed0b2a 0x37f450c8661012e 0x328c71681529c63))) (q (q (w 0xb8443988dd0f8e 0x1dc7188379176a 0xd944b88a1f140a 0x2c044db809714ca) (w 0x35f46fe8a190cc2 0x38ba1bcc0970ade 0x35f41bc8971143e 0x25c53283651bfa)) (q (w 0x2c0629e832486f3 0x35c7148675053a 0x1bb43c183c30e6e 0xf0c6998a2506ca) (w 0xd941bc8a230f06 0x25c3768dfd14ca 0xde66cd841c812f 0x1b8c22b866b0c31))))))) (q (q (q (q (q (q (w 0x4441f183388cd7 0x1196269846494cb 0x1bfc1f08249066d 0x111424789e09afb) (w 0xb405d4dfd888e 0x172c2fe402d817a 0x18e4066863a9c5f 0xe843a440cd8e06)) (q (w 0x75c2d08a849c63 0x8ec084834a9c67 0x38de27984889c6b 0x1dfc53483bf18f5) (w 0x38e63878c4a98f7 0x23461fc870f11a1 0xcac71dc03d046d 0x1c4c6634e3d9842))) (q (q (w 0x38fe4518698998f 0x153a65bc051196d 0x2b742a74e418d62 0x1de44684add8bf2) (w 0x390e3bc8c4a91a3 0x1a6a722c09d0369 0x11ac3124e478a2e 0x30142ff4e498cf6)) (q (w 0x1d42726c6991c97 0x1ac456e4b3f967e 0x2ebc3a84e4f9772 0x39466108236975f) (w 0x14c42a04e538656 0x395e383862a9cab 0xca272cc6f90e31 0x322c52e4e5b8de6)))) (q (q (q (w 0x3976382872e9917 0x58e31c81630c75 0x397e0e885c90bf9 0x398607b807d02c1) (w 0x398e04e82b50169 0x30d2668c2c519a1 0x33de17e870919ee 0x1cdc3ba8cef0eb1)) (q (w 0x13c05c4e658dda 0x1a0c6818cb09ccf 0x16c12c4d0384a2 0xed469a8bd49cd3) (w 0xf242de8abe876b 0x43408b879e9cd7 0x39b65fe84a7177e 0x1892737c2970875))) (q (q (w 0x110a738c54d15aa 0x1772739c1fd1a6a 0x18a22eec60f0dc6 0xed46424e7595aa) (w 0x1dbc15d83c4876b 0x2f540f583ff087a 0x39de3818d2c97ab 0x1dbc3b68cd116e1)) (q (w 0x18bc12c4e799642 0x7cc69a84389cf7 0x39fe3be876c9cfb 0x1b4c6688e7b1961) (w 0x1df4397876d0ede 0x1c243be8b370e12 0x39ee1108d1c966f 0x30fe5398b2b187d))))) (q (q (q (q (w 0x124a740c2b504b1 0x16c43ad4e83906a 0x343e1038d0e9d0b 0x2b72743c60f0c35) (w 0x165c2e18e898a56 0x2ed454087509d17 0x107a746c59d0cce 0x15426cac3a51b2a)) (q (w 0xe844f54e8f8232 0x3a4e0eb85fe9d23 0xc9419483011b71 0x3a5e071814e9d2b) (w 0x150274cc1e1029d 0x1f1c6c24e959d2a 0x3a760e78bd89d37 0x3a7e2e481c515b9))) (q (q (w 0x1b7438c4ea1823a 0x1c7436f89ec9d47 0x2a2a752c9b10df6 0xb8c20e4ea78126) (w 0x3aae2ec876e9d53 0x1d62756c3c90eb5 0x176c3b74eaf8792 0x1bbc2de875c9d63)) (q (w 0x2cd639b8b349d67 0x220a60ccc191105 0xd941944eb597e6 0x39de3ba8e769d6f) (w 0x27e275cc7e504d9 0x362a75dcea50ae6 0x111c74788551846 0x279438088fb0892)))) (q (q (q (w 0x3aec2b0856f13c2 0x26c64d88ea513f2 0x18926c5ce1f0835 0xe143b64e1f8cf2) (w 0x215c35d4ea58716 0x3aee41288828d77 0x203a75ec2010c15 0xf8c0d087d38fa6)) (q (w 0x156a532c11114ca 0x1dc5b741398272 0x186453686909d7f 0x3b0e36780cc9d83) (w 0x111c2478c150bc1 0x1cc0a945e1888a 0x1da4713876c982b 0x3ada762c7031c4f))) (q (q (w 0x1b9418a4eb78dda 0x77c5ec4ec785e6 0x3b2632f8eb297b3 0x1f4e0d087d30671) (w 0x182a1b6c30906d9 0x1bec38f4ecb8bb6 0x19de15186768e3f 0x39aa582c7851609)) (q (w 0x1cf42c94e6b8dde 0xb7c34c4ecd8ba6 0x297453a8dfc9d9f 0x3b4622489e10a22) (w 0x1cba769cb2b0c51 0x17f276ac6ed06ca 0x17242fc4ed78b82 0x3b6e37c8b029db3)))))) (q (q (q (q (q (w 0x3b764f6857313f2 0x3b7676e856313c9 0xcaa76fc3f90695 0x2ba2770c0ff0de6) (w 0x1f741264e6f9cde 0x2ec63878bb09dc7 0x3b96387840b06a9 0x32ba773ca8f0675)) (q (w 0x23c0c84caf880a 0x1c4c5cf4ee98b6a 0x33b628d8cec973f 0xbf41ad81050655) (w 0x7845b34eeb8dd6 0x1a9434e833896cf 0x4c00b88968d3b 0x5da776c90b001a))) (q (q (w 0x2c8471c4385870a 0x1c0454783389c73 0x3bbe5398a790232 0xa841bec37d0509) (w 0x3a5a778c7590eaa 0x248418a4ef38382 0x6de1c281b69243 0xe1628981cf0bf9)) (q (w 0x35d277ac0fd1841 0x1fdc3ce8d75823e 0xb1c27e86889def 0x3bee26f84769df3) (w 0x153277ec775131d 0x3bfe2368ce515aa 0x22d419480c91031 0x83c4c08d489e03)))) (q (q (q (w 0x140405c4f03931e 0x4dc08088189e0b 0x7240ea8937122a 0x376c0a74f078192) (w 0x4241ad8cf707b6 0x24541d38f0701b2 0x376e781898b020a 0x376c783c1071031)) (q (w 0x34944bb4ddb8192 0x15ac4b9897f12c6 0x262c17e8329071e 0x376c376835b1e06) (w 0x2cdc0d48cc892c7 0xd6c0a0898f0efa 0x2f4415a805b0692 0x5065cc820f1302))) (q (q (w 0xd2603b846d1779 0x5024bfc51116d9 0x258c4af81450ac2 0x5040648f068283) (w 0xbf402d8f0100b6 0x263a0a0c35b0dda 0xd6c17e81411962 0x206a0a0c96312be)) (q (w 0x106c23686fd1da6 0x15bc2b0896b12de 0x25ba4b1c2170426 0x258c4bd4b378ac2) (w 0x3d4083881904aa 0x257c48a88a503aa 0x83c1c78bd11802 0x335478186ed1302))))) (q (q (q (q (w 0xd6c38482fd06a2 0x258e0a08c3507b6 0x2c5c40c829b19e5 0x233c20080f1050a) (w 0x7540ee8937122a 0x260410781bf0392 0x107475d8d829033 0x25dc37182df0cc2)) (q (w 0xf6c781898b1032 0xca445a832706a2 0x335437682fd12c6 0x50461a835b0e12) (w 0x257c5ce898e9033 0x23c20a0c1411032 0x5060a088198ae6 0x3682467c6610c35))) (q (q (w 0x153a4b1c2110426 0x1b7c4bb4cc98b82 0x50439089869a4b 0x368603881548283) (w 0x261a6edc6d90655 0xcea75dc7210ad6 0x25c4784ed38232 0x3c0e2b7896a9e03)) (q (w 0x203461c826900ee 0x85410981190676 0x5044ad87010422 0x159c7804f079032) (w 0x3c1c4b78ebb12e6 0x1bec692871c92df 0x153a0a0c14112b6 0x5044c3471d8d46)))) (q (q (q (w 0x2e0c34c414192de 0x19e42e0876e92df 0x1dcc368855a9a4b 0x8541098ed28ab7) (w 0x3b4e3be8ed49d77 0x360a76ac70b0ed9 0x261a6c1c9770cc2 0x13d42424f018ae6)) (q (w 0x19e43484f078c76 0x255c3728d829e13 0x3c2e5358d838282 0x3c362b7896312d5) (w 0x1f8a76cc1cb1db1 0x2c744c34f0f98ce 0x255c372871a9e23 0x3c067808f138282))) (q (q (w 0x1f947808f0d11e1 0x3c0678989871e16 0x2ca2785c3030699 0xa8c33a4b29871e) (w 0x16f448a4f0d89b2 0xe3c1cf87591e27 0x25ec2368bee9e2b 0x1dac3ac8b9b0d06)) (q (w 0x24dc48a840b0b7a 0x54c0aa811301c6 0x260410787c5107a 0x1dc377814112ae) (w 0x2456780898b0e6e 0x245648a87eb12c5 0x3c0a49bc6d10a81 0x7844c78775122a)))))))) (q (q (q (q (q (q (q (w 0x23c43848f011316 0x15ac4b949158ae6 0x3c4c3ad4915922a 0xc4c32f80e3071e) (w 0x1b9c4b9c61b062e 0x1f9458c8a6b12ee 0x1e0c2b7896b12c6 0x84410a891512be)) (q (w 0x262c0a08957042e 0x24562b988f11e02 0x202c58c8a6b12e5 0x1b9c2b988f11d76) (w 0x255c10b8211042a 0x24544ad8efd0282 0x8464bb8f011316 0x255a10bc5bd0eb1))) (q (q (w 0x23c637781411e2a 0x5044ab82111e21 0x245639c8a028423 0x390a4b9c4c10b4d) (w 0x33fa75dc70f07f2 0x1de41fc80d71a06 0x3bf63898981041e 0x10ec71482970ce9)) (q (w 0x1cdc3748cff1dfa 0xfe46818981041e 0x1be44c3877d06be 0x25ec4c7870112b6) (w 0x83e10886f50dfa 0x220c3f689631031 0x1cbc3228d8312d6 0xd7c37e897b0dea)))) (q (q (q (w 0x261c3be870112b6 0x262c108898f0df2 0x1be44c386eb041e 0x100c4bb420f8422) (w 0x257c0a089570426 0x231c4bb4403841e 0x5044ab82150426 0x1dd4478820f12be)) (q (w 0x263c201898b0e6e 0x1be44c3820f12be 0x1c8a107cb370422 0x255c10789870dc2) (w 0x319c3fe41418282 0x84676e88fa841f 0x1842109c44b1081 0x136433b42158896))) (q (q (w 0x112e3748df68807 0x3b4a308c35b19ed 0x1c140b146778e06 0x1bd63898ca682c7) (w 0x39fa391c6df0e3d 0x1bc458248198e06 0x23c60ff8ee89083 0x236247dc70113dd)) (q (w 0x1cdc71448d98dce 0x256e3808e8e92af 0x35b24afc6bd1a51 0x193c33749638dde) (w 0x25ae0ed8b548cdf 0x39924bbc6f31a41 0x1bc4699497b86b6 0x261e3798e949303))))) (q (q (q (q (w 0x343a4c5c7131a05 0x1bf461f498f8f0a 0x29960e48a6493df 0x2fea31bc6e70c6d) (w 0xa246d94b058dc6 0x2b0e16c8ac2966f 0x3b9a5aac70f1cf1 0x1c0424bfb8e02)) (q (w 0x9d417740838106 0x1b24320408585da 0x1dd44ab42ed8c7a 0x18f6204898a85df) (w 0x380a320c6e3166d 0x384619495783c2 0x38ec2a0498b8282 0x2cde3ad86d1053a))) (q (q (w 0x4141e78b0f1b52 0x23fa587c6ef0b7a 0x6625bccc7d16f2 0x30fe3ad8c339e1a) (w 0x1af434085d90ed1 0x1ee45be4ca78d7e 0xc4c15483750186 0x2dd419d8265062e)) (q (w 0xbcc40887ed17e6 0x2df60a082430dfe 0x2df4132828b0625 0x90c17987ed17e6) (w 0xac457a82648517 0x350412186ff1b36 0x1ee4061879c95eb 0xc5c30e833b0052)))) (q (q (q (w 0x1f8c58c8a6b14f2 0x26c417986e70fca 0x8a437f860f0662 0xc5a3dcc1410486) (w 0xbcc5f9828b003e 0x186a145c3311362 0xa2e14588830d1a 0x1fdc3dc826904ca)) (q (w 0x2bd430782430dce 0x3504328822905e6 0x1b9c145468d8282 0x9a41328d410ca2) (w 0xc5a145c60f0486 0x1ddc5bb47b9845e 0x2df6269875a95eb 0x33de2dc85ab1add))) (q (q (w 0x2fee53c8a7317f5 0x340e296810d0aa1 0x361a687c6fd08da 0xddc19b4d218e1e) (w 0x19845d74d2986ea 0x1bf45224d338a22 0x11b43124d6d8df2 0x5426c3c60f1b07)) (q (w 0x1de476a4d9b8232 0x28e46df4da98e6e 0x1cdc38786da9b67 0x54c0618d789b7f) (w 0x153a6fbc14102aa 0x34744344e03821a 0x1742714c661176a 0x15422e8c7f110c6)))))) (q (q (q (q (q (w 0x1862431c6fd08da 0x1ad435184570cc6 0x33946f9833a9ccb 0xbec19d4e798e02) (w 0xabc33f4e7f8236 0x1bcc7288ee09d1f 0x17245124e9581fe 0x1a0c1764ed392aa)) (q (w 0x1d943b086da9dab 0x1be437d89b68ecb 0x3b9e34187729dbb 0x3b744e187011441) (w 0x3ba62d089229dbb 0x3a1a5cbcb9713e5 0x7644894b3f967e 0x73c4654efd919a))) (q (q (w 0x31b277ecefd038a 0x31b638586430cb2 0x145c5078d3511b5 0x1dd45bb4f018a22) (w 0xa9c15786989e07 0x3c4e1ff8c7e9e23 0x19ba78aca6b0c6d 0xa363488699051a)) (q (w 0xdf2629c40d18a5 0x6440c982c3053e 0x153a14fc1b915e6 0x11da161c1130b9a) (w 0x1474006437d9066 0x1ddc69048338a42 0x1b0436a854095e7 0x3c5e0e481528d83)))) (q (q (q (w 0x13042fc4f198226 0x5044b24f1b8bfa 0x34ae0a08d2a92cb 0x123c8c1410f21) (w 0x5043ca40058282 0x1e7e0a0879e8f2b 0x1e725eec14117b9 0x5043fb479d8282)) (q (w 0x1fe60a087f88fef 0x1e6a3f9c1410fe5 0x5043da479b8282 0x9ce0a082728f6b) (w 0x2bf25dfc141177d 0x5041664afd8282 0x35e60a08d78859b 0x3aa6d3c1411b4d))) (q (q (w 0x5046db40eb8282 0x204e0a088129b6f 0x39b269bc1411a6d 0x5044904e6d8282) (w 0x5060a08ef69243 0x288277bc50315f9 0x240278ec90d0ac6 0x3c7478fc5610ae6)) (q (w 0x3b407b89fa9e43 0x21863fa88609e47 0x1e743fb497392e6 0x30c06281a09e4b) (w 0x3ca623886289e4f 0x3c0a795c2291431 0x144434c4f2d8e06 0x1c0c3828a489e5f))))) (q (q (q (q (w 0x3400988ac9e63 0x129a799ca2d002e 0xf741664f358f3e 0x123a79bc41b083e) (w 0x3bb279cc50308d2 0x390c696858909f2 0x35c56684d70ef2 0x189a26bc3c30de2)) (q (w 0x2044595833b0d6e 0x3cf6390890c9e77 0x3bb226bc4d70e06 0xd945804f3f8bb2) (w 0x23da580cacd0786 0x2c0448686df0e3e 0xf0c37880d7053a 0x135c534890507f2))) (q (q (w 0x23ba26bc90b11e6 0xfe41ff88f71522 0x6940cc471f87b6 0x13445be41a5832e) (w 0x2c06114831689a3 0x6625beccf911fd 0x335267cc2a30542 0x163c0bb4f4186b2)) (q (w 0x21742d24f4381aa 0xa5c21f4f458fde 0x1e5409042a18542 0x9d413e83d28243) (w 0x171c2e18bfc87a7 0x3d2659087729e8f 0x3d2e37981070a81 0x3cca64cc23b1931)))) (q (q (q (w 0x159c2b28eed012e 0x12e425a84af0a86 0x15942b585e88acb 0x12d452a8e0707fe) (w 0x1596382842b0972 0xbcc38081190671 0x1dc1148cde9e9b 0x29446d98f010cc2)) (q (w 0x1d5c7768f33141e 0x1bac2b9856b0ade 0xa0c4c2865d0596 0x195c25c84b5095e) (w 0x15944d384230856 0x36c464c8bf6895f 0x39622b2c65b0cb2 0x14442fa46e18dc2))) (q (q (w 0x337e3778756930b 0x12bc780c7211499 0x195c32e8cde895f 0x9b2211c4230856) (w 0x14e436d4cdf8452 0x18ec02f86389e9f 0x11da7a8c65b0cb2 0x4e27a9cbfd1056)) (q (w 0x90c73c41398902 0x381c1ff85e88903 0x3d5625c84b514aa 0x2dd27abc6e90ead) (w 0x44419a4f598486 0x36745214f5b8486 0x108c52886dd095e 0x15842b58f548847))))))) (q (q (q (q (q (q (w 0x29342158a550e06 0x19747ab44238846 0x19a457e442b8cae 0x293635b8d82895f) (w 0x29546cec7030ed5 0x36763be8d9c9eaf 0x3d7609b82590699 0x39a61a68e69069d)) (q (w 0x3bca60ccc190c35 0x11b42474f5f8f8a 0x1fb45b485649ec3 0x159634d88a91142) (w 0xbcc1368b570625 0x29527b1c6e70452 0x197432c84231b3a 0x3d96385876a8847))) (q (q (w 0x9aa7b3c11917f5 0x1dc65f4f6980e2 0xdf63cf837c9ed7 0x256a24cc4990c95) (w 0x3c027b6c33b0d72 0x14b442144238846 0x3dc608d854e9edf 0x95a721c70b1c85)) (q (w 0xba212bc63b1ea2 0x108e211827f04f6 0x3a5617e83591d29 0x256a7a8c5b30c15) (w 0x32cc2a04d5f9abe 0x3dce57284189967 0x37527bac6c50699 0x2bf27bbc1e100ee)))) (q (q (q (w 0x11b46454f79874a 0x11d408f8caa9917 0x2c560f08b149957 0x17ea7bdc1e10839) (w 0x1dc1364f7d8b42 0x29cc5958c8a9eff 0x3e063fc889a9917 0x107a7c1c67d15f9)) (q (w 0x221466b4f85861e 0x15542f44cd7974e 0x1ba43aa8dbf0c02 0x253c0e489b314a2) (w 0x381c3b5840b067e 0x12e425a865d14aa 0x269c1af89d90cae 0x196c1b0890b0712))) (q (q (w 0xcfe51c87090cb2 0x24bc0af818d0169 0x78c0ed890b11ca 0x6ac0d98bb303c2) (w 0x10842078a2d13b2 0x1dac2e0860107b6 0xa0c13f87031e06 0xe3c19f86590846)) (q (w 0x195c3aa85950856 0x95a0afc6e90cba 0x57c52a418d8e0a 0x2cb4346415f94a2) (w 0x6320d5c2291d0e 0x63632d827f0cb2 0x27ac1d583990355 0x6ae51c86e50cc2))))) (q (q (q (q (w 0xd944d3818d1486 0x2cec7a641b39382 0x19741ed8f5684af 0x6ac4d3427f8cb2) (w 0xcd408c80968357 0x78420e881b14f2 0x15d4507428385be 0x28b416f8dd500ee)) (q (w 0x6ac1b3890b0506 0x9fc0c68a430486 0x27040af81b313b2 0x176c3b4440f867e) (w 0x295432c865d0e06 0x28b420781c9129e 0x6ac1b3890b0506 0x9fc0c68a430486))) (q (q (w 0x27040af81b313b2 0x1c0c52a415f867e 0x57e0af8bdb031b 0x57c0d5c77d14a9) (w 0x57c3ba8a548367 0x27d43268d1884ff 0x28b40f0827f14a2 0x6cc4ec815f0ef6)) (q (w 0xcfe51c85731216 0xca408c82f10901 0x15bc0828a1f141e 0x290c2b9890b0ac2) (w 0xe3c32d8659019a 0x294419f83a7125e 0x103e0d989d904fe 0x9ec2078def1381)))) (q (q (q (w 0x9ee51c833f071e 0x9ec4d383a1067d 0x9fc52881b313b2 0xcfe3ce87de84f7) (w 0x9ee375827b14a9 0x170469c859d0bf5 0x19ec3b987f915fa 0x222474583db07c2)) (q (w 0x4641d283950506 0x25c68c82df0486 0x19741ad89c10dfe 0x9ec39289f50c9a) (w 0x27643bd8a2d03c2 0x183c2b9890b0366 0x196c32c80cd1486 0x9fc528815f0cc2))) (q (q (w 0x9ec68989a684f7 0x1dec516827f14a2 0x242c0d989d902be 0x57e52a8a390ae6) (w 0x36ea0d9c5731215 0x9ee18a88050f8a 0x197452a8f551b39 0x9fe2f585430cb2)) (q (w 0x6ac13f8561143d 0x9fe2b58a2c8357 0x360a0c6c18d0356 0x37d420f41ab8e0e) (w 0xf6c2e08b148507 0x1c0c3ba8c4b1e06 0x19243308564881f 0x103c5288a39141e)))))) (q (q (q (q (q (w 0xb7c0af86590e06 0x283c0c689d90a22 0x57e0d98a550ade 0x636332866315f9) (w 0x6ce20e8be91e31 0x107a207c9ef0f79 0x57c13f44239bba 0x9fe56b831282bf)) (q (w 0x10ae11486e70625 0x233a1c3c3871769 0x1206372860f0452 0x3cd225ac38f0629) (w 0xbd418944b981ba 0x15960148db68aab 0x17ee3cf882d08b9 0x9b2326c6411e49))) (q (q (w 0x179a32bc22505aa 0x179e29983050262 0x142424a84c50bfd 0x196e11d834c8cb3) (w 0x2f7232ec0770929 0x3c02332c7f30482 0x2a3c18b415f82be 0x17f42cb8d388d1b)) (q (w 0x45c3cf47078bf2 0x1ac5ee4725821a 0x1cd41cc87488ef7 0xe9416c8418919f) (w 0x242e2d08c3c91cb 0x46402380451ed9 0x253e3578626925f 0x172408e8a8f11f5)))) (q (q (q (w 0x143e2ce850e934f 0x32aa4d9c6f91d45 0xac431349c18496 0x78c75449d9855a) (w 0x19408b815093eb 0x11c026826a941f 0x138434c4a1f88ee 0x176c57944e189d2)) (q (w 0x15c15f8258945b 0x102c521c1bd1473 0x244a528c1ed1dca 0x295648d89351dca) (w 0x932528c5db14a1 0x2b5e134826d054e 0x9a2579c07104d9 0x20541f54b15809a))) (q (q (w 0xf0c3c28980902b 0x2ece1ff8da89677 0x9323a4c7350e91 0x8044a44c3d84de) (w 0x5b40da4cab83d6 0x1c4c3878a489a27 0x8b41884da986a2 0x1ddc59a4db7873a)) (q (w 0x240c48888ed121e 0x33ac4a44b3591ea 0x36a410d8ce09bab 0x37760af835905fa) (w 0x308412a80ef1159 0xbf46ee8da91dea 0x36a65148a3306b2 0x1fda6f7c3cb1a35))))) (q (q (q (q (w 0xf0468d4df585f2 0x2c7a703c36301f2 0x26e258fc0f906b2 0xd645984dd59baa) (w 0x3c061ca87489d53 0x2bf276fc35d1dbd 0x1fca7aac473047e 0x135c4884f579dc6)) (q (w 0x381a26bc8f5121e 0xfe41a74e0783f6 0x86c1424f6d86ba 0xd3c1a883ef07ea) (w 0x9c1364f8782be 0xbf47544f89803e 0x195432988aa9d53 0x3e2e3ed8ad68cab))) (q (q (w 0x137e26f84e70d21 0x3e36111839d0621 0x1a52030c09b00c1 0x3e3e167826b055e) (w 0x84a7b6c70f1ed9 0x1c3c1aa4f918ff6 0xfe44b08b209f27 0xb3c3f94f9582be)) (q (w 0x3e547c94f9785ae 0x15561cc85549f2b 0x3e661ef83e50fe5 0x11b425387e10499) (w 0x1acc3a347e188d2 0x3b2e3bf8eca9f37 0x9627cec3630649 0x13f43b94f9f80ae)))) (q (q (q (w 0x11c58a4fa1837a 0x1240218268962b 0x1a6a58acb150aa2 0x3e8e69c84a7098e) (w 0x3e9638783f91af5 0x3e9e10e821b0699 0x3ea64d78d21127d 0x3eae11183a90621)) (q (w 0x3eb638783f90ed9 0x3ebe23780690921 0x32c2315c2430c55 0xe3c57b4fb186ba) (w 0x37566ea89029f67 0x3ed6385868315e9 0x10f2448c11b1121 0x57c1b1820518f6))) (q (q (w 0x31ee1218476840b 0x5fe0c1817f0835 0xa12534c15f14d1 0x57c555428582be) (w 0x22f60af88bc9557 0x2e6a3d0c15f0f41 0x57c6004b9b82be 0x2f460af8bd09803)) (q (w 0x2e221e2c15f0789 0x57c6494b8982be 0x2c5e0af8b169927 0x3212590c15f1641) (w 0x57c67f4c8582be 0x2dfe0af8b7e99ff 0x1042686c15f1a19 0x57c677441182be)))))))))) (q (q (q (q (q (q (w 0x33860af8ce099df 0x2c32621c15f1885 0x57c0064b0d82be 0xcbe0af832e801b) (w 0x3132656c15f1959 0x57c5884c4d82be 0x34d60af8d349623 0x5a009c15f0025)) (q (w 0x57c4fb401782be 0x37c60af8df093ef 0x328a4bbc15f12ed 0x57c6a44ca382be) (w 0x25ee0af897a9a93 0x2d52468c15f11a1 0x57c73e4b5582be 0xed60af83b49cfb))) (q (q (w 0x263a5eac15f17a9 0x57c739498f82be 0x3bc60af8ef09ce7 0x20ca71cc15f1c71) (w 0x57c14f483382be 0x57e0af8f48853f 0x19fa455c2f91155 0x3d26348869b0556)) (q (w 0x26544d68bb31345 0x30c0904bb39276 0xd8c47b41218422 0x3ede5e8832506ae) (w 0x28ca455c7351155 0x22ba6eac99f1baa 0x33ac49a4fb9801a 0x1a6a7ddc91b1226)))) (q (q (q (w 0xf843fb4fbd85be 0x3f067d888749f7f 0x17421d8c79b0761 0x19d27e1cafd07ce) (w 0x6643ae84d919f2 0x3400b88749f8b 0x1cdc3788fc49f8f 0x3e40f38fc5879e)) (q (w 0x3f2e36787689f93 0x359c0f981eb1195 0x3f361df8a689acf 0x32ac49381f71225) (w 0xec639a83b09957 0x3ee27e7c3c11269 0x3f027dcc0170026 0x87400580110436))) (q (q (w 0x2f5449d4fc1802a 0x3f4e26386909fa3 0x6f27eac40d0509 0x6de09380a5036e) (w 0xfa578c6bd15e1 0xe843a84fd78112 0x3f6e35983129fb3 0xe461c8839d0fed)) (q (w 0xcaa7eec1dd1195 0x18727efc21d0432 0x3be40de4fe18c1e 0x1c2c2068ee69fc7) (w 0x3f9633c876e9dcf 0x187a7f3c89b0cfd 0x30941a84fe98cc2 0x7344644feb8436))))) (q (q (q (q (w 0x3fbe04e80b49fdb 0x23427f8c1131de5 0x5b41424fc19f82 0x2e6c0cc8193011a) (w 0x101c20082849fe7 0x3fde5ce8ae69feb 0x34b462584f90bd1 0x177c2f28d6e9ff3)) (q (w 0x5c00980189ff7 0xbf47fb4ffd801a 0x4245ce88f90212 0x3ffe110861a9fef) (w 0x257214fc16b053d 0x2cc610e821b1662 0x23b40788101112d 0x161e3998586a003))) (q (q (w 0x400e2ef85e51e65 0x4245738d551611 0xf845ba4ae78226 0x3f1a802c67f1d1e) (w 0xfbc1424fc78026 0x402633e8698a00f 0x402e10c8da51319 0x401a14fc123053d)) (q (w 0x1c4c7a0500787ea 0x4c409b88aca01b 0xa7e00a829ea01f 0x40467fa8be10509) (w 0x2622809c29d0509 0x405610c89591732 0x405e09b813113f5 0x40664318ad519c9)))) (q (q (q (w 0x218a783cf070c7d 0x301434c4ad595aa 0x33ac2e48950a037 0x7c0148d1ea03b) (w 0x30847c38410a03f 0x170466d502185fa 0x408e77c81ba99b7 0x50a565c7751595)) (q (w 0x49c4fd5025809e 0x14844cc41238246 0x2dc465750278a3a 0x39d44ad4caf850a) (w 0x40a608c814e9ceb 0xc92815c5df1331 0x3d1a07cc0f91802 0x2094454502d97ba))) (q (q (w 0x3a863808ea0a05f 0x3102818c6790c75 0x40ce2e3850708e6 0x40d64ea877d1491) (w 0x189a81bc1cb15b9 0x12ba81cc67d0492 0x16d400b44af8cce 0x40bc20e503b8b52)) (q (w 0x40fe1ff8818a07b 0x2c9a81bc5c9206d 0x138c3494b278dd2 0xb4420e44e38d36) (w 0x410e3438772a083 0x124a6f1cde302a5 0xbfc14250459846 0x40ae2f2902aa08f)))))) (q (q (q (q (w 0x20444458a4d0671 0x1c04431885910aa 0x39dc78183db0cf2 0x1c942534a4d8e06) (w 0x6f477c87729e07 0x412e2378f34a093 0x3ffa826c6a71771 0x2b8420f487d90fa)) (q (w 0x30440a74ae18bfe 0x413e15688129fff 0x414e7a690518676 0x297282acd390be9) (w 0x17fa5e2c511178a 0x2f8282bc1df0a2e 0x101c1aa4be1880a 0x416e0e388e6a0b3))) (q (q (w 0x26f282ec1c9029d 0x3cd282fc6fd0e02 0x1a62830c47508e6 0x1eac20c50638a2e) (w 0x78c57189f4a0cb 0x1d0c56950678a2e 0x41ae2428642a0d3 0x312a7dfc3dd1f7d)) (q (w 0x41b63858683081a 0x41be2db8b9b15d5 0x25442e08d2114b1 0x2e4c2fa50718b92) (w 0x27bc3de814e9727 0x4172839c11708ea 0x17947e3505d8226 0x2e6c3ac4fc78bbe)))) (q (q (w 0x1a4460285fca0eb 0x41e6595828aa0ef 0x2c425e0cbc10a9d 0x41ee21e82b7856e) (w 0x23fc48386451cb9 0x9042378b38a0fb 0x41ee83d8c92a0ff 0x41e2660c0751981)) (w 0x186c44188790fda 0x83cc60f0452 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(22,7674638256168252850309),(23,846777897163235461),(48,59847953106111429574983815),(65,109961364504713),(66,12886352016),(75,99512312578073),(84,113260906021007),(99,124824616366432827151122451),(102,9408961004756541432034),(105,100067639189659),(107,9408979022453853921468),(117,19949194611137382822494212),(124,55617266207344130883035289),(144,16321605477540953281576964),(145,9150301217023463555192),(156,74357461301979076927676551),(160,3456776136663468947104060695799192578456436740),(165,614092011044941609280845578388),(175,631424986976139917556459077794),(177,9187550532977523703905),(191,11806335077677747380245),(198,269902968825080357342314709038),(210,67405731857672160349945996),(211,62870636590030026458628232),(213,111527760786503527257792585),(217,215421214167837361072901398536),(219,4503234736435614099234905578946695),(258,5192928275964061815782284467576980),(263,11400619292548458135574),(264,548888),(265,222108194734179),(266,213861857525859),(267,9445872513900344737949),(280,10773348927599370608644),(282,12081004709),(283,11544076420),(284,12080947332),(294,10847144912193109417990),(299,215421214167891416914290016281),(300,126455515504774),(305,11806479192864883712025),(313,1806001728584532012),(317,287224154224264197874370420756),(319,11474397264393022095396),(320,1098981675722277045),(321,29319919527907518755242016),(322,102266259734690),(325,108209781791927237838544932),(326,7464233776522707283905759834374210),(327,126034501461787381667758092),(335,549711874266461908909560070291),(336,9445800424966601416864),(347,633901773675207330947912835234),(353,103367511418527590241263641),(358,1819512527936503857),(374,1071984270166769830),(375,9408979025203169960124),(387,837769598330101906),(392,1387141674136010772),(397,16712130646),(402,846777897163456660),(407,77380587377133459514605728),(410,1396149973036613654),(414,9187442420738211446838),(415,1328598175166021636),(420,3800466176181677580313),(421,855785096552431766),(425,2892073),(438,1116998273120780341),(444,7261894955399552817959096874819616),(446,252563344724350999821138575364),(448,9298023808193998979227),(450,12986944728737324982289),(451,29319845655344686706098184),(452,1153058409375260853),(456,14905446628856040955950),(472,2535605765745018684318307206922268),(474,77378373727300121617735825),(482,869298643609600157),(489,864795044384989340),(490,109413622202535),(491,9298023808193663434908),(492,1135011022027219100),(502,14757679017633627095070),(513,16913375373),(519,10367565622014466637846),(520,42207978943106351675453318912474792084),(529,19647258394216945212882952),(533,1387164214594281522),(549,1148557009912430780),(550,887298196832829572),(551,896305396087570564),(552,950348591616016516),(553,124804368744580),(557,1459208065542299652),(558,1459221259950268420),(562,130305551278212),(571,12027736546106405347334),(573,9150553421901131186296),(576,1603350193733673013),(577,1035945575865450695),(578,963883583378350214),(579,1035945575462789254),(580,1035945575865442438),(588,16644907207),(595,15053020595190753755202),(597,923326993851793540),(599,309517956961044677848063229998),(600,932334193106534532),(602,11364045593509888409620),(603,986377388634980484),(604,17614096554156082120614521895129235460),(605,119860593524899),(616,1153060606586691772),(618,13423386765),(619,869278299288141848),(623,202317387915335),(624,202316515500080),(625,202317387915312),(647,12987070831176427241489),(666,9150454357554480742416),(678,1540282755446259734),(681,1265563178176659478),(682,11363757363134139375652),(683,19647258394216945212899348),(685,631423777755100336306609701014),(690,20856405592772658254225414),(707,126035128804232467466305562),(744,262472306053458110236139733022),(750,1603350193733673028),(752,1134970883141083203),(755,100615985537171),(765,30225949706249592599789572),(776,1121500773102297223),(777,1884387),(778,1589852584225742856),(789,13208400242012120989751),(793,13134604257418382041124),(794,19647332212727234408218646),(795,13135468948546837192724),(798,77380661335251488196714671),(800,14021128846212858257453),(806,4237626170582651432904893260144566382616428548),(810,15237542093418975084594),(811,1333121019401314312),(812,106397573627091220791820296),(813,9076653869361651925031),(814,1477224663142137881),(818,2150098843603716468584701136879620),(821,13134644785966536564809),(823,307042076661112988414421516332),(825,16913375404),(826,15906472108),(827,1148554809747972277),(831,1648378493358686254),(836,131407076245678),(837,139654017433774),(838,6937346690575388227791708317990932),(846,1396180210076278806),(853,28412966809682178847457288),(861,103669890568996971143118898),(864,124809335308436),(880,8120885301),(890,8523224525002509770911),(899,1010265462141159845005571407904),(906,77380661164111953040498845),(910,12618104435501102194710),(911,767599900499239686596781842456),(912,121),(913,8120999991),(914,15089828501747556081668),(928,824246153520529555),(932,14020088509751603200059),(941,1153060608667254972),(943,12618009843414641926166),(946,77682892848727232232439986),(951,1153061708313116862),(952,1351821),(957,14647012045845893816326),(968,1751936540138848260),(969,67102393472023290916814995),(970,1769950938648330244),(971,7379409246058533036055),(972,8191210140627843006487),(973,1751958533056086060),(974,1823994134176776196),(975,1842008532686258180),(976,4990076932854822215709697988804756),(977,10920927395334150471705),(978,9224480056518695641235),(979,1157564209166712884),(980,3800452665382795665430),(981,176478864670768),(982,4543769842966944693432111093366920),(983,3350797),(984,3514641),(985,3547409),(986,1769972931565568044),(988,93091568209844249846513669),(989,17047691360),(992,3449113),(994,3514649),(995,3547417),(997,3318043),(998,1481701871268839432),(999,3547421),(1000,3383583),(1001,2393557084698662332589892580884502),(1003,3318049),(1006,3252519),(1008,144294679154188313281223648958407906746374),(1011,14056905428455328612372),(1012,113260906135695),(1014,3547433),(1015,14352044320389790793794),(1016,14499618272979467206722),(1017,1783483730447679532),(1018,14794766178158820032578),(1019,1819512527466643500),(1020,1842030525603495980),(1021,14942340130748496445506),(1023,126035128903311657187844116),(1024,3121461),(1027,2693440828436576935956),(1028,2548009),(1032,3547447),(1033,32038895686789422668677150),(1034,14462535618802949144606),(1036,9408965514402811355326),(1042,3547457),(1043,3252549),(1045,3252551),(1047,3318087),(1048,80273342496875),(1049,1013429776952729733),(1052,1661872247864344584),(1053,1445708812874547232),(1054,3514697),(1056,9335178524913699397813),(1057,126035018231867610875183154),(1058,29319845686888028522807328),(1059,80273342496868),(1060,900800198816596040),(1061,864771401797632064),(1063,29319919505393919335858198),(1065,3449175),(1067,3514711),(1069,1134987379439861884),(1072,12876304794493026664514),(1073,12618036865013211799574),(1074,139647775719556),(1079,3514721),(1080,963850593599782998),(1082,819735405523927094),(1083,1035908187637710950),(1085,11990861078954968186946),(1086,15532901667780881588322),(1087,3481957),(1090,2941225),(1092,35667370448773167937093670),(1093,3481959),(1096,11437512798288868728851),(1099,684627416702812184),(1105,3481969),(1106,5111771392894879038909064716451988),(1109,1022576255735541137062188507191),(1110,1008886589873487968),(1111,810728206269186100),(1112,657604719426961424),(1113,309520072655065530336719372324),(1114,1121499673590669445),(1115,1747438441694011396),(1117,62870046267194771252543621),(1118,8523251547150365327510),(1123,3726535069854014521382),(1127,14020088509751603191861),(1128,77078355922229802355146912),(1132,1603340847750348853),(1138,1441220604597878829),(1144,8301958157414907936913),(1149,11437373174605322534943),(1150,1878056574514593845),(1157,12987070831177568067609),(1162,9445872510600199495884),(1168,419247152002633912475140212974032112369668),(1175,846844682976043686593323671559),(1179,1130537661654139028),(1185,711649014467035166),(1191,13208422764408774385702),(1195,29319919473864322891063304),(1197,12617964804669589348377),(1199,9445872512247319167157),(1201,77380661434360918045065336),(1202,51177630859696522518938014279056654342),(1204,9002839869819446263945),(1205,37783433390982034291671069),(1207,163284859355184),(1209,2515281262251981717995589676318748),(1211,6789217068525882196125),(1213,77078356174451172697350306),(1215,3579082721602243395592),(1216,9445872497403912192181),(1218,1585320401457348681),(1219,66498668558093459783843974),(1221,14942159953224739758086),(1223,76472859994754360032903313),(1228,1117012568181407864),(1235,103374594995273491332653087),(1240,1491011),(1241,8389599319),(1248,108211478959937115186978823),(1253,7268841412844082880644),(1260,13208400238163494690863),(1265,9150409303414520447096),(1267,881506399539432151564364980260),(1269,68726255222837),(1271,15237506057473788264470),(1273,1711436586065633340),(1274,1441205211435089937),(1275,1148541615004549255),(1277,1116972980930379896),(1278,66498668612138854335643805),(1279,77380587633871627382128813),(1281,9445872513900345000140),(1287,1261055726097432583),(1295,98538375230493961570803760),(1302,1148557008301383839),(1308,15436406927),(1313,69521425837985653746557078),(1318,42374274431835156068955234956596404246),(1320,631418941572030871144412455062),(1322,53803323994527478711566364),(1326,12618036868861838114889),(1327,626473226892776309469433274421),(1328,2892057),(1329,828761848849604741),(1330,292182261426435143713417281561),(1331,6383316631413488566420),(1332,1148524020670759074),(1333,3416421),(1334,3023205),(1335,554659404659050867546205044872),(1336,73751596286481079238598804),(1337,3383639),(1338,2810185),(1339,1481735960290443286),(1340,3383607),(1341,18740379517029239962648584),(1342,292172589650934328110566522900),(1343,3416445),(1344,3121505),(1345,309521886338974382107604516944),(1346,309521886338974382107604516896),(1347,15638249545),(1348,1071984270166614182),(1349,544759509646406076895413289100),(1350,10367601645863683375126),(1351,1540282755446104086),(1352,11437373172956055117855),(1353,1148557009912430812),(1354,1153061709319864540),(1355,56826191963905616159858828),(1356,3121521),(1357,37783433390989184003178576),(1358,93091568025196665124397081),(1359,11363568183911840456729),(1360,981885336094474395),(1361,12618009843414641926169),(1362,8707854093673298853940),(1363,1157564209166024768),(1364,1157562001754161216),(1365,869299742987010207),(1366,13208400242012121243718),(1367,136901277843508),(1368,98964100153396),(1369,105561169920064),(1370,136349710483528),(1371,10268639304),(1372,136899398795288),(1373,8053653528),(1374,2892061),(1375,9408979022452780179644),(1376,9150310206077084893214),(1377,4612208486566060204064),(1378,1157565308677881920),(1379,141303955292224),(1380,13540387581146570522690),(1381,9408979025203170083004),(1382,1148557007965921461),(1383,66499000599473590939918484),(1384,9408979012007419617453),(1385,141295566651456),(1386,13245226163519336554518),(1387,89471357796394751366332422),(1388,9408668240539762811030),(1389,9408668240540568117398),(1390,292183169190877664491052728342),(1391,292183169190877664491053039648),(1392,29319845686888028388589600),(1393,1445708813008764960),(1394,2629941),(1395,5172470066180556658155592876236823),(1396,9445881522748867313852),(1397,9408979022453115945148),(1398,3121511),(1399,84122639171612),(1400,1112492474403037332),(1401,1333091880396857361),(1402,9408979023553500029150),(1403,61151627840759842286550525659614412832),(1404,196270073970736),(1405,1855536379099480096),(1406,262470492037476332793191841836),(1407,1098981675520925843),(1408,11363716822490753155092),(1409,8121139301),(1410,114861087508179586625601596),(1411,77380661164109754017243289),(1412,9408695262688423854230),(1413,9408852893621573304462),(1414,77075810226508334890238102),(1415,140754468380829),(1416,633901773675207329297907171490),(1417,1441256888481480736),(1418,103374078581015020780683271),(1419,105015844151461),(1420,3416373),(1421,10367592619970448998420),(1422,8121139253),(1423,1139511323186667673),(1424,1148522920622260386),(1425,3726535069854014373908),(1426,1098999268512260244),(1427,1148557009912398008),(1428,1153060607592603709),(1429,3383655),(1430,2941285),(1431,950360688727212182),(1432,1148519070989205558),(1433,140204712927420),(1434,5608368697541545656344),(1435,633901773933569850313821954196),(1436,26297162157928486757777430),(1437,9335065932172424052917),(1438,37783433305389451108917273),(1439,309520072655074539185241554980),(1440,1157562007794753622),(1441,1261038134381191175),(1442,1878069772278341724),(1443,11843332145867213127700),(1444,175926223011872),(1445,106389051217826614903808017),(1446,228702781145120),(1447,209461327659040),(1448,1121498015665127448),(1449,1855518784765788192),(1450,633902377326298265033976938658),(1451,2531625),(1452,13577366643733887983633),(1453,1441187618913255441),(1454,8486403092793753395252),(1455,940927521757207826883313836068),(1456,2629929),(1457,83570735882264),(1458,1157564209166483480),(1459,711652310518341665),(1460,3449161),(1461,29319919527915765965029384),(1462,29319845686892427106058248),(1463,29319919473868721944264712),(1464,1148555905367113890),(1465,309521886338974364513270726688),(1466,11437512784544503603238),(1467,9445881522749001547998),(1468,109961364504585),(1469,57429880105957135337283726),(1470,900803498022150168),(1471,1139514621721690274),(1472,3449129),(1473,3023145),(1474,202863116861476),(1475,1098993770953867357),(1476,76471347307691621689229446),(1477,14020088513050675290204),(1478,15385147574505182036028),(1479,13023964333070359429180),(1480,309521886338924839761984585760),(1481,1400672816735158352),(1482,11363716799950899028004),(1483,940942028867043206284452528164),(1484,1121496924677243028),(1485,1139514621251829917),(1486,1148524020133961878),(1487,75566866777478066511241399),(1488,1873550777609060384),(1489,3121495),(1490,2810167),(1491,1333121018596032550),(1492,5192928284428498061084938158391454),(1493,616568495512473054213994610712),(1494,1585320401457192992),(1495,309520072655047512638869700640),(1496,9408965508355497320607),(1497,76472749255698034656182302),(1498,1585320401322975264),(1499,14020088513050674896941),(1500,309521886338924840862301519904),(1501,1544788004811014176),(1502,3579060201952221798408),(1503,8052963399303364416785811996065796),(1504,292182262238213482896630792214),(1505,28412966809694825110355993),(1506,31133418946815949248544841),(1507,2695465),(1508,2951807853052454813704),(1509,3578997151559720419336),(1510,53199193175658590463164552),(1511,1445673074249875464),(1512,869298644079460514),(1513,180876911181872),(1514,633902377326338797979305238685),(1515,40877493286893088974928084158776549384),(1516,1585320401456799761),(1517,1153058410315186360),(1518,1787965337157812228),(1519,19647258394216945212899336),(1520,77077212197062438848536726),(1521,109959552278600),(1522,1261025489527685137),(1523,1477220814650114073),(1524,2629913),(1525,9002857885867559002276),(1526,1477234008990990344),(1527,1477234008990990361),(1528,66497856896837421320347788),(1529,3547445),(1530,29319845686892426971840520),(1531,1333105625097617433),(1532,14020088509751603462227),(1533,15237433991081509568534),(1534,14610298737421724516418),(1535,202863116861448),(1536,851279847053607069),(1537,7084401004151520624668),(1538,3023201),(1539,194071050715184),(1540,3984933619668022067232),(1541,141303955292260),(1542,9408830389920510238877),(1543,1261083214357930004),(1544,2531609),(1545,1391629878721413128),(1546,10330505461644010897425),(1547,1333121019401379878),(1548,35062833720461608985346084),(1549,10330415389651463372805),(1550,122407650373614628820762655),(1551,900810645385060486),(1552,9002839869819446468756),(1553,3481929),(1554,963859941059395735),(1555,3578997151557505720340),(1556,109960827248721),(1557,66497856775238581375606917),(1558,13208400242012121096262),(1559,1121499673590669476),(1560,1265547233580154912),(1561,8744747586221180690580),(1562,1121500773102297238),(1563,864776896871931929),(1564,3481897),(1565,2433305),(1566,10847144912193042309126),(1567,77380587498732847067537556),(1568,29319919505397767626555414),(1569,633883637795502616463772221585),(1570,19647332181193240051105812),(1571,9224227824150620070042),(1572,11437373174605322436639),(1573,9445881522749001547966),(1574,633902376256405123706014400657),(1575,6715326459403781218327),(1576,16912425077),(1577,77077212287142677800280218),(1578,963857191877664901),(1579,10367592616121956859924),(1580,287218109226154672164566106120),(1581,10330505461644010881029),(1582,11437512780696078565398),(1583,66497856833787026402869393),(1584,17047691336),(1585,1157562006385377334),(1586,1333121018595950600),(1587,15237542059880044871702),(1588,12618104419006816870422),(1589,66497856775239681491239059),(1590,631419243840446821342454792354),(1591,7674638256168252850185),(1592,62870636653085369849487502),(1593,633902378211782513518773010576),(1594,77380070868302694383354000),(1595,17047691350),(1596,10367606130769331109908),(1597,98530332314965985953374214),(1598,109960826658825),(1599,77380661420849020926410911),(1600,309521886412770368900701847590),(1601,33249260460539738727956502),(1602,77378373745326614956466321),(1603,846777897163325477),(1604,5030641753271088278678013163389048),(1605,124825944770734302247329830),(1606,35667370448773167937273904),(1607,633902074024950215651344236560),(1608,196270208417840),(1609,633883637574137181230851162269),(1610,9445872513900344090685),(1611,609136019573626447386241278105),(1612,9076870067985173766183),(1613,5192928283521324121560996096958642),(1614,9076626847213795205143),(1615,59378527404049),(1616,633899656173292975843179880608),(1617,77378373727310567179542673),(1618,163284725137456),(1619,9445881518349948297423),(1620,12618523270815733563414),(1621,869283245211238428),(1622,633883637721715641268445642897),(1623,631406246227570903356657623197),(1624,9408708773487305965734),(1625,7221142000137834314411458155003940),(1626,869299743725125656),(1627,9076843046387410083975),(1628,37783433390988083417710640),(1629,9445881518900173889726),(1630,77380661366797577248817318),(1631,1477288985042165768),(1632,180324806459409),(1633,1022418282630906004),(1634,1067447680156934276),(1635,8523224525002509566087),(1636,12618577314011262107670),(1637,17046831153),(1638,108203214782563296289038374),(1639,13134604257418381795333),(1640,9076874545743393079471),(1641,77380661434325732129390767),(1642,9076626847213997645974),(1643,35667370426254067268714534),(1644,8523251547150365376687),(1645,9408965512751395758175),(1646,77378373727311667563593878),(1647,1333121018596032520),(1648,77075810226509984157679766),(1649,66497856797758229383905413),(1650,13208332683068834390054),(1651,105564995960997),(1652,83572547788824),(1653,1148518522441425049),(1654,71939277553794800009076881),(1655,633902378470018916152197423266),(1656,138548129792049),(1657,6494006103054195196039),(1658,109960827043889),(1659,1139532215585603648),(1660,8744747577974843482260),(1661,106115221610659),(1662,9408970012502665863330),(1663,1139516821281816738),(1664,767600205018338591858888204310),(1665,12618104419006816657427),(1666,139654620700759),(1667,9298059818841827450941),(1668,486442088486084625),(1669,40877493286893093070546677368456577159),(1670,633902378211913112409670434975),(1671,12618036865012607426579),(1672,1098999269451530309),(1673,57430876234641815261855886),(1674,12986944727637813633049),(1675,9002857885867424759941),(1676,309517050082244044739341418528),(1677,66497856883338167377436820),(1678,15385147566807594008612),(1679,1477234008990973960),(1680,9445881522747390484639),(1681,15906472101),(1682,1153061705090981983),(1683,15906611365),(1684,11437512783995016241190),(1685,262474420603587145679784525828),(1686,9445881522749001416894),(1687,202326179414064),(1688,15906152580),(1689,309520072396793095606466215968),(1690,869296994543485073),(1691,14647012062339038109700),(1692,15053020599039849799746),(1693,11879620740),(1694,1657385142790520909),(1695,10330320812410021150725),(1696,1612349146651205687),(1697,77380661420849021798703263),(1698,9445881521099733065823),(1699,24696938544),(1700,9408979025199076122786),(1701,3023129),(1702,7121262956098378498064),(1703,11437512784544503373843),(1704,74356059178275094828146838),(1705,139654017458350),(1706,106115690315806),(1707,9002880406064719110308),(1708,15906611372),(1709,77380587633871626308124844),(1710,2081016),(1711,6937351642939749948146845980237846),(1712,1265571975679049776),(1713,9445872510600199241915),(1714,67102393472023290447011975),(1715,725166955476254736),(1716,1612345298024710199),(1717,77380587633871627382005948),(1718,136354877857879),(1719,981897982156210240),(1720,9002961470857877291149),(1721,136353871233096),(1722,11437512798288398925831),(1723,139652608147660),(1724,2804229396311583113222),(1725,9408979023552426025150),(1726,11437445232199360462895),(1727,1585320401323008032),(1728,24696938576),(1729,108203214782563297027350601),(1730,1261048029985841174),(1731,108203214782563297228677193),(1732,1711436585663029340),(1733,292173496603584993957834391574),(1734,14020088509750529458235),(1735,14020088509750529450013),(1736,1603345246199783460),(1737,93696104699460627078701094),(1738,940931148534666665823371108384),(1739,14020088509750529499195),(1740,126035128903320456032649284),(1741,10330568524683177787400),(1742,9408965514403885097150),(1743,13134604257418516668484),(1744,1261025489527668753),(1745,9445881522748330090677),(1746,1139516820879220900),(1747,168797668150216573936684183442075429158916),(1748,604182445769487560017512808544),(1749,77380587498735597255950484),(1750,1098999269787467924),(1751,9445872513900345000045),(1752,1477224663142154265),(1753,119860593524836),(1754,12101501004952929615880),(1755,11363649248705133256724),(1756,108312969494662),(1757,1261048029985841172),(1758,11806479192865621934111),(1759,77078356151936474907336882),(1760,1333121018260299781),(1761,9297974246605583335548),(1762,154484605239304),(1763,1771049578256566222856),(1764,65893578449967793822720146),(1765,93696104699460626340372505),(1766,995374690807808016),(1767,9076653868811559428119),(1768,981902380337037398),(1769,29319919473868721810046984),(1770,8264573720276410548248),(1771,9408947493957323702462),(1772,1108007568553853078),(1773,9002961468658854166676),(1774,77075773324009688406343782),(1775,1932097572630560800),(1776,3800484181233130405896),(1777,24181209923189713613799432),(1778,106115154485405),(1779,1333122118241779720),(1780,1932061834005889032),(1781,9445602261634254364733),(1782,1130537659439448245),(1783,66497709295870380772401300),(1784,981897982156275909),(1785,2941239),(1786,14905446623357811671084),(1787,693269394247027544480156811270),(1788,1337586683192983560),(1789,1771058585455820980232),(1790,180333329383491),(1791,111234678907652679548665902),(1792,1657393389127729200),(1793,103367511432038389123325971),(1794,77078245480477032680317118),(1795,990898033041580185),(1796,9261364504478491115668),(1797,1265564827913945120),(1798,29319919473846178935898120),(1799,743153318653796369),(1800,9445881518900173586555),(1801,29319919473846178935914504),(1802,99515802632220),(1803,7121271974300132548756),(1804,633885753526367406501044404240),(1805,13503516604398674755623),(1806,604171565363310545109981020308),(1807,13208945181965079560262),(1808,14020088509751603462235),(1809,74357498236005667501949062),(1810,31132238211059700178616342),(1811,77380661420849021262217422),(1812,37782658542159797328052256),(1813,66498484090639526938181777),(1814,7895918079571503816727),(1815,12986944721041146249247),(1816,114852565098911132446892085),(1817,309521886338974382107604000793),(1818,855785096551391255),(1819,1035950524204638342),(1820,77380661434355418943291554),(1821,13221855397),(1822,9002898418264071094420),(1823,233653603532848),(1824,12618126954048994861078),(1825,9408979019154983493822),(1826,57430433512784046031290513),(1827,1657384043010195473),(1828,13208400238163494821961),(1829,1661881594988331040),(1830,4058720595962860273696),(1831,20771581045703950444968154482511970326),(1832,73751264213560904935178372),(1833,9002839869819446263940),(1834,1098999270055903380),(1835,13614228611633731125286),(1836,8121122903),(1837,846777897163571348),(1838,9445854496202495418552),(1839,12986944724889504325663),(1840,55616491367525793297211525),(1841,52896666541324006669254792),(1842,1603336998251765833),(1843,62870636553997930703454343),(1844,74357424264358697190703278),(1845,140204712665245),(1846,3813588059840100953665745196412329075820142596),(1847,5192928284428424143503154749046957),(1848,292187098531859830809033228310),(1849,633883637721724649017456173201),(1850,2393579378500882581723301156274201),(1851,1148557009912316094),(1852,255046176679795867854066466838),(1853,15385327720139007500380),(1854,477902286077402023408285507729),(1855,11437512798288398827539),(1856,126455716831366),(1857,1855527031841275912),(1858,1153060608667295932),(1859,13134604257418516668452),(1860,292183169190877666690411528214),(1861,37783285731457754636484630),(1862,37783211944473762277589024),(1863,1648378493358686247),(1864,68726255263797),(1865,12986944727638283100185),(1866,100617461899396),(1867,10330415389651731947542),(1868,10330613566177009647636),(1869,1950098772973527062),(1870,1585320401456848913),(1871,292183169117068167445876023318),(1872,29319845718422571293335581),(1873,8389599350),(1874,9445881518899099820187),(1875,4462669916623847844076646281920645),(1876,9408663735840623763606),(1877,9445881514501254799550),(1878,9445872506202152771741),(1879,77380587633871626241056925),(1880,9445881514501254660255),(1881,1139548160517439645),(1882,2924853),(1883,9187347846801680384148),(1884,228701640097800),(1885,1148557009173881015),(1886,77379554490089513994952861),(1887,29319919473868721944264729),(1888,35062907538964753838374980),(1889,9408970018003512787175),(1890,77380661420850670529659086),(1891,11363757332347545362452),(1892,1139548157295960173),(1893,77077323026172059369865375),(1894,9408852908469007302810),(1895,202317522141249),(1896,7379161553578062700611),(1897,1144031963700273247),(1898,9408884439712303276198),(1899,1585389670891126816),(1900,12986944727638752878617),(1901,8121000023),(1902,136353804632183),(1903,9408708772936409096342),(1904,828761849185206425),(1905,14647174191377277050886),(1906,9408663734191356371094),(1907,9408965504507206557855),(1908,7379400259751677501512),(1909,1121496924677243037),(1910,981897982155882520),(1911,15237433991081979469849),(1912,633901773896676362166604251298),(1913,10330415389101976133654),(1914,73751264213560905472090245),(1915,17614238560735380151456110419145769004),(1916,16040902799),(1917,12027736547755672788998),(1918,711654512695975969),(1919,31133566520765789206003734),(1920,14020088509751603241019),(1921,2150158273491163044391430960373764),(1922,6493907013966452818001),(1923,609136625549358436973267959942),(1924,202326179414096),(1925,9076653871010986516646),(1926,1941645),(1927,10957897434779428896790),(1928,202315508604967),(1929,77380661420849020926435487),(1930,15385971725539402489876),(1931,10330469432297236119560),(1932,10330568530181138620424),(1933,1585320401457225760),(1934,136347495612440),(1935,16710811672),(1936,8053768216),(1937,9150292209824074612856),(1938,262463237744553761983627837444),(1939,86441664369572614550757395),(1940,108203214751035349178564615),(1941,117653515968549),(1942,1148557009912447198),(1943,1657385142522028080),(1944,16712130662),(1945,1008926177124515936),(1946,262470492037476332790507159556),(1947,122113314174702019414515744),(1948,12101501009351378804804),(1949,1072180899965941582507935055894),(1950,16644243480),(1951,77077323039688356548247576),(1952,9076622342514455814294),(1953,116010960257179),(1954,262472305979671133941301526556),(1955,119687567288493311217205314),(1956,13578452015094321250382),(1957,990907379897245829),(1958,11437373172956055117849),(1959,9224480056518695600277),(1960,9445746397715199426717),(1961,2150187984958800258232302042628102),(1962,17614360255194815450199068847160786983),(1963,262474118076966323544475885574),(1964,11437512807084961751093),(1965,11437445230550092865561),(1966,4990042272347147856988088348958871),(1967,15827545123067422515222),(1968,12101528030949210136644),(1969,3726512549107098583048),(1970,9445881521099197178046),(1971,15237433991081509568537),(1972,1333091880531075089),(1973,1477288985042165785),(1974,9408708772937214402710),(1975,1032478869355459468289835941907),(1976,103367511432038389123571731),(1977,1391648023146627120),(1978,9076901570639759335590),(1979,29319144643057582942240793),(1980,20771337592410081520240230993746149422),(1981,11806353092076257017881),(1982,309517654397566396360810561565),(1983,1333105625097601049),(1984,1652879341253935148),(1985,2251609940426824538008949281472556),(1986,96716463884617087231197205),(1987,74356059178275094828253334),(1988,162730942308357),(1989,118485651254122146397487110),(1990,1387144422915153940),(1991,13578136763118928650248),(1992,262474119626695511910847709250),(1993,9408695262138332397718),(1994,77075773310498890396647488),(1995,217710416314417),(1996,14610298723676822274079),(1997,14020088509751603462195),(1998,7121289988698641997972),(1999,126455515504783),(2000,5172633493307947841262007134445718),(2001,8276134274198908866357629110730800),(2002,1148557008100139191),(2003,1107989974287311011),(2004,633902378470167539329960165406),(2005,1387137825308385300),(2006,9445881521098123124919),(2007,1477228511432835079),(2008,9408708772937214509209),(2009,61151627840759842286140688746399793184),(2010,9408979015306290380975),(2011,477899565477699965141404532760),(2012,981897982156111924),(2013,6678424000340991131676),(2014,202317387923521),(2015,14905446628856175190060),(2016,631425891714906540893229228086),(2017,144295676237479092629783422816950273032236),(2018,77078356043825341483163796),(2019,9408843892471176093750),(2020,77078356043825341416054937),(2021,9445881518900173889758),(2022,9408708777335999340706),(2023,1144020420909244444),(2024,42540468429269954011597736519959740446),(2025,1657385141381210181),(2026,9408699767386824523935),(2027,59243416400319521383055493),(2028,114852565071885135562416181),(2029,11363748355934951743524),(2030,5756032705080064180249),(2031,1098979476296196244),(2032,13134604254669603110948),(2033,72241804224151581202047126),(2034,1153061707239112815),(2035,1837529677708247086),(2036,13134644794213075025956),(2037,609131183648982553635614605464),(2038,5608458752490387791896),(2039,53199193144132843315757192),(2040,10330568523584068886553),(2041,5131994375935408803559223275454609),(2042,860288145685758111),(2043,631405037375569779219562496023),(2044,5192928284428498070106432943407262),(2045,9408843892471847182400),(2046,981897982155915292),(2047,1391629878721429524),(2048,6678405983748827086872),(2049,9408848406517640323168),(2050,7424129473428275626161102909792309),(2051,869299743725289634),(2052,1657381293090275375),(2053,869295345544487036),(2054,8523220020303169265814),(2055,8264965591174996852832),(2056,4503148070659668846165739286274198),(2057,1067455377946484898),(2058,824248351939559476),(2059,9150409306713055330424),(2060,31133566489237843035340822),(2061,194071184932912),(2062,5172628522505696164563586839732311),(2063,1477234008990588933),(2064,5152341179578116917347605451817108),(2065,72241804224151581202047130),(2066,7896026202252887867529),(2067,9150598490336890331256),(2068,10330568524683647590420),(2069,9408956492908697215096),(2070,2150175607069896720337864199553028),(2071,3023169),(2072,9076843046387410321519),(2073,3800466176182080241686),(2074,1157562008867749952),(2075,292183169117068167445875990550),(2076,13208400238163494625327),(2077,1013431426018943123),(2078,1661864000788758560),(2079,9408965514402811355295),(2080,1441187619047596064),(2081,77078245480477032680243375),(2082,1914073826997092360),(2083,815249950523097250),(2084,5172633493308243056721180897829014),(2085,17614096576439607659686152916426702852),(2086,309520979644560129890420490272),(2087,32038895686789422534418462),(2088,421969743244995415558647847415999757533206),(2089,28317910111547137574119073653030055515311594217494),(2090,1010265461440143036158560649282),(2091,1585320401322582033),(2092,74355690216367624021074070),(2093,9150233644879191466009),(2094,10330568530181138620436),(2095,126456051982423),(2096,2150190460839210870385628521054212),(2097,1657385142521823249),(2098,3984857043629741932592),(2099,436900845264027665),(2100,141304223694912),(2101,4990062091780815740251610734182534),(2102,9445881522747994398879),(2103,77078356151935922735431837),(2104,633901773822614611312606175319),(2105,33249260460512247917215751),(2106,633901773896676362165463302301),(2107,4058770138308480204832),(2108,4280131070491999264821),(2109,348491185511860379796876932613017036914845),(2110,633900564749225565285903826968),(2111,26297162171439285639757831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1922840c3c9157d 0x1a0c3b550838aee 0x24ac48b8cff14d2 0x421639b83c70792) (w 0x34b2843c07517d9 0x422639b876b09f2 0xf0c19786051301 0x422e4518f2e8c0b)) (q (w 0x2c425f2c1df17c9 0xb94173873b1ab6 0x36826adc43f1a6a 0xed4494508d83be) (w 0x23864bc88e11296 0x2b5c13687dd1f2d 0x423e1c783108fbb 0x32b422083b71a69))) (q (q (w 0x2592848c3f703e6 0xf0c75b49659f56 0x3eae3698737135a 0x1812849c5891f71) (w 0x264451989ad06ca 0xd7c4c950958f06 0x19e40b1509786ca 0xc445948636a133)) (q (w 0x2ca62838da68c6f 0x1a226c1c6fd1b05 0x30440a8509b8582 0x47c1208bc0a13b) (w 0x20264048338a13f 0x1a22721c6831c85 0x27c05b50a18576 0xf1c5348e42a147)))) (q (q (q (w 0x4c4244e4399fe 0xc42852c017001a 0x2544cc50a79822 0x42a60c9819902de) (w 0x249a792c2f51e49 0x16bc3ae50ab83aa 0x10147ea45af8e72 0x16de2db8aea880b)) (q (w 0x312a39cc6831c71 0x32447434fd58d12 0x5bc04f8d769923 0x23414b8195016a) (w 0xba2856c1e90cea 0xae605f80b70572 0x42b428f808f0ce2 0x234851467183d2))) (q (q (w 0x7a46a982850d16 0x2f428f8d76a147 0x428c16382bb0d0a 0x1d74367873b02c6) (w 0x1ba40f486710b5e 0x22f22d7c6451322 0x7746e346719fea 0x1e741c8468580e2)) (q (w 0x400e8018d20a15b 0x42be2ef85e52149 0x422417790930eb1 0x107c1ed838f1cee) (w 0x1c0c39b86e91ef6 0x1940a9509383c2 0x78403b8e0ca163 0x42d68368b9aa167))))) (q (q (q (q (w 0x1d62613c1e1184d 0x133450150b5a16a 0x42de0ff80bc899b 0x1d527ead0891fa9) (w 0x197c7de44cd899a 0x416612890588eab 0x108e03b81d50845 0x194c6a381ab1481)) (q (w 0x16140b341ab8ca2 0x16165368fbc82cf 0x347a329ceef0f79 0x7c7c48bc7978e) (w 0xf947718f989f13 0x3e0a7ccc3e31dc7 0x3f8c5d84f838cf6 0x136a7f1c40b0252))) (q (q (w 0x11477150b9811e 0x107460b826d073a 0xb7c41287ed083e 0x2b8c20f4ee38452) (w 0xc4a85dc1e315c7 0x3dc61550bd8446 0x30ae8158ee681ef 0x309c85985470aad)) (q (w 0x42fe28882df03c2 0x27ea82cc71320b1 0x47c83f50c180f2 0x28c163906aa0ff) (w 0x1ba417740a3814e 0x41ae2628d7885df 0x3c4a629c5e518a5 0x1c0473f4f138efe)))) (q (q (q (w 0x224638088909cff 0x1ee2161c52b0585 0x1bf46c347b98dce 0x57e387815e9b0f) (w 0xdf27acc6ff1eb1 0x1b945db437d888e 0x3fae10e8fea976f 0x32ba7f4c6e31fd1)) (q (w 0xcc47e04caf9802 0x38c63728e309f83 0x2e2a7ecc6e51fb1 0x1bfc81c4b8b8dc6) (w 0x42163bc9084a073 0x1e82801ca2d2005 0x1bf464547a19fbe 0x270638089c09917))) (q (q (w 0x8127a9c4471ea5 0x3c0db42058efe 0x12be32784ae836f 0x41820c6c64f0319) (w 0x19447c15061888e 0x28e15f80a29f07 0x39c2208cfdf0821 0x1c044974e718dfa)) (q (w 0x2b9e1988ae6925f 0x2f02302c7850c09 0x1c0484f4bc18e02 0xa2e114828aa13f) (w 0x3d523f0c46f0fc1 0x11147d14f55888e 0x50638081409f47 0x1b644c380071a61)))))) (q (q (q (q (q (w 0x16f419486d30eba 0xf3c08283250de2 0x34c61ae8fc0930f 0xa7a0dbc4b3036d) (w 0x1b9c83c40ed81da 0x3f060899036853f 0x1f82699c6e31a65 0x351c7d147e1888e)) (q (w 0x75403b8dc69a8f 0x40de4128b129f47 0x3ed66968fb51de1 0x3faa6cdc0771b35) (w 0xcc480a8b3102ae 0x334c734840b1a92 0x1c241ad83090eea 0x301c2fe415785fa))) (q (q (w 0x3fae81b88729663 0x40565958c390515 0xd5220bc81b082d 0x18a281bc6c70da6) (w 0x35ac57450799be6 0x17943408cec9ad7 0x2ba4140901299db 0xd646698cef064e)) (q (w 0x404e0ea814e95d3 0x19fa861cc670f79 0xf843fc4f819f02 0x431e0b781b8a18b) (w 0x2ba2864c227062d 0x23b2574c6f105fa 0x2ce2865c1db03c2 0x4643808e750d6e)))) (q (q (q (w 0x43360f488e69ceb 0x9b2857c2ef215d 0x10348214bc7978e 0x170479650438bca) (w 0x3dec777881aa19f 0x24be4978152a1a3 0x207c53c8a730f82 0x1f1c60a50d39036)) (q (w 0x435e09b8864a1ab 0x1bc45bf8d630509 0x43660ea89349ac7 0x3cfa86dc0171285) (w 0x20bc23b4f3f8ba6 0x43762b58a0688ef 0x8a462c50df9422 0x3166513899f00ee))) (q (q (w 0x8a458c8a6b0c6d 0x1d6439b8a588c6f 0xe3c1cf89310b7a 0x28ec4d486ef1646) (w 0x53a870c1e10ade 0x2c643464a8d951a 0x44c77187bf10b2 0x16bc769895520ba)) (q (w 0x18c47589350b7a 0x371c342838f073e 0xb7c59186e70452 0x18842a18a3f14a6) (w 0xc5a2d7c1e10826 0x1a1617b810d1ffe 0x2a36296810d1519 0x24822a9c553029d))))) (q (q (q (q (w 0x1b9c6db8311045e 0x16be3ba85ae9b6f 0x2e9a78acb191e29 0x20743f2841d055a) (w 0x197c3ce83911e2a 0x371c52f806500d6 0x2c8c871c7370d0a 0x1e34373822905be)) (q (w 0x16bc52589f91476 0x16be0f085eb0826 0x43842d787a71351 0x1dc1148dc68b5f) (w 0x285451f82df0f4f 0x1d642de8922a1c3 0xe3c1cf807721cb 0xb7c1148b231b8e))) (q (q (w 0x1724690894aa1cf 0x282428890b30b82 0x78437790b3a1ce 0x1e9c50850e98e6e) (w 0xb7c87487751476 0x38fa3d3c1e121c2 0x8ec17687c30cf2 0x1444403846702aa)) (q (w 0x266c16f8c2700ee 0x16be0f085af0f4e 0x1e9e519857514b1 0x38fe51d8575144d) (w 0x18dc4a887bf20b9 0x28bc3bb8a2d0b62 0x1e9e71f87a70ade 0x289a71fc7bb14b1)))) (q (q (q (w 0x43b651d90eb8ad6 0x249c3f285bd0c6d 0x1dc7d1856b04da 0x3e8e11490df0eea) (w 0x28b46e381c912a1 0x3e8c5088a2f00ee 0x1e9c16f82291c7e 0x15ac4cf47a7a1da)) (q (w 0x1e9c7d1c9a91c7f 0x1dd485945af8b5e 0x78432290e10e6e 0xb7c8718a588f4f) (w 0x28ec59186e70452 0x1bbc3d38a4b13f2 0x1cdc57b47a783c2 0x1f1c4518873135a))) (q (q (w 0x42fc0aa838f0f86 0xb7c4cd80770a22 0x7843d389a90c8a 0x2e6c17747a78dde) (w 0x2524493906d2006 0x15ac801c77512ea 0x1dd487381c903aa 0x43ac37787bb0e6e)) (q (w 0x15a451750b38c8a 0x1e9c859864b21bf 0x16be2d787a71f46 0x23b42de8acb1221) (w 0x1e9e591838f073e 0x244439b87752169 0x2d9c0ed88ed0b7a 0x240a3d3c8f30f4e))))))) (q (q (q (q (q (q (w 0x23d448287a70ad6 0x16be37785af121a 0x1dc59386451369 0x26e40f08dc7138e) (w 0xdac11482df0ad6 0x270c4dd899311ee 0x43922d7c4130b5e 0x24423d3c38f073e)) (q (w 0x17f41ed85c11cee 0x406c2fe4fa3883a 0x4dc03d8060a037 0x2b1a23ec25508fa) (w 0x170c3f050b38e86 0x198c6328bef0bfa 0x3c5461c8c2310e6 0x1efc3e187c7059e))) (q (q (w 0x144411481551b8e 0x27344eb89d300ee 0x438e2ca8bb4a16b 0x43963e3863710e6) (w 0x439e03b81550f7e 0x39741af89bb136a 0xcfa875d0b50f06 0x347c56b810d08b2)) (q (w 0x1f9441b8a0f02a2 0x18da19fc0770f7e 0x8a42de833f158e 0x27244e689d3186e) (w 0x43b687586210e86 0x8a42de8637067d 0x26c44dd89b51236 0x1e0c72e835f21df)))) (q (q (q (w 0x188487581d721da 0x1e0c39750eb8dde 0x43ac4c9899506be 0x4222875c7050dde) (w 0x429450a90ed87f2 0x2512878c5ab0b72 0x53c46d81132122 0x43c431b87bf211a)) (q (w 0x28fa873d0e712da 0x21cc2fe85c11f4a 0x1dc28881550f8e 0x1e0c1af90e71412) (w 0xcfc8728154a1cf 0x26ec4da822900ee 0x42d43c190e71362 0xcfc3938636a16b))) (q (q (w 0x274c61b82290b7a 0x236a872c9c9139a 0x439e4b689452122 0x373448b90911225) (w 0xcfa6e6c7430b7a 0x373431b88371bfa 0x238411490e70a22 0x1e0c877878306be)) (q (w 0x72c0ef81d721ca 0x17245d9433fa16a 0x42444694bb38b82 0x38340e581df1276) (w 0x1e0c03b85111766 0x264c4ca899b06be 0x15bc875833f12b2 0xcfe38285af0c42))))) (q (q (q (q (w 0x1f726e6c56b13a1 0x1f0c5398c39162a 0x1ab435c82f50f7a 0x8a403b8c5902aa) (w 0x289c5158a070dce 0x42444a44b158ad6 0x25d40e981c111be 0x16f41e4907a98b3)) (q (w 0x15ac4ba8c59124e 0x26e262cc1bf06be 0x2c5462c8dfd8ad6 0x38fc3a18aa91b9a) (w 0x1bbc310833f0ade 0x29840a7433f8b5e 0x172408985fd1553 0xe3c06b8910962b))) (q (q (w 0x2fcc78a83110cbe 0x8a42fe887310d2 0x17047d2891098b3 0xf240ec88eca0f7) (w 0xfdc848843d1192 0x32b285ac1bf11e6 0x73c47688c90792 0x6fc85a88ef038a)) (q (w 0x16f475650b591e6 0x43967218abe9d5b 0x241483d90b518b1 0x15ac83e89030a22) (w 0x23dc47c835f0f06 0x1bbc310833f11ea 0x423c6ad433f8b5e 0x21cc4738bf303e6)))) (q (q (q (w 0x262470685fd00e2 0x303a62cca3b0452 0x27440280bd0f8a 0xe3c67f842f0622) (w 0x239c84881f31ab6 0xfdc62c85010a2e 0x10be51d82291312 0x1ef458c8a730d19)) (q (w 0x2544089814f0f7e 0x28ec3738229085e 0x3832217d0710dde 0x26a2346c0770a22) (w 0x14d2217c90d085e 0xf243ac843f0e76 0x254449883f70b7a 0x6fc0e581df03ae))) (q (q (w 0x2b4c48686ef085e 0x270c2d789db0e86 0x15a4508442f867e 0x303e5178dbb0e77) (w 0x2c4262cc6371475 0x2362588c43f05ca 0x116443f84950d1e 0x1f6c18b87951006)) (q (w 0x1f7456b810d05ea 0x20dc507815104da 0x1b9c11487bf0fca 0x27e45258a3b18b2) (w 0x1e142d8862100ee 0x437c50889db145e 0xcfc4d4890d085e 0x27fc54a433f8b5e)))))) (q (q (q (q (q (w 0xcfa217c6ef0e6e 0x86c1a8433f8e42 0x85c47645af843a 0x16ac2dc8eec842f) (w 0x19c262cd0ed13ff 0x662338c7130b5e 0x2da6adc0890206 0x38360b781ad1066)) (q (w 0x2f283dc09f0379 0xadc221508f89da 0x1b8447a42b7887a 0x9ce13983eca16b) (w 0xfb62d585b91331 0x3ff2822d0450f85 0x1ce2873c5ab0b72 0x16c43bb906f085e))) (q (q (w 0x6be0d780b6a1d7 0x383604481ed1c19 0x1fda6dbc3911b6d 0x1fda877c3930746) (w 0x2ff2878c3970752 0x153c5df852b1cca 0x35ec2dc8fc69ccb 0x271c6aa870b21ca)) (q (w 0x3f1e011861c9af7 0x1c2c3bb85db1f69 0x25746bd4fb58e6e 0xc526bdc93d0dde) (w 0x3cc63550f385ea 0x25447da8a5898d7 0x12d41774fb59312 0x177c2a78f330d46)))) (q (q (q (w 0x1dd473b90890b82 0xa2420f44b59466 0x2522144c39d0622 0x1b9c580439d896a) (w 0x202c58c8a3b096b 0x23ec7da4b0185e6 0x2c042d882f30dde 0x170c6a384949603)) (q (w 0x309c346851109ca 0x43d616f81e100ee 0x170c8028d390d2d 0xcc44d887010b8e) (w 0x3bec2a646979136 0x197c87a86970bfa 0x1cdc16f841f14be 0x296412087f9105e))) (q (q (w 0xcec1ee83e11f7e 0x208c4398f8d1e9a 0x29e45398c231146 0x1f0c3e287c71632) (w 0x78474c87bf0f7a 0x292c4ed8b01145e 0xbcc08c87010c42 0x23ec1ed839c8d2f)) (q (w 0x2c6453c8a731e9a 0x46438087bf0f7a 0x15bc503439d85e6 0x1c141ce8d9b1603) (w 0x144439b8fb2873b 0x78487082df217e 0x21cc3e188a30916 0x3bee08c8e990f8e))))) (q (q (q (q (w 0x43844a290af1ced 0x2c9c6304fb38c8a 0xb7c20f838f1f66 0x3d3447d83db1df6) (w 0x1ef43e28a791046 0x4641ce81e11d32 0x1a5c2b582f30dde 0x1c8419f833106d6)) (q (w 0x2c6425a89d2873b 0x2acc1798d9b0f7e 0xe76390833f073a 0x1bbc2d890e514b1) (w 0x42241f646979312 0x296438590e51df7 0x29e47a683db15a6 0x104c37787430f7a))) (q (q (w 0x39ac52c4fb39312 0x3ecc0a781d71262 0x1c8408c8697145e 0x439234bc39d067e) (w 0x25e48724fb38b62 0x2c6425a85b1147e 0xcfc17986ef0f7e 0x439450a50af873a)) (q (w 0x42bc6cd896d0b62 0x15d41ce86ef067e 0x29845da45758d2e 0x28dc5df87f2a15f) (w 0xc5c1ba8223044e 0x17042a786a3062a 0xf6c1568a3f1cee 0x29cc25a8f4d0676)))) (q (q (q (w 0x1efc3de8b1914f2 0xcc44d887011b36 0x1a5c19f82f30232 0x26c15180b4a17f) (w 0x356c21388491556 0xed47568c6b1622 0x248c4a283c90b7a 0x1e0c2b7896d18fa)) (q (w 0x6fc0eb81cb00c6 0x4292213c151029e 0x439484485ab0b72 0x1c142b7896d142a) (w 0x3d341ed88498f06 0x2c0421387bd14f2 0xcfc3778119217e 0xe762ba839d0d2e))) (q (q (w 0x1f143ba88232125 0xb7c4cf8e99135a 0x26a408c89950ad6 0x109e19f839d0e42) (w 0x17ac2d890e52129 0x75c346457592b2 0x2ecc4d68e6b1232 0x15bc4cd8575133e)) (q (w 0xe744d484270826 0xe7631087210dde 0xe74213d0b51219 0x439484489fe8aeb) (w 0xe7c10b46978e3e 0x76c4764217871e 0x186c30681629623 0x1a044ff8ef09767)))))))) (q (q (q (q (q (q (q (w 0x39dc79688ef081a 0x1bbc47985c10b92 0x85a4ffc7750e6e 0x16f483a42178dde) (w 0x76c5d64c7d8dde 0x23bc8368c7d11da 0x201453c886f11f6 0x2eb639b88f30ffa)) (q (w 0x85c5d68b630629 0x1cdc47a82f311f2 0x27fc3ba856f11fe 0xcfc2b589031222) (w 0x21a219fc39d0aea 0x14442fa89051e2a 0x390c2ca87570cbe 0x23fc4ff833f21ca))) (q (q (w 0x244439b87750ade 0x1bbc2ba856b1206 0xcfe1ce88f511e6 0x37c400b84510a81) (w 0xe7625d8013001a 0x15d62bc84610899 0x125424984572095 0x2eb6654854096c7)) (q (w 0x32a6033846f0d55 0xdf26f8c5430af1 0x80415b504b808e 0x3e2e3ca8f8aa0eb) (w 0x15e2849c82908b9 0x45c85850958916 0x42d608b8ca8a163 0x41d20a0c2230281)))) (q (q (q (w 0x9b283ac3c90f0a 0x30e44118f859f0a 0x42fe0a987c30f8a 0x115464f50e185be) (w 0x43de0ee8c14a1eb 0x296287cc6e11261 0x1c84377898921d6 0x43ee3908a2ea1d7)) (q (w 0xcfc07190f921d6 0x43f639089c2a1d7 0x3ecc49350eba1d6 0x3ece3778935122e) (w 0xcc44d882f30281 0x7243908fb48283 0x1c844ed4fb58dde 0x24e4341906ea1ff))) (q (q (w 0xf6c1f18c7f1896 0xe3c87f8fb504ae 0x1c2c39b85b70eee 0x43ec37785bd1aba) (w 0x95e19f80e321f2 0x28cc4c8836f20e9 0x1bbc7d98e6b0b7a 0x38c875833104ae)) (q (w 0x41b463e4257867e 0x1ce463e45b78e6e 0x1ce639b85bd085e 0x42527d9c3911e6d) (w 0x2c727dac5eb0a86 0x43e2682ca591a0a 0x3ed412b506f81c6 0x438603b90e09f6b))))) (q (q (q (q (w 0x153c2a885c72095 0x9542ba8540a097 0x1d04584834b0db2 0x1c2c7d385bd0dde) (w 0x117c2a045758816 0x313e08c8c4e8e83 0x8a40f48d0911cd 0x3acc51d865f1866)) (q (w 0x150436c86f51736 0x17ac2ba901708c2 0x26242de87370dde 0xe44032879c8aeb) (w 0x3dec20f815307ca 0x1bd60f088250f8e 0x141c1be8065217d 0x21644398aa31cbe))) (q (q (w 0x15d44a881130dea 0x18842a1837305be 0x292c06e80e501b2 0x7847da8a1113f2) (w 0x41bc73586e113b6 0xdce12b8d05067e 0x107c5a183e12159 0x78441287c71ef6)) (q (w 0x3fcc22f8c2a86fb 0x239c29481e90a82 0x1bbc31080712096 0x28444c485bd0e6e) (w 0xb7c1be8859217e 0x292c06e80e501b2 0x39ac4ed81e113f2 0xb7c868437d8232)))) (q (q (q (w 0xdf44a885c907c6 0x276c1b98edd1386 0x41bc7358fb50dc2 0x95c19f85431a0a) (w 0x3c6c0238b2884af 0xb0c76c81530bfa 0x255408981cb1546 0x150c5298a011da6)) (q (w 0x20943f68f848587 0x2fbc2a385fc86e7 0x43841b9883f10e6 0x1dc28881e105be) (w 0x7ac1af82b686fb 0xdf456389df0792 0x28542b58a330e86 0x38c49a85bd0ade))) (q (q (w 0xcfc12b86e91322 0x15d674d8872856f 0x150c76986e18bfa 0x14444aa81cb0226) (w 0x28cc2b78a15056e 0x30fa15bc2570ad6 0x2b1c4ef83c903d6 0x318237ac5bd0e86)) (q (w 0x15ac51986f506fa 0x38c49a80d904ae 0x21bc16146f5867e 0x1a6a161c7c510ae) (w 0x32a432f8bdd1f2e 0x277c4248ead0a22 0x23ec1ed83e7158e 0xb0c40788a71e9a)))))) (q (q (q (q (q (w 0x1bd476989550396 0x271c380811905e6 0x294c5008935056e 0x38c3a185431466) (w 0x15ac37480dd01ca 0x247215bc33f04ae 0x3ff41be82ef1c86 0xb0e07189171246)) (q (w 0x1bd64b0837d12d9 0xb0c424ce6b0e72 0x348480190890bbe 0x1c14071819b0816) (w 0xb0e3ba856f0ad6 0x23ee49389750e71 0x2ca603b85111c25 0x2d0e08981cb0b92))) (q (q (w 0x2124615c9131246 0x38c16188fb01c6 0xb0e3ba856f0ad6 0x212649389750b6d) (w 0x23ee34085e51e59 0x439c872837d1239 0x32a607189171246 0x32a473586f50b6d)) (q (w 0x1dd442486e90ade 0x1bd647d80e30ad6 0x17a2424cc2b124d 0x280c615c4a9095a) (w 0xef45d4cba91953 0x21242de8e6b0eb2 0x1dd42b782c30dea 0x150c2b582b70e6e)))) (q (q (q (w 0x1c14374833f01c6 0x3b8c439425784ae 0xb0e39089a8856f 0x19e45d843bd84ae) (w 0x21262dc8fb88deb 0x34162e0867920ed 0x3bc432f8d0d1896 0x25643a18aa5085e)) (q (w 0x2a9628889ad0e6e 0x75c55285ab1091 0x23ec83685b71232 0x266c38b870b12b2) (w 0x21264d687750ade 0x44c2b78b291335 0x212449d85c90396 0xef42b5899f0dde))) (q (q (w 0xcc05b43bd84ae 0x14ac2a74037806e 0x1e443db80e89093 0x14b47b840e98422) (w 0x23ee0f48ff28f6f 0x3a4090852d0a9d 0x2a960148f888243 0x4392594c3bd1221)) (q (w 0x1bbc479877918b2 0x167c57e4c598e16 0x23cc3bc86969c27 0x109a34bc70b0dde) (w 0xb7c5714427877a 0x85c0ed8ae38a22 0x316439c88f911da 0x15bc47f873711e6))))) (q (q (q (q (w 0x9f45d447398eea 0x1bbc2de85b718fa 0x31663ba870b0e6e 0x1fcc5ee811f177d) (w 0x107c1ee83e105b2 0x219c4128a730836 0x37c0ed85fd10e6 0x85c62c88ed01ce)) (q (w 0x23cc10885430826 0x23dc38087371212 0x144447a89ff0e72 0x23fc19f856b1206) (w 0x109c59487750ade 0x16545c942d9877a 0xb6447c90e50d2e 0x27fc47988f50a22))) (q (q (w 0x15bc47f856b1206 0xef437784271652 0xcfe04d80b685b3 0x153a1dec79d21e1) (w 0x8a44f3442790ae 0x23f406c8d108d2f 0x22f239cc6ef0c6e 0x39c3ce48bda00e)) (q (w 0x10aa06fd0f101be 0xbcc21540e79ee6 0x5f458c84b49653 0xbcc54887d31016) (w 0x1c3c876417d823a 0x24441b489de8fa7 0x3fe42d58a029727 0x3e941fc8c599856)))) (q (q (q (w 0x31f639b86ef0e1e 0x714548817d04fd 0xffc17985c112a2 0x3b744e18b7707b6) (w 0x258c87686812112 0x26242a1870b1c86 0x8a43738e6b1262 0x35045968e8682fb)) (q (w 0x270481c83bc84ff 0x29cc59587b9062a 0x2a343df87bd1632 0x183c4e182f31fe2) (w 0x150c51d8c7d0dce 0x24c40718a4b13f2 0x25446b68a451cd6 0x75c2f589510b92))) (q (q (w 0x2fea1dece6b1262 0x430c0a749c18486 0x2cb608c82f30486 0x203461c888b0515) (w 0x25746128f948517 0x9de13b821d0436 0x2c64539871d0629 0x38c0a787bf0f7a)) (q (w 0x1c76179811903ae 0x153c54786a30629 0x1efc3de8b1914e6 0x44c0718ef312bb) (w 0x38d42a64c25921a 0x25764ae814e98fb 0x344636586d90699 0x203a4e0c11d1381))))))) (q (q (q (q (q (q (w 0x35b608e8f4d1ebe 0x6d271ac0e31659 0x3e4c1a58aa10862 0x38e42ef8ef90582) (w 0x25744e181091f4a 0x243407181d70e3a 0xf1c1c783ff1262 0x2cb2550c98919fe)) (q (w 0x282a596c0e303ae 0x322a74dc8e30a26 0x1ad46594ee38486 0x18dc3df4cb38a52) (w 0x3dc608c8be49ebf 0x269a7b9c7c717c9 0x28424d3ca7914e6 0x1b6a039c8e700e6))) (q (q (w 0x1ff42154f858a62 0x119600484649f13 0x31617d80c514c9 0x1ef455d8be511b5) (w 0x299608e89c10f52 0x3e56495871d120d 0x1bbc2a18c591ced 0x316638187370bd6)) (q (w 0x245c13b8d6d11e5 0x3a6a13bc5431272 0x203c43785f714ca 0x38d44774a659522) (w 0x3bf45328913129a 0x192459384290176 0x112c15182970e2e 0x9dc53483fd19fe)))) (q (q (q (w 0x15bc380841307b6 0x232a532ce6b0ae6 0x17dc28b8b7d1ada 0x144483e4b7d9dfa) (w 0x10a403185f702a6 0x2df405d80b9037e 0x2a4440787c510de 0x12d2548c11d07b6)) (q (w 0x252c0718eef0ffa 0x15bc548891311de 0x16541798a650c42 0x33fc22582a3052e) (w 0x17a427d84ed14d2 0x9dc77885ab0a86 0x104c735857307b6 0x31641fe86ef0e6e))) (q (q (w 0x3c543df4a918bd6 0x26ec0898ef301c6 0x2df649e88f71236 0x35b67fe8d6d1dd9) (w 0x1a0427e84ef14c9 0x33fc225865f16fa 0x104c1ed827707fa 0x2996735857307f2)) (q (w 0x340098d6d1285 0x29947964d6d802e 0x2df46b685951522 0x16ac1fc844b0cbe) (w 0xbbc37787371de2 0xff4209827719fe 0x39ac2b98c5907b6 0x1a04596894c94cb))))) (q (q (q (q (w 0x1724796891311de 0x1c046b68a650b82 0x16ac17783f916fa 0x197c37787371de2) (w 0xf6c13b8cff0896 0xff42098e6b0ae6 0x464477427798b2 0x1ab463c4a65823a)) (q (w 0x2a8a4aec95d029e 0x9fa548c7bd14e6 0x241447b86e70452 0x24a45fd8f8884ff) (w 0xbcc38e82430232 0x259475a8e8696fb 0x75c373822920e6 0x26fc48d89bb01c6))) (q (q (w 0x9fe13f89b116fa 0xa9413f8f951379 0x1c7213fcfd520be 0x4214479871d8e02) (w 0x9fc31090e51af6 0xe3c54a865f1cd6 0x192213fc6ef157e 0x2c9c7d3856f21ca)) (q (w 0x15cc377827f06be 0x19e473b85c10e06 0xc1a13fc7371b3a 0x32e36d85410196) (w 0x9fe1ff819b04fd 0x17dc43987c71b75 0x75c2b790a50a22 0x16e48738eed01c6)))) (q (q (q (w 0x15cc735827f0b2a 0x177c2e087032112 0x223213fc3ff1cee 0x4646a08529084e) (w 0x32e37e89930196 0xd7c46881a915b1 0x32c183c3ff1cee 0x268c26989a10c26)) (q (w 0x33fc7218a950582 0x3ee417785b9076e 0x19e413f895909ae 0x367484485c10bbe) (w 0x1d0c1ff85731cee 0x32e38187370dde 0x9fe39b840d1de1 0x3bfa213c0e312b9))) (q (q (w 0xd341a7823b0212 0x135e03b8bbc89a7 0x38c0eb8fff0969 0x259651a892b0bef) (w 0x10aa56cd04502a9 0x2df6179829f192a 0x2216672888518c9 0x38c62cd0a702a9)) (q (w 0x46473c4c79873e 0x271c4888a1505e6 0x1bbc2de8eae992b 0x1f363e684929adb) (w 0xe7c0718b1b1d31 0x1ad483c4d7b85e6 0x293259ccb390676 0x1ea459c85c10d72)))))) (q (q (q (q (q (w 0x293623687010486 0x38d673a86b91671 0x350273ac56f0c91 0xf6c33c83351be6) (w 0x35061218e771e5a 0x358c1dd906d1751 0x1d5a1ddc42f0eb2 0x3eac1928ba99a46)) (q (w 0xc244c085b90a7a 0x39e637783c306ca 0x2ea619286d31751 0x3a6e50880771e31) (w 0x29c2757c24319c9 0x116430e4a7181fe 0x32746724ef38456 0x11b45398b2b0a9a))) (q (q (w 0x16ac2dc8f32993b 0x30560e98c1499cb 0x360a77ec46d1ce1 0x360e33c8a5d0d6a) (w 0x90c71ac1191c69 0x90c2368e349dff 0x3e262958f349e33 0x284277ecefd1421)) (q (w 0x2cea7cac7011e32 0x37240cb4fab86ae 0x41b46158f2c9f6b 0x3d8c4cf8d630d06) (w 0x1dc08c8a4d1452 0x25d42a185731206 0xbbc1c7842f144e 0x29ac4f34d6385be)))) (q (q (q (w 0x8a413687e51632 0x240c4cf80770dce 0x358c4dc857312f6 0x197c513897505be) (w 0x25ee177838f152a 0x31e262bcc571b35 0x3bba6b1c1d50452 0x28a43de8681219e)) (q (w 0x26e408c8a4d02a6 0x1dc6b1899f1a92 0xf6c0ea8a2712ea 0x249c4e887032112) (w 0x3bfa526cce50b7a 0xa2c19d4ce58dfa 0x4641798fb98486 0xe3c20b4ff18dfa))) (q (q (w 0xa7c4cd441794f2 0xb7c5bc826c9fe7 0x12ee25d84509ff3 0x194e1f1865320b9) (w 0x3ae617080711d71 0x3abc4478bf316f9 0x3c663808f189fff 0x29e453984671abd)) (q (w 0x54c11d87bd05da 0x357e08c870114f6 0x153202cc0590379 0xf6c69250038b82) (w 0x40e63fd82cc9a4b 0x411649581d7120d 0x17fa825d0ef1e6d 0x41b6284905d8b3e))))) (q (q (q (q (w 0x412c820c3e12081 0xe3c32f89e6a0df 0x8a43778759152a 0x348448d49e78e6e) (w 0x11847a55073926a 0x41f64d38866a0f3 0x369a842c1f30175 0x75c81450a781c2)) (q (w 0xa861508674a053 0x111e22384490a95 0xba2224c7b701d1 0x1b446d750ad8526) (w 0x29ac37787390d2e 0xd8c5d48a708d2f 0x135239cc6ef01fe 0x3acc36885410ae2))) (q (q (w 0x3ec0fd8c330332 0x13561e485bd0dde 0x182538c50d20b9 0x4147e24061849e) (w 0x35c40cc4ba98b7a 0x21842d34d7193fa 0x218617a842a8b4f 0x347a6d7c07902c1)) (q (w 0x3b527e2c06f08b2 0x30cc759505d84a2 0x1ac3924c338b7a 0x34fe0358d3ea17f) (w 0x433e33d84731559 0x3c440c6839110c1 0x1542430cfbd182e 0x4386392879f0a5a)))) (q (q (q (w 0x439e1d182d5083d 0x43ae247806f08b9 0x19ba876c51117da 0x11b47a4867f04de) (w 0x1fc4414889321da 0x144414686510fde 0x43b6035826a851b 0x34e26d3c59f1b4d)) (q (w 0x43e62fe85f90b32 0x3992880c7fb20dd 0x407c074510388d2 0x43ae8758492a03f) (w 0x441649e8fa5127d 0x441e87588271e8d 0x34343408cf7085d 0x1c2c39b8ee716ee))) (q (q (w 0x3ece3fd8fb299ef 0x3a5a884ca712201 0x3743cf4e978232 0x8bc7e3510b81ca) (w 0x4c486b4fc79836 0x443616c8906a1af 0x23dc4838eaf1209 0x11b45f3510f91fe)) (q (w 0x26544f389de97cf 0x3c6450a511193a6 0xac2fd5113938e 0x2fdc136850b048a) (w 0x14c460645fb9b62 0x445609b8354981b 0x153288bc0dd1519 0x380a88cc11708ea))))))))) (q (q (q (q (q (q (q (q (w 0x262c8254e038a5a 0x27ba825c1d52026 0x18a288dc11708ea 0x262c62d4ad595aa) (w 0x316e3ed87df0f2a 0x54a497c92f2095 0x2bca88ec1130382 0xfbc6234af385c2)) (q (w 0x311e881854c87df 0x1b4433a84d10a81 0x2cdc42044d1853a 0x1bbc3c283c31b56) (w 0x95488a48418b62 0x291414f89a8966f 0x15cc5084dab9476 0x1c842b98daaa207))) (q (q (w 0x10ac15480de9b57 0x1a47ac8ba7096a 0x24c440887ed17e6 0xbcc756888f110a) (w 0x26a44ed8eaf0486 0x15cc3908a3b148a 0x51410887212206 0x41a46d5864f0cbe)) (q (w 0x37c80f464f8e42 0x1ae429684b50856 0x20f452e8245047e 0x22045f98a731916) (w 0x3a1c838888310f2 0x26a44e182290dce 0x28bc5258a3b148a 0x1c8483481450422)))) (q (q (q (w 0x37c21548858cbe 0x1f4c1f640df896a 0x270c4428a59152a 0x440c327857313b6) (w 0x2822327c72120d2 0x2df2442ca0b1fe6 0x223c52c8bf30e6e 0x28ec52289a91d5e)) (q (w 0x36ae39086ef1422 0x1fb460b4ff38ae6 0x90c881c88f203f 0x28ec52289a91d5e) (w 0x440c75751159422 0x26b45248243147e 0x3fcc88a8775142a 0x3a1a7f9c64f0e42))) (q (q (w 0x228c43045858b0a 0x20843fd8b191702 0x171c2e1881d103e 0xb7c2888ae3083e) (w 0x4a403c806090c3 0x118c03e803e80c3 0x120c0c4806113f6 0x10348218235036a)) (q (w 0x26245cd83d1013a 0x1c3c30987370f4a 0x30cc09480fb0dde 0x254407d8fe32056) (w 0x78c0e8893111ce 0x297c43081bf03b6 0x14442c2865f0cc6 0x51410885430e6e))))) (q (q (q (q (w 0x29141148a111496 0x1c844d48a3b0dce 0x1c8451789c314b2 0x1863278ff30ae6) (w 0xf4678c8fff1209 0x241c735811912c9 0x1cdc1e88a2913aa 0x24421e8c2f30dde)) (q (w 0xf461e88a491e32 0x197c5968ead1245 0x281c4e6888511fe 0x41a403083d11416) (w 0x266a1e8c7010e42 0x120e4d188f51e32 0x2f6a1e8c06107a2 0x2a844b1464f8c92))) (q (q (w 0x39ac83887d3077a 0x41a44ed89c3121a 0x32c13b43bd8e42 0x29ac2dc91108197) (w 0x20fc41b8ffb17e6 0xd245f7893f1f52 0x32c4e988f90dce 0x1c848348061077a)) (q (w 0x9de23683d10dfa 0x1c0c1dec35f0c9d 0x221651789d11372 0x9dc52280cb13a9) (w 0xf443909069110a 0x2f6c1af89de8197 0x357432489c70e12 0x32c1e8872120d2)))) (q (q (q (w 0x9de384864e8197 0x28444e689b506be 0xf4439090690196 0x264c84b82768197) (w 0xf4406589a9132a 0x2c9a065c72120d2 0x104c198836b0c92 0x9de06580611b56)) (q (w 0xcc41218c95147d 0x18413b83d19492 0x44543ba83d084ef 0x184065872104ee) (w 0x2c4213bc0610906 0x198c54a88610b7a 0x1b9c28885850cbe 0x241448482170452))) (q (q (w 0x2dba10bc7370422 0xdf461343d18a22 0x85e23682170907 0x26f4483837d21d1) (w 0x9dc03080cb042e 0x16f44bd8a02842f 0x240c03b8d63124e 0x1cdc10b8a27145e)) (q (w 0x32c03087210dde 0x193e08487cc842f 0x244234bcb190d2d 0x28cc524846d0906) (w 0x85e03080cb042e 0x120c442cb651219 0x184065872108da 0x1dd45244965842e)))))) (q (q (q (q (q (w 0x1c844b28a4512f7 0x1dd45194965842e 0x85c4b28a2f1543 0x16f434b42178e42) (w 0x38c20f8923103a 0x1bbc39b90e90f4e 0xb7c0f08a090dce 0x23fc13b89b5142a)) (q (w 0x32c10b8a0700c2 0x1e9e3ba8a148d2f 0x1c8410b8a110d2e 0x17043ba8d20842f) (w 0x24ec2888b6f135a 0x264c0f080770692 0x23d44cf899b16ba 0x9dc10b89a91346))) (q (q (w 0x18639080610196 0x1c842b6856b1219 0x170461240cb80c2 0x3eb41c789511262) (w 0x1cdc5758a2d1cd6 0x29642d887210dde 0x3c644e181450dfa 0x279c52c42178e42)) (q (w 0x9b43f28b1914d6 0x1b9c10b89db05be 0x16c43908a3b0452 0x296210bc56b00ee) (w 0x1a5e3c082778eee 0x18439080cb042e 0x32c2b58a448197 0x2842065c0610e42)))) (q (q (q (w 0x18439080cb0ad6 0x85e2b589a88197 0x18639080610196 0x134c64e83db16a5) (w 0x1ce42dc89808197 0x1e7239cc3c306c6 0x2094408906f1cfe 0x3784447806f00d2)) (q (w 0x2ba44e182431d5e 0x276c16f81db14b2 0x292c4fc846d0e72 0x1c844988a3b1312) (w 0x41c44e14069961e 0x1dc67281d716de 0x24c42888069121a 0x2c3c2368721145e))) (q (q (w 0x20944378fa280d3 0xb7c0ed888f111a 0x23b447c910f0a22 0x39e42b98b0f1206) (w 0x1e0632480610712 0x2a942e385c31b4d 0x309c1228b6f16da 0x78416f8bcb0a22)) (q (w 0x26bc4dc89bf1236 0x26c43c0807719ca 0x19240348e790712 0x11b40308743161e) (w 0x150436580ca80d3 0xf41c7875303b6 0xd6477083291262 0x1bbc07f8e95163e))))) (q (q (q (q (w 0x32e17e87211476 0x99424786171f79 0x2cac3f6883d113a 0x90c757888f111a) (w 0x32a365c2df08da 0x270a065c721203a 0x102c6e746cb8d96 0x1dc4a88bcb0f9a)) (q (w 0x32c48681e10692 0x144436582fd0e1e 0x1845178a3b0f1a 0x1a4834841308da) (w 0x9146d340cb8e42 0x309c5e580e116da 0x280452989350a22 0x1dc3a185c70b86))) (q (q (w 0x261c1e8846d03c2 0x1dc0f089c706b6 0x2214519846d19ca 0x41a406587750ae6) (w 0x1a6030872100d2 0x115c065c8232201 0x378c2e385c30f8a 0x26f408c895702a6)) (q (w 0x39e41c4851113aa 0x24ac48380770c92 0x1845878573208a 0x29044f88721148a) (w 0x25ec0348a351452 0x1a63908069148a 0xf8440d87bd2095 0x35042e090d117f6)))) (q (q (q (w 0x46477f8475142a 0x27344da82df0486 0x23fc3248e790712 0x18458785731246) (w 0x283450387211422 0x282c50486fd13c2 0x1a450887a700d2 0x170477e40698e42)) (q (w 0x254469686790226 0x28b4590870f1c72 0x270c52c898915a2 0x183c2b6890d1f2a) (w 0x16c43908a3b148a 0x1a42b5806100d2 0x18639080690d2e 0x74449885b712a1))) (q (q (w 0x3d92034c98903b6 0x21cc33c88251626 0xf462e48e5f2036 0x34b433c85c12035) (w 0x1a5e38587371eca 0x9fc20e85951075 0xf444a8869707b6 0x2624377873700d2)) (q (w 0x144416f8a590e42 0x135416c40698e42 0x219c5da427f961e 0x24342e08eef03ae) (w 0x1ce44e18b7707b6 0x26a43e986812112 0x43940be89630b2a 0x24c452c870b1c86))))))) (q (q (q (q (q (q (w 0x1bbc03489db04fe 0x28444c48a2f00c2 0x19fa034c7211476 0x1d7444d83ed09ba) (w 0xe4c32f82b10ff2 0x3ef4767838f0746 0x2094451841d083e 0x292c377887310da)) (q (w 0x5f652c873705be 0xab46758bf71219 0x107c88490ef1386 0x22a441287ed083a) (w 0x1fec7738b7f15ee 0x17042e385c312a2 0x5f42fe8a711cbe 0x27e431086ef03b6))) (q (q (w 0xb7c28889891496 0x9fe3908a590e6e 0x397c4a881e72129 0x197c7de88a710de) (w 0x150c5d483cf1d66 0x1cdc3908a2f0a22 0xf4413f893087a3 0x28bc3a18ad314b2)) (q (w 0x29c4430427f8e42 0x27e40ed839f02fa 0x5f628887211496 0x29cc43f8cb30a9d) (w 0x1ff440183330b82 0x39c18988c71dce 0x79c619838f1736 0xb7c37382290dde)))) (q (q (q (w 0xbcc07d85bd0e6e 0xcce83e8e5e81cf 0x3b744e180e712a2 0x1c8451d89890a86) (w 0x944544905881cf 0x4a46198b9b0d06 0xf4607d873703ce 0x25440e882b71cbd)) (q (w 0x24c4073833107a2 0x26a45698a5902fa 0x192c288827f05b2 0x28bc03086210e86) (w 0x284451d89891496 0x9b2034c0690e42 0xb7c68f8fbd0c2e 0x30e451f80e78a22))) (q (q (w 0x39a0bec8a31846 0x39e4518c231872 0x17f427285c30519 0x19642888bef01ce) (w 0x1f1c61188a310e6 0x1d0c08c81530f86 0x2c4a13fc1e100ee 0xb7c07386971042)) (q (w 0x9fc4dd89c70a22 0x9fe0f080771362 0x2ed41c785951301 0x784410886d083e) (w 0x39c4bc8d48851b 0xd6c16f828d02fa 0x1a5a13fc07704fe 0x27fc0ed85fd1fd6))))) (q (q (q (q (w 0x2444476851105be 0x9fe16c8b0f04fe 0xa3639b86ef0775 0x2ddc1ed85c121a1) (w 0x16e485286812112 0xb7c4da828d0b56 0x25b447f8a151a92 0x1a4382854304fe)) (q (w 0x9fe03082d90826 0x28cc6a48a4d0519 0x9fc58089751206 0x1a4382854305b2) (w 0x10aa13fc41300c2 0x76c1cf841f15ca 0x1a42b9827e851b 0xade2b982d884ff))) (q (q (w 0x2a8413f43bb961e 0x3d443243d180d2 0x9445bf8b89116a 0xbf43088fa7069a) (w 0x10ae16c870506b6 0x5f408c87c302a5 0x1cac4c3417d938e 0x244403b817c89ab)) (q (w 0x1841ed842b142a 0x432c0be442ba196 0x1a5e50a891100ee 0x244416f807717ad) (w 0xbf41ad8a152196 0xb6426a842b0d2e 0x15cc3ba80610e0a 0x9fe034827f07a2)))) (q (q (q (w 0xf4613f90b300d1 0x39e44b08d4913bd 0x277c67b893e8857 0x29cc73285c10b92) (w 0x11a43df87bd14d6 0x378c3e6815308b2 0x10ac4d787010232 0x23e428881d700ee)) (q (w 0x274c4b089d7123a 0xb6473c89cd1392 0x1a41e883bb04fe 0xeee034857300c2) (w 0x2a9c4e88e79056d 0x184034827f0776 0x296213fc56b00d3 0x16c4377832315d6))) (q (q (w 0x52a15bc72105b2 0x1bbc742875909a2 0x9321ddc8410b62 0x54c5fb811718b6) (w 0x36c40f8b810f82 0x2dfc211841f054a 0x75419883bb071e 0x21044ed837105be)) (q (w 0x27e40348621056e 0x284448680771312 0x18416c8b0f1262 0x270a126c27f0e42) (w 0x254408481190ce2 0x207c3e08e9b02a6 0xf3416f81d5083e 0x2cec4c089db071e)))))) (q (q (q (q (q (w 0x2c3c03b8931049a 0x16c403082d9121a 0x9fc3908a1100d2 0x9fc13b80690ada) (w 0x3602126c72100d2 0x158450e42778a22 0xadc3908a4a856f 0x112c1778d22856f)) (q (w 0x36421ddccef185e 0xd7c6a843cd94d6 0x10ae16f8c8c87a3 0x75c2d083ad1771) (w 0x134611e86648897 0xa32332ce91144d 0x1684699428d85be 0xf8c0e481b28ce3))) (q (q (w 0x1a5e33086928367 0x3942688d370675 0x18e2365c2f301ba 0x2f521eac63b07aa) (w 0x87c36d46398bb6 0x7244664739843a 0x71c46b475383ba 0xd520e3c753127e)) (q (w 0x1af47ba405f80be 0x1e9e2e98fac8f03 0xb0a197c357065d 0x15a403048419c7e) (w 0x2186324872e80c3 0x1e1419782d900c1 0x1c842b5898880c3 0x38c7af8c0e865f)))) (q (q (q (w 0x24c42d887851082 0x24342f58a3b0402 0x1c841978061037e 0x1862d88fab0ad6) (w 0x1d0c80583570c09 0x38c31b8eb8865f 0x237450c89251e56 0x41d42ae899d1202)) (q (w 0x1e144c786ef0b62 0x25c2302c32f00c2 0x439450d46378aba 0x288458e86f7144a) (w 0x16c4377855d133a 0xa9c136478586be 0x2106114807718ca 0xcbc31b87850c09))) (q (q (w 0x3e6a030c56d00c2 0x1a7c3a8432f8d4a 0x16b460646058e9a 0x121e2ac84868c6f) (w 0x7e0a9801f029d 0x1c0412584751c69 0x353c00f879e8497 0x206c40f8a790f82)) (q (w 0x1d7439b878c8ab3 0xeac85e469f8eb6 0x48622481208d4b 0x3852224c597094d) (w 0x34f23a6c0d92052 0x2bbc194475b8a1a 0x1d76184838f074e 0x1daa3c2c1451e3d))))) (q (q (q (q (w 0xd1e36983470c5e 0xa145b8837f1935 0x18f4220843d0526 0x395c797429387f2) (w 0x1e7c16f8d4686ff 0x213e236884e8f1b 0x1532442cf830d21 0x231e53989ef1a8a)) (q (w 0x4fa4abc3c50879 0xa4421d49658192 0x26060ee8b5a92f7 0x55408480d90f41) (w 0x2a7c43147a182a6 0x1efc3de8b1914e6 0x25e24c7c0e32026 0x3fc19549e79d22))) (q (q (w 0x86410e86ed06ce 0x1c0c3ba8fd486cf 0x26342bb827e93ff 0x25c41b388af13ce) (w 0x212c47989890ace 0xd9e008800b002a 0x159e29786ef0e71 0x87c10d80111e0d)) (q (w 0x159e39b85668e73 0xd9a425c6f71d45 0x1c344c843678e42 0x29342b38990949b) (w 0x1c342b34a4d931a 0x13dc27e855a8acf 0x3cba2adc1bd0e1a 0x11b42414aa1a07a)))) (q (q (q (w 0x279c04b8958954f 0x150c526841306ce 0x30c08b80ea93cf 0x2ed40c1837d154a) (w 0x21b420f815502a6 0xb7c07388210f86 0x279c4b8884700ee 0x259c008800b002a)) (q (w 0x30e209836703c2 0x2c1bec72113f5 0x25824f3c011002a 0x279a526c0c319f6) (w 0x30c4b08a4d06be 0x2b46234854c949b 0x2c00a8a4d10e9 0x3c243214a4d8022))) (q (q (w 0x144410f821b0e0a 0x87c38c89fa843f 0x227c5fe897d0cc6 0x14ac233846d08d2) (w 0x15345df8a6b0d46 0x2c00a8c470a9e 0x1c044c189670022 0x13dc6374967949a)) (q (w 0x119c24284eb17da 0xb2c170821f1162 0x9fc4c686610d36 0x122c008800b002a) (w 0x228c61185430a22 0x1c04581898910aa 0x3abc43b44eb949a 0x542fe81bf09d6)))))))) (q (q (q (q (q (q (w 0x222c28880110016 0x2934539886710aa 0x29ac44f821e89d7 0x198458186191312) (w 0x11644be824d131a 0x1a8c35a846708da 0x13ac2a7854d12ce 0x25e452687010916)) (q (w 0x1c8413f8988843f 0x13ae1d689ea84ff 0x87c08c857311e5 0x3a8c4fd421f949a) (w 0x1c0413f898d043e 0x122c008800b002a 0x2c0c423421f949a 0x540058a4d0df6))) (q (q (w 0x15844c444f78022 0x5410f887109ee 0x1ce210fc0110016 0xe3c4be843d0e5a) (w 0x245c4f98d8703d6 0x22742d08a7f1656 0x1cc43488a9b113e 0xffc3b788190cf2)) (q (w 0x264449c87030efa 0x122c2b089710b92 0x170406189610a22 0x211c33086e3043e) (w 0x2634008800b002a 0x293437d8ea28187 0x2c00a80c313f6 0x25c2061c98d0022)))) (q (q (q (w 0x30c4c8856704fe 0x20b422d40c38916 0x9fe2cb8e20843f 0x2c6453586330f71) (w 0x25b227bc22f0dce 0x30e4f380c30ade 0x159e0f082df1b8d 0x18ce3fe90151005)) (q (w 0xdf4061856b12e9 0x30e00880150016 0x86410e83631dc1 0x245e0ee8da0843b) (w 0x258679b83a51f7d 0x259e17983a11b15 0x36fa4b6c6670e8d 0x1dea378c2fd0de2))) (q (q (w 0xbdc17a8f9700ca 0x8a425a8ba704d2 0xbf45e88eb68ef7 0x10f458b844292f3) (w 0x260e2b0837c92fb 0xd7c7d686d3069d 0x10f21a7c70307f2 0x279e3b7844119fa)) (q (w 0x1a6a526c08d031d 0x2bf2572c51705c2 0x165c16982db0b8e 0x415c287869b0bfa) (w 0x3f6a169c1df0a2e 0x1b9c5db83ab045a 0x168470a854085b7 0x2662287c6f30b2a))))) (q (q (q (q (w 0x12dc85287210ade 0x2ba606184ab0962 0x75c6b78de51ff9 0x1d340eb90ae95d7) (w 0x3e3c1d8474d9c2a 0x39c5c58605044a 0x29fc68e8c391146 0x198428887bf0f86)) (q (w 0x35bc65189428763 0x54c45881e10396 0x16fc0bd83b117ca 0x1c9c396874d073a) (w 0x211c126885b0a1e 0x114c43a8e230232 0xc24245844f1062 0x15cc44b80770dda))) (q (q (w 0x3744574844d08a2 0x12c42b58f331306 0x1c1406184b70956 0x38547288eea873b) (w 0xbf41ad86ed1ffa 0x2ed430a85408763 0x5ec3a1850f0b7e 0xec4126885b03ae)) (q (w 0x1dc376848b073a 0x11342288573112e 0x3ccc4c18dd115d2 0x12dc25584b10ad6) (w 0x3454575439d8186 0x21b442d850f176a 0x219443a8c2302ae 0x21dc2368ce50926)))) (q (q (q (w 0x15ac7998511073a 0x11342b9889700ee 0x12c44c18dd108a2 0x2ba406184b70956) (w 0x188c3ee41578e2e 0x366c6328bed0d22 0x20dc44f8077141e 0x3c5444b87bf0fca)) (q (w 0x374441880d901f6 0x15ac79985111306 0x30c25b84ab0962 0x55c457822915d2) (w 0x11a42368fe6873b 0x3e3c5f686910ff2 0x1dc3f28837113e 0x15cc2ca88971a3a))) (q (q (w 0xe647fe839d0a82 0x20c44f583ad0756 0x37443758451089a 0x15ac79985111306) (w 0x30c25b84ab0962 0x55c457822915d2 0x12c42558db30cc2 0x216a0abc0c3096e)) (q (w 0x260c6e88157049a 0x30c25b84ab0962 0x55e1be8ae90916 0xdf635386b10aa1) (w 0xe760a9856502a9 0x39521d8c73d1f09 0x30f4118444d8de6 0x1e443ce87d90fbe)))))) (q (q (q (q (q (w 0x1240138119021a 0x2fdc136815502a6 0x22aa013c2df00ee 0x16c65842318a56) (w 0x113e17e8357173a 0x114e092812d10e1 0x1e52258c0ff1cb5 0x3d3407544b781ba)) (q (w 0x143e19889b11122 0xde630789d906f1 0x181219fc07b067d 0x18122b2c81d14fe) (w 0xe9c0ea85bf969e 0x3cc478c89c68c2b 0x2d6a3a6c7090636 0x8a4342479583c6))) (q (q (w 0x168449a468581ba 0x346471489df0782 0x2894519806914b6 0x294c51f85610ad6) (w 0x28541c782211402 0x277a3ecca590ade 0x1eec0f081d71f9e 0x1f664888a590fb2)) (q (w 0x2552418cc551ca5 0x42486b814d1522 0x322c3de814c908f 0x28944aa8ed30226) (w 0x1b8c398896a90b7 0x1a43098a5b0db6 0x216c1fb89df147e 0xf6c42383510476)))) (q (q (q (w 0x219449a861103ae 0x2bfc06c81050a72 0xbf41ad88b50652 0x11b43a68ce5138e) (w 0x15ac51986eb0c42 0x285403b8561144a 0x168471445398ade 0x28cc51f806914b6)) (q (w 0x8840828935142a 0x1584512856b0ade 0x332c73e89de8e9b 0xce41368d1507b6) (w 0x29e461c88730b2a 0x1ef43e187c70a82 0x1c046f1815308aa 0xbfc17e89c70232))) (q (q (w 0x264419482f10db2 0x277a423c51100ee 0x211c1b2835b02fa 0x15ac51986eb0442) (w 0x285403b8561144a 0x5f6488874d0ade 0x1aaa3a6cdf904d9 0x17fa355c5c708d2)) (q (w 0x142628488478b3a 0xb148518cb7183d 0x1b5c17f81631cfa 0x321408283290e4e) (w 0x277c49a88eb06ca 0x5f40f081d703be 0x28cc2b786eb1322 0x14e47988a490ad6))))) (q (q (q (w 0x72c370417d9222 0x3b4c51985110226 0x28cc512817d12aa 0x15bc2b58561142a) (w 0x183c60c417d9222 0x1f640be45398486 0x5f652c89ad0ae6 0xe618480390471)) (q (w 0x31723ecc1d518f1 0x198468e485b8486 0x21c61798c5690cb 0x1a443ace9114b5) (w 0x28942b589df147e 0x2d243bc56f0ac2 0x13c60fe80bf09e2 0x13c447581df1c51))) (w 0x8842d685bb001a 0x16542b78a151222 0x457c0310522 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1261025489527685125),(19,402940847483297006673344726270181999116313),(22,7674638256168252850309),(23,846777897163235461),(27,7674732831760427630725),(28,11074183221),(44,67102725648525156399890567),(47,74356280566225577106915463),(48,139103321989303),(52,139103254937687),(57,9150485859658302169097),(65,109961364504713),(66,12886352016),(75,99512312578073),(81,609136323133382041685091147919),(84,113260906021007),(97,163),(98,292182261426435133267654123539),(99,124824616366432827151122451),(101,71115847932763770206471923401461334045),(102,9408961004756541432034),(105,100067639189659),(107,9408979022453853921468),(111,6247244631740855145399419461148678),(115,15680187379546696720392),(116,1033125766064871882756),(117,19949194611137382822494212),(118,67103500276667713489936531),(123,66497856775238581711151237),(124,55617266207344130883035289),(144,56826890376897407092906645875910033412),(145,9150301217023463555192),(156,74357461301979076927676551),(160,51509734987502575441508606129532452868),(165,614092011044941609280845578388),(171,9798992004),(175,77078245444448234050519202),(177,9187550532977523703905),(179,10404391531424638009371),(190,139649050673204),(191,11806335077677747380245),(198,32946955232168386186657838),(210,67405731857672160349945996),(211,62870636590030026458628232),(213,8486033757492134617136),(215,552184127567573824471785635976),(217,26296534901072136656592904),(219,67103020661321796974485639),(227,864777999537676313),(258,631417429234187251788138356884),(263,11400619292548458135574),(264,548888),(265,222108194734179),(266,213861857525859),(267,123707138703412),(270,106115020120217),(271,1837510434241421316),(280,8376944686985552994818397932314679),(282,12081004709),(283,11544076420),(284,12080947332),(293,463918594066161671),(294,16980181079),(299,76473081297118850762317849),(300,126455515504774),(305,11806479192864883712025),(313,32038858770779428822024222),(315,202317320953929),(317,287224154224264197874370420756),(319,14020088509751603503195),(320,1098981675722277045),(321,29319919527907518755242016),(322,102266259734690),(324,96725429056282854917668884),(325,1400676115739500597),(326,3726679187790869446685),(327,126034501461787381667758092),(329,5192928278383315430080793556566176),(335,486445391383289909),(336,9445800431014116835488),(347,876630),(348,62871226944392128122421384),(353,16644472884),(358,1819512527936503857),(361,500954132675004582061552914770427904204817),(364,1139537711398584407),(365,14020912673430744506413),(374,1071984270166769830),(375,1148557009912176828),(387,631425893780982409545748070559),(392,1387141674136010772),(397,16712130646),(402,846777897163456660),(407,1711436585126035507),(409,3579060207452061884447),(410,1396149973036613654),(414,9187442420738211446838),(415,62871558931741709610090631),(419,633902378211962683342391238823),(420,3800466176181677580313),(421,855785096552431766),(423,77380661416332225011966102),(425,2892073),(435,12886237208),(438,1116998273120780341),(441,130868618288730361081012232),(444,886461786547796974848522444832),(446,1540298698364862486),(447,292187098531855315663392735270),(448,9298023808193998979227),(450,12986944728737324982289),(451,29319845655344686706098184),(452,1153058409375260853),(456,14905446628856040955950),(462,5679245544697083730338796531679238),(472,9408947497255791452338),(474,77378373727300121617735825),(477,633902378470289132129839653026),(478,77380440041896940131590327),(482,869298643609600157),(486,1878064823469383716),(488,75264708938390276567982230),(489,864795044384989340),(490,74357719601440902302056622),(491,9298023808193663434908),(492,1135011022027219100),(502,1139547059999326328),(503,9224241334949502181530),(513,16913375373),(514,1148522919883980959),(519,10367565622014466637846),(520,5152341179578412069757485218709652),(523,11474726029915203174432),(529,22065294554938932547756052),(531,232759023736076107085114449942),(533,35667370448773167937273921),(535,1153061709319733421),(547,1540295950055694403),(548,1010196854899879905402200621122),(549,309521886338924840859684020249),(550,990912327699570836),(551,1148524020133961863),(552,950348591616016516),(553,7896030706402270937174),(557,1459208065542299652),(558,1459221259950268420),(562,130305551278227),(571,14942322109752514502662),(573,9150553421901131186296),(574,8523301086194899755143),(576,1603350193733673013),(577,29319661187924843016134681),(578,963883583378350214),(579,1035937878813892742),(580,1035945575865442438),(588,16644907207),(595,15053020595190753755202),(597,923326993851793540),(599,37782953658532082238308398),(600,846777897163571353),(602,1387164214124494868),(603,118779396986059571631013892),(604,17614096554156082120614521895129235460),(605,65894242622850078675615876),(614,9445872513900345000145),(616,262463237744594294381683556356),(617,40877614983828106289944744062851145801),(618,1157564209166721181),(619,3579060203604106534937),(623,202317387915335),(624,202316515500080),(625,202317387915312),(629,68726255165469),(632,62569032400989367489888392),(635,15385071001762416197637),(644,12987070831176427577376),(647,6287762397439232959580875475959812),(666,9150454357554480742416),(668,35062833729470457977372708),(678,1540282755446259734),(681,28412966809682178847457300),(682,11363757363134139375652),(683,19647258394216945212899348),(684,67963292230160395023430589995425120262),(685,631416523351564853400065794198),(690,1445724207111176252),(691,3578961104068319281160),(698,1589810802783887382),(706,35062833729470459655233572),(707,126035128804232467466305562),(723,307041169708493860410606764060),(727,1107986675685154966),(731,77380661434351569243201693),(735,4612172457769041362976),(744,262472306053458110236139733022),(750,1603350193733673028),(752,1134970883141083203),(755,100615985537171),(763,30528955852337956302037014),(765,3657725123997295453804159946385163409892196360),(770,1711436585126035516),(776,1121500773102297223),(777,1884387),(778,4612172457769041109017),(789,13208400242012120989751),(793,1391668916484759605),(794,19647332212727234408218646),(795,140202430685341),(796,633902377437019262421562548381),(798,77380661335251488196714671),(800,14021128846212858257453),(806,4237626170582651432904893260144566382616428548),(807,45639901498305302726123528),(809,28412966787176825497002004),(810,15237542093418975084594),(811,1333121019401314312),(812,106397573627091220791820296),(813,9076653869361651925031),(814,1477224663142137881),(818,1008875042450710581),(821,13134644785966536564809),(823,307042076661112988414421516332),(824,37782658542149351095140381),(825,16913375404),(826,15906472108),(827,1148554809747972277),(831,1648378493358686254),(834,35062575402969442182963219),(836,131407076245678),(837,139654017433774),(838,3579091728798947942420),(843,1657393389731881008),(846,1396180210076278806),(847,626472622282292606750177099964),(850,11363757363133736697901),(853,240186664672854735527751106568),(861,103669890568996971143118898),(864,124809335308436),(869,540419908648873741938555603450339256377365),(880,29319919473868719394070550),(888,9408979012556504359093),(890,9408965499556786856047),(899,1010265462141159845005571407904),(906,77380661164111953040498845),(910,240188780588128432159266676761),(911,767599900499239686596781842456),(912,121),(913,8120999991),(914,15089828501747556081668),(924,9076843046386605293731),(925,136354542321736),(928,9003002015350762578068),(932,14020088509751603200059),(934,1771049578256566239240),(937,711647910324084761),(938,202326044966977),(941,1657385142790660173),(942,604170356437490926630367404093),(943,12618009843414641926166),(946,77682892848727232232439986),(951,1153061708313116862),(952,1351821),(957,6247715050468232195055771151704084),(960,1103486374659940518),(962,16711360598),(966,61146455422690468036405137889680211972),(968,1751936540138848260),(969,67102393472023290916814995),(970,1441205211435073553),(971,7379409246058533036055),(972,8191210140627843006487),(973,1751958533056086060),(974,1823994134176776196),(975,1842008532686258180),(976,46527969929404910373848955150009573384),(977,10920927395334150471705),(978,9224480056518695641235),(979,77380661420837475651690679),(980,3800452665382795665430),(981,176478864670768),(982,4543769842966944693432111093366920),(983,3350797),(984,3514641),(985,3547409),(986,1769972931565568044),(987,12618104422856248451091),(988,11363649242107861958661),(989,17047691360),(992,3449113),(994,3514649),(995,3547417),(997,3318043),(998,24181209932196912868540424),(999,3547421),(1000,3383583),(1001,9445881522746383933623),(1003,3318049),(1004,2398315440155648008200),(1006,732892543554561939917777207302),(1008,2150158273491089243907087965470759),(1011,14056905428455328612372),(1012,113260906135695),(1014,3547433),(1015,14352044320389790793794),(1016,14499618272979467206722),(1017,1783483730447679532),(1018,14794766178158820032578),(1019,1819512527466643500),(1020,1842030525603495980),(1021,14942340130748496445506),(1023,126035128903311657187844116),(1024,3121461),(1027,2693440828436576935956),(1028,10957897438628055236630),(1032,3547447),(1033,32038895686789422668677150),(1034,14462535618802949144606),(1036,9408965514402811355326),(1042,3547457),(1043,3252549),(1045,3252551),(1047,3318087),(1048,4949437837245087951556016325451924),(1049,1013429776952729733),(1052,1661872247864344584),(1053,1445708812874547232),(1054,3514697),(1056,10920927395334150545433),(1057,126035018231867610875183154),(1058,29319845686888028522807328),(1059,12987070831176628936736),(1060,12618104422856517148694),(1061,8389599335),(1063,31133418946813199529541654),(1065,3449175),(1067,3514711),(1069,11437512807084491972630),(1072,77380440041904638726308024),(1073,12618036865013211799574),(1074,1878069770868981796),(1079,3514721),(1080,287228385944257203841720852500),(1082,1144052850595733557),(1083,139654688407605),(1085,11990861078954968186946),(1086,15532901667780881588322),(1087,3481957),(1090,7464194160325460987491691713216556),(1092,35667370448773167937093670),(1093,3481959),(1096,1396163717401862163),(1099,684627416702812184),(1105,3481969),(1106,5111771392894879038909064716451988),(1109,1022576255735541137062188507191),(1110,1008886589873487968),(1111,23204115236246984381837959814002914456325524856929),(1113,309520072655065530336719372324),(1114,1121499673590669445),(1115,1747438441694011396),(1117,62870046267194771252543621),(1118,69822587354720235020370070),(1123,8377269068686499480202566817071126),(1127,14020088509751603191861),(1128,77078355922229802355146912),(1132,1603340847750348853),(1136,77378373727266028099174416),(1138,1441220604597878829),(1144,8301958157414907936913),(1149,626464157218677831915835392145),(1150,1878056574514593845),(1157,12987070831177568067609),(1162,9445872510600199495884),(1163,1261043631469527057),(1168,419247152002633912475140212974032112369668),(1175,255944016192933682284735817875106930245337399871873046),(1179,1130537661654139028),(1185,711649014467035166),(1191,13208422764408774385702),(1195,633883637795502612615481524381),(1197,12617964804669589348377),(1198,232759023736076107084845989908),(1199,9445872512247319167157),(1200,1000352270420319868178714255392),(1201,77380661434360918045065336),(1202,7895918115861831000198),(1203,309520675531379683284700364822),(1204,9002839869819446263945),(1206,14020088513050675216461),(1207,163284859355184),(1209,2515281262251981717995589676318748),(1211,6789217068525882196125),(1212,75262753538481367301767316),(1213,77378373754336014710972581),(1214,77378373745327715944538272),(1215,3579082721602243395592),(1216,1441187618913198097),(1218,1585320401457348681),(1219,139100570427549),(1221,14942159953224739758086),(1223,255041944922882352690147565590),(1228,1117012568181407864),(1235,15237447501881062907935),(1240,1491011),(1241,8389599319),(1248,15237474527328594223135),(1253,7268841412844082880644),(1265,9150409303414520447096),(1267,5192928283823149576956596672807072),(1269,68726255222837),(1271,15237506057473788264470),(1273,1711436586065633340),(1274,1441205211435089937),(1275,1148541615004549255),(1277,1116972980930379896),(1278,66498668612138854335643805),(1279,9408979025202230313134),(1281,9445872513900345000140),(1295,98538375230493961570803760),(1302,1148557008301383839),(1308,15436406927),(1313,69521425837985653746557078),(1318,56825896815999337094086801),(1320,631418941572030871144412455062),(1322,53803323994527478711566364),(1326,12618036868861838114889),(1327,626473226892776309469433274421),(1328,2892057),(1329,828761848849604741),(1330,711652309847171095),(1331,6383316631413488566420),(1332,1148524020670759074),(1333,3416421),(1334,3023205),(1335,554659404659050867546205044872),(1336,1585320400316006429),(1337,3383639),(1338,2810185),(1339,1481735960290443286),(1340,3383607),(1341,18740379517029239962648584),(1342,292172589650934328110566522900),(1343,3416445),(1344,3121505),(1345,309521886338974382107604516944),(1346,309521886338974382107604516896),(1347,15638249545),(1348,1071984270166614182),(1349,544759509646406076895413289100),(1350,35666780058348179494699027),(1351,1540282755446104086),(1353,1148557009912430812),(1354,1153061709319864540),(1355,56826191963905616159858828),(1356,3121521),(1357,37783433390989184003178576),(1358,93091568025196665124397081),(1359,11363568183911840456729),(1360,33249039036551113044525088),(1361,12618009843414641926169),(1362,436889299250749445),(1363,31133418915280305019854873),(1364,1589788262325731348),(1365,869299742987010207),(1366,13208400242012121243718),(1367,136901277843508),(1368,98964100153396),(1369,105561169920064),(1370,136349710483528),(1371,10268639304),(1372,136899398795288),(1373,8053653528),(1374,2892061),(1375,9408979022452780179644),(1376,9150310206077084893214),(1377,4612208486566060204064),(1378,1157565308677881920),(1379,141303955292224),(1380,13540387581146570522690),(1381,9408979025203170083004),(1382,1148557007965921461),(1383,66499000599473590939918484),(1384,12617996332616364138518),(1385,141295566651456),(1386,2393579378500882581724951430348822),(1387,89471357796394751366332422),(1388,24181209932196912868524040),(1389,9408668240540568117398),(1390,292183169190877664491052728342),(1391,292183169190877664491053039648),(1392,29319845686888028388589600),(1393,3579091728801162821664),(1394,202317388062737),(1395,631405037375556232685008658455),(1398,3121511),(1399,84122639171612),(1400,1112492474403037332),(1401,162730137034769),(1402,9408979023553500029150),(1403,61151627840759842286550525659614412832),(1404,196270073970736),(1405,1855536379099480096),(1406,262470492037476332793191841836),(1407,1098981675520925843),(1408,136904230830152),(1409,8121139301),(1410,114861087508179586625601596),(1411,77380661164109754017243289),(1412,9408695262688423854230),(1413,9408852893621573304462),(1414,77075810226508334890238102),(1415,140754468380829),(1418,29319661219429147404869652),(1419,105015844151461),(1420,3416373),(1421,10367592619970448998420),(1424,1148522920622260386),(1425,3726535069854014373908),(1426,1098999268512260244),(1427,1148557009912398008),(1428,1387164214594297909),(1429,3383655),(1431,950360688727212182),(1432,3984933620767533695008),(1433,140204712927420),(1434,5608368697541545656344),(1435,74357461157846294518292615),(1436,292184982321253572616745435158),(1438,37783433305389451108917273),(1439,309520072655074539185241554980),(1440,1157562007794753622),(1441,436896997509947417),(1442,1878069772278341724),(1443,11843332145867213127700),(1444,175926223011872),(1445,106389051217826614903808017),(1446,228702781145120),(1448,1121498015665127448),(1450,633902377326298265033976938658),(1451,2531625),(1452,13577366643733887983633),(1455,940927521757207826883313836068),(1456,2629929),(1457,3657466509065925752195006043365936717879115780),(1459,711652310518341665),(1460,3449161),(1461,29319919527915765965029384),(1462,29319845686892427106058248),(1463,29319919473868721944264712),(1464,1148555905367113890),(1465,309521886338974364513270726688),(1466,11437512784544503603238),(1467,9445881522749001547998),(1468,109961364504585),(1469,57429880105957135337283726),(1470,6247616059698611166873592529346613),(1471,1139514621721690274),(1472,3449129),(1473,3023145),(1474,202863116861476),(1475,1098993770953867357),(1477,1711436586065633372),(1478,15385147574505182036028),(1479,13023964333070359429180),(1480,309521886338924839761984585760),(1481,1144051206965428248),(1482,11363716799950899028004),(1483,940942028867043206284452528164),(1484,1121496924677243028),(1485,1139514621251829917),(1486,1148524020133961878),(1487,75566866777478066511241399),(1488,1873550777609060384),(1489,3121495),(1490,2810167),(1491,1333121018596032550),(1492,1148557005348405405),(1493,616568495512473054213994610712),(1494,6937188265686194419643231341428758),(1495,309520072655047512638869700640),(1496,9408965508355497320607),(1497,59155696721749650530451875383156154404),(1498,1585320401322975264),(1499,1711436586065240109),(1500,309521886338924840862301519904),(1501,1544788004811014176),(1502,3579060201952221798408),(1503,8052963399303364416785811996065796),(1504,28412966863738020437475350),(1505,28412966809694825110355993),(1506,31133418946815949248544841),(1507,3578997150459067924488),(1508,2951807853052454813704),(1509,3578997151559720419336),(1510,53199193175658590463164552),(1511,1445673074249875464),(1512,869298644079460514),(1513,180876911181872),(1514,633902377326338797979305238685),(1516,1585320401456799761),(1517,1153058410315186360),(1518,1787965337157812228),(1519,19647258394216945212899336),(1520,77077212197062438848536726),(1521,109959552278600),(1522,1261061223655587857),(1523,12101528030948740333593),(1524,2629913),(1525,9002857885867559002276),(1526,1477234008990990344),(1527,1477234008990990361),(1528,66497856896837421320347788),(1529,3547445),(1530,29319845686892426971840520),(1531,1333105625097617433),(1532,14020088509751603462227),(1533,15237433991081509568534),(1534,14610298737421724516418),(1535,202863116861448),(1536,851279847053607069),(1537,7084401004151520624668),(1538,3023201),(1539,194071050715184),(1540,3984933619668022067232),(1541,141303955292260),(1544,2531609),(1545,1391629878721413128),(1546,10330505459994743455761),(1547,1333121019401379878),(1548,35062833720461608985346084),(1549,10330415389651463372805),(1550,122407650373614628820762655),(1552,9002839869819446468756),(1553,3481929),(1555,3578997151559720312852),(1556,109960827248721),(1557,1008928926440464542),(1558,13208400242012121096262),(1559,1121499673590669476),(1560,1265547233580154912),(1561,9335178504568707457172),(1562,1121500773102297238),(1563,864776896871931929),(1564,3481897),(1565,2433305),(1567,77380587498732847067537556),(1568,29319919505397767626555414),(1569,633883637795502616463772221585),(1570,19647332181193240051105812),(1571,484618917385822984173483014387267425976324),(1572,11437373174605322436639),(1573,9445881522749001547966),(1574,633902376256405123706014400657),(1575,819741999438700567),(1576,16912425077),(1577,9408771818932743168154),(1578,963857191877664901),(1580,18135842811238431282331656),(1583,66497856833787026402869393),(1584,17047691336),(1585,1157562006385377334),(1586,1333121018595950600),(1587,15237542059880044871702),(1588,12618104419006816870422),(1589,8117414157133750182035),(1590,631419243840446821342454792354),(1591,7674638256168252850185),(1592,62870636653085369849487502),(1593,633902378211782513518773010576),(1594,77380070868302694383354000),(1595,17047691350),(1597,98530332314965985953374214),(1598,846808417636857832456608858151),(1599,77380661420849020926410911),(1600,309521886412770368900701847590),(1601,33249260460539738727956502),(1603,846777897163325477),(1604,5030641753271088278678013163389048),(1605,15237474527328594370598),(1607,633902074024950215651344236560),(1608,35062907538965853551067172),(1609,633883637574137181230851162269),(1611,609136019573626447386241278105),(1612,9076870067985173766183),(1615,59378527404049),(1616,633899656173292975843179880608),(1617,77378373727310567179542673),(1618,163284725137456),(1619,9445881518349948297423),(1620,5192923331761572776900815809593502),(1621,869283245211238428),(1622,633883637721715641268445642897),(1623,77075699505508196780597405),(1624,9408708773487305965734),(1626,869299743725125656),(1627,9076843046387410083975),(1628,37783433390988083417710640),(1629,9445881518900173889726),(1630,77380661366797577248817318),(1631,1477288985042165768),(1632,180324806459409),(1633,1022418282630906004),(1634,1067447680156934276),(1635,8523224525002509566087),(1636,12618577314011262107670),(1638,108203214782563296289038374),(1639,13134604257418381795333),(1640,9076874545743393079471),(1641,77380661434325732129390767),(1642,9076626847213997645974),(1643,35667370426254067268714534),(1644,8523251547150365376687),(1645,9408965512751395758175),(1646,77378373727311667563593878),(1647,1333121018596032520),(1648,77075810226509984157679766),(1649,66497856797758229383905413),(1650,463918595073040409),(1651,105564995960997),(1652,83572547788824),(1653,1148518522441425049),(1654,77077544328550300773507217),(1655,633902378470018916152197423266),(1656,138548129792049),(1657,6494006103054195196039),(1658,109960827043889),(1660,8744747577974843482260),(1663,1139516821281816738),(1664,767600205018338591858888204310),(1665,12618104419006816657427),(1666,8818548029330207408160),(1667,9298059818841827450941),(1668,486442088486084625),(1669,40877493286893093070546677368456577159),(1670,633902378211913112409670434975),(1671,12618036865012607426579),(1672,950363987329343654),(1673,57430876234641815261855886),(1674,12986944727637813633049),(1675,9002857885867424759941),(1676,309517050082244044739341418528),(1677,66497856883338167377436820),(1678,15385147566807594008612),(1679,1477234008990973960),(1680,9445881522747390484639),(1682,1153061699789250623),(1683,15906611365),(1684,11437512783995016241190),(1685,262474420603587145679784525828),(1687,202326179414064),(1688,9408978994412750373017),(1689,37782658542159797328248864),(1690,869296994543485073),(1691,14647012062339038109700),(1692,15053020599039849799746),(1693,11879620740),(1695,1261025489796145157),(1696,631425893781112969950113751062),(1697,77380661420849021798703263),(1700,9408979025199076122786),(1701,3023129),(1702,7121262956098378498064),(1705,139654017458350),(1706,106115690315806),(1707,9002880406064719110308),(1708,15906611372),(1709,8117414157133615865989),(1710,2081016),(1711,4827787959666002072814074915397640),(1712,1265571975679049776),(1713,3726535066004113006600),(1714,67102393472023290447011975),(1715,725166955476254736),(1716,1612345298024710199),(1717,77380661434362020106969276),(1718,1153060609606557853),(1719,981897982156210240),(1720,604181237470888784485688778900),(1721,136353871233096),(1722,11437512798288398925831),(1723,139652608147660),(1724,2804229396311583113222),(1725,287231407963658335234835030038),(1726,11437445232199360462895),(1727,1585320401323008032),(1728,24696938576),(1729,108211479504872670568833097),(1730,1261048029985841174),(1732,1711436585663029340),(1733,292173496603584993957834391574),(1734,14020088509750529458235),(1735,14020088509750529450013),(1736,1603345246199783460),(1737,93696104699460627078701094),(1738,940931148534666665823371108384),(1739,14020088509750529499195),(1740,126035128903320456032649284),(1741,10330568534580795744276),(1742,9408965514403885097150),(1743,13134604257418516668484),(1745,9445881522748330090677),(1746,1139516820879220900),(1747,1382790498151249048521751127997607798269591556),(1748,604182445769487560017512808544),(1750,1098999269787467924),(1751,55616491349509745386070151),(1752,1477224663142154265),(1754,12101501004952929615880),(1755,67132261031769992436841700808414363654),(1756,108312969494662),(1757,1261048029985841172),(1758,11806479192865621934111),(1760,1333121018260299781),(1761,9297974246605583335548),(1762,154484605239304),(1764,65893578449967793822720146),(1765,93696104699460626340372505),(1766,136902083346496),(1768,981902380337037398),(1769,29319919473868721810046984),(1770,8264573720276410548248),(1771,9408947493957323702462),(1772,1108007568553853078),(1773,9002961468658854166676),(1774,77075773324009688406343782),(1775,1932097572630560800),(1777,24181209923189713613799432),(1778,106115154485405),(1779,1333122118241779720),(1780,1932061834005889032),(1781,9445602261634254364733),(1782,1130537659439448245),(1783,66497709295870380772401300),(1784,1117015866313211991),(1785,2941239),(1786,14905446623357811671084),(1787,693269394247027544480156811270),(1788,1337586683192983560),(1789,1771058585455820980232),(1790,136901412257846),(1791,111234678907652679548665902),(1792,1657393389127729200),(1793,12618104422856248205331),(1794,77078245480477032680317118),(1795,990898033041580185),(1796,9261364504478491115668),(1797,1265564827913945120),(1798,557121078272726585324201902213),(1799,743153318653796369),(1800,9445881518900173586555),(1801,17614238568165740544017971682778382365),(1803,7121271974300132548756),(1804,633885753526367406501044404240),(1805,13503516604398674755623),(1806,604171565363310545109981020308),(1807,13208945181965079560262),(1809,74357498236005667501949062),(1810,31132238211059700178616342),(1811,77380661420849021262217422),(1813,66498484090639526938181777),(1814,7895918079571503816727),(1815,12986944721041146249247),(1816,14020088513050138124341),(1817,309521886338974382107604000793),(1819,1035950524204638342),(1820,77380661434355418943291554),(1821,13221855397),(1822,9002898418264071094420),(1823,136901278040116),(1824,12618126954048994861078),(1826,57430433512784046031290513),(1827,1657384043010195473),(1828,13208400238163494821961),(1829,1661881594988331040),(1830,4058720595962860273696),(1831,20771581045703950444968154482511970326),(1833,9002839869819446263940),(1836,8121122903),(1838,9445854496202495418552),(1839,12986944724889504325663),(1840,55616491367525793297211525),(1841,52896666541324006669254792),(1843,62870636553997930703454343),(1844,74357424264358697190703278),(1845,140204712665245),(1846,3813588059840100953665745196412329075820142596),(1847,5192928284428424143503154749046957),(1848,33249260510085932839911446),(1849,633883637721724649017456173201),(1850,16712016102),(1851,1148557009912316094),(1853,15385327720139007500380),(1854,477902286077402023408285507729),(1855,1396163716931960851),(1856,126455716831366),(1857,1855527031841275912),(1859,13134604257418516668452),(1860,292183169190877666690411528214),(1861,37783285731457754636484630),(1862,37783211944473762277589024),(1863,1648378493358686247),(1864,68726255263797),(1865,12986944727638283100185),(1867,84628017354219986402648089),(1868,10330613566177009647636),(1870,1585320401456848913),(1871,292183169117068167445876023318),(1872,29319845718422571293335581),(1873,8389599350),(1874,9445881518899099820187),(1875,4462669916623847844076646281920645),(1876,9408663735840623763606),(1877,9445881514501254799550),(1878,1153060608667033757),(1879,13208332683068834390071),(1880,9445881514501254660255),(1881,1139548160517439645),(1882,2924853),(1883,9187347846801680384148),(1885,1148557009173881015),(1886,77379554490089513994952861),(1887,29319919473868721944264729),(1888,35062907538964753838374980),(1889,9408970018003512787175),(1890,77380661420850670529659086),(1891,11363757332347545362452),(1892,1139548157295960173),(1893,77077323026172059369865375),(1894,9408852908469007302810),(1896,7379161553578062700611),(1897,1144031963700273247),(1898,9408884439712303276198),(1899,1585389670891126816),(1900,12986944727638752878617),(1901,8121000023),(1902,136353804632183),(1903,9408708772936409096342),(1904,828761849185206425),(1905,15237474527328594370615),(1906,9408663734191356371094),(1907,9408965504507206557855),(1908,7379400259751677501512),(1909,1121496924677243037),(1910,981897982155882520),(1911,15237433991081979469849),(1912,633901773896676362166604251298),(1913,13134604253569890197509),(1914,73751264213560905472090245),(1915,17614238560735380151456110419145769004),(1916,16040902799),(1917,633902378470284662617622954104),(1920,14020088509751603241019),(1921,2150158273491163044391430960373764),(1922,6493907013966452818001),(1925,9076653871010986516646),(1926,1941645),(1927,10957897434779428896790),(1928,202315508604967),(1929,9408965512753745240223),(1930,1878060425019826196),(1931,10330469432297236119560),(1932,463918595274367001),(1933,1585320401457225760),(1934,136347495612440),(1935,16710811672),(1936,8053768216),(1937,9150292209824074612856),(1938,2150098842092411620113823582699524),(1939,86441664369572614550757395),(1940,108203214751035349178564615),(1941,117653515968549),(1942,1148557009912447198),(1943,1657385142522028080),(1945,1008926177124515936),(1946,262470492037476332790507159556),(1947,122113314174702019414515744),(1948,12101501009351378804804),(1949,1072180899965941582507935055894),(1950,16644243480),(1951,9408852910117267636248),(1952,9076622342514455814294),(1953,116010960257179),(1954,262472305979671133941301526556),(1955,119687567288493311217205314),(1956,13578452015094321250382),(1957,990907379897245829),(1958,11437373172956055117849),(1959,9224480056518695600277),(1960,9445746397715199426717),(1961,262474119257666047147497807878),(1962,2150190460839210870385627984396327),(1963,262474118076966323544475885574),(1964,1396172513494884405),(1965,11437445230550092865561),(1966,4990042272347147856988088348958871),(1968,12101528030949210136644),(1969,3726512549107098583048),(1970,9445881521099197178046),(1971,15237433991081509568537),(1972,1333091880531075089),(1973,1477288985042165785),(1974,9408708772937214402710),(1975,1032478869355459468289835941907),(1976,10330613578273650843665),(1977,1950111966643273745),(1979,29319144643057582942240793),(1980,20771337592410081520240230993746149422),(1981,11806353092076257017881),(1982,309517654397566396360810561565),(1983,1333105625097601049),(1984,33551602663459632861003820),(1985,33551491928950896100589612),(1987,74356059178275094828253334),(1988,2150150844642001512495151921020932),(1989,6003845802398177097205290543136772),(1990,1387144422915153940),(1991,13578136763118928650248),(1992,262474119626695511910847709250),(1993,9408695262138332397718),(1994,74960780054225078624641049),(1995,217710416314417),(1996,262474118335261271873208705030),(1998,7121289988698641997972),(1999,126455515504783),(2000,5172633493307947841262007134445718),(2002,1148557008100139191),(2006,9445881521098123124919),(2007,1477228511432835079),(2008,9408708772937214509209),(2009,435579043755355389315240166094248790573088),(2010,36558191927280464109599749622318907532),(2011,477899565477699965141404532760),(2012,35667112162804547312828438),(2013,6678424000340991131676),(2014,202317387923521),(2015,14905446628856175190060),(2016,35666890761360860283920409),(2017,144295676237479092629783422816950273032236),(2018,1477236209624883205),(2019,7221231100384569936388203051425797),(2020,77078356043825341416054937),(2021,9445881518900173889758),(2022,9408708777335999340706),(2024,42540468429269954011597736519959740446),(2025,1657385141381210181),(2026,77380661434359820144066734),(2027,59243416400319521383055493),(2028,14020088505352482988085),(2030,5756032705080064180249),(2031,1098979476296196244),(2032,13134604254669603110948),(2033,631424986385772028161695146137),(2034,1153061707239112815),(2036,1603350193599184932),(2038,5608458752490387791896),(2039,53199193144132843315757192),(2040,3800484190578979282969),(2042,860288145685758111),(2043,631405037375569779219562496023),(2044,10921373295134076575780),(2045,9408843892471847182400),(2048,6678405983748827086872),(2049,1540353673946251286),(2050,7424129473428275626161102909792309),(2051,869299743725289634),(2052,1657381293090275375),(2054,8523220020303169265814),(2055,8264965591174996852832),(2056,4503148070659668846165739286274198),(2057,10330469431197724491796),(2059,9150409306713055330424),(2060,31133566489237843035340822),(2061,4058720597062371901472),(2063,1950114168351137830),(2064,5152341179578116917347605451817108),(2065,72241804224151581202047130),(2066,7896026202252887867529),(2067,9150598490336890331256),(2068,84628386433217747979804692),(2069,9408956492908697215096),(2070,2150175607069896720337864199553028),(2071,3023169),(2072,9076843046387410321519),(2073,3800466176182080241686),(2074,1157562008867749952),(2075,1130507972356915350),(2076,262470492037476332793661702193),(2077,1013431426018943123),(2079,9408965514402811355295),(2080,1441187618577834016),(2081,9408965512752537133215),(2082,8486204919017993150497),(2083,815249950523097250),(2084,5172633493308243056721180897829014),(2086,309520979644560129890420490272),(2087,32038895686789422534418462),(2088,421969743244995415558647847415999757533206),(2089,28317910111547137574119073653030055515311594217494),(2090,1010265461440143036158560649282),(2091,1585320401322582033),(2092,8523220018653901873302),(2093,9150233644879191466009),(2094,9408884439712303341743),(2095,126456051982423),(2096,262474421489161483201370275844),(2097,1657385142521823249),(2098,3984857043629741932592),(2099,436900845264027665),(2101,3431418694817707868166),(2102,12986944719391476154397),(2103,122113314174702019078783005),(2105,77380587507724103134396444),(2107,4058770138308480204832),(2108,990907380232790149),(2109,67103020796430335752716433),(2111,3210102804130772172807),(2112,9408979022452780179613),(2113,136904835907737),(2114,62871263855894124295209100),(2115,1477234008990990353),(2116,9445881522749001294014),(2117,1914090321282146352),(2118,1261061223655571473),(2119,67405252188283597323616392),(2120,633901771793477301443161743505),(2121,1747451636101980164),(2123,1121502422502916148),(2124,9187523510829667180641),(2125,131407076245671),(2126,1391626030229389320),(2127,3468379744108645072903),(2128,131407076245681),(2129,5152323830887773508142472501534856),(2131,168797668150216573936684183444274720972806),(2132,41210530509533317509903960959219826808),(2133,8264843959344669401113),(2134,105565801291950),(2136,1261055726567235591),(2138,3468379739159299039239),(2139,68009751991577410062631048),(2140,71334740861516989099909265),(2141,29319919473864323226796049),(2143,15089828501747556081673),(2144,74959046177398833338679416),(2145,10367601624420723245078),(2146,123616576058108073826770988),(2147,67103463518288104782012566),(2148,11363716796102272516101),(2149,702645111263600673),(2150,9150310227521655734288),(2151,13208400238163696214095),(2153,97019507005258390101475335),(2154,15975209148199133691921),(2156,1144000071621419033),(2157,65894058146376852752597022),(2158,136902620217416),(2159,136352931709024),(2160,8296352314546926130891102370185220),(2161,1585388571379441696),(2162,77078356151939224357576866),(2163,1441187617906622493),(2165,99143871148963304418385990),(2166,1333091880531075077),(2167,14905446628856040898589),(2168,14905446626656480772125),(2169,11363716799951167463444),(2170,108309143691281),(2171,10330505479785952755729),(2172,1010265461440143036156815343645),(2173,16644833376),(2174,16644489270),(2175,16644571200),(2176,53171269989667405922270528087676682269),(2178,77078356052819889910890526),(2179,446468079699696563647250176208109058965570),(2181,15089733919008555704326),(2182,9334863232799689334808),(2185,9371846809432397373465),(2187,35666780058359724836593683),(2188,12618036868861837647879),(2189,15237506057473787895815),(2190,10330568511489306730504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c0eb83ad18b1 0x8e452d88af126a 0x28fc3b88069046a 0x15ac51983090442) (w 0x285403b8561144a 0x22be43b89110ade 0x1dc07181d7070d 0x30440a948b19222)) (q (w 0xf124b5c119172a 0x1684458498385ca 0x15042c78dc89163 0x2401e81970332) (w 0x8d411c82790532 0x296c45889350ee2 0x15ac51983090dd6 0x21dc01c856f142a))) (q (q (w 0x15845128069115e 0xe652c856b0ade 0x2ce201ec2df04c9 0x1a6380824308da) (w 0xe652c85730071 0x1d1a11cc5c9109d 0x140c620429986fa 0x430c0a9458f8b8e)) (q (w 0x2fcc4608b5e90ef 0x1984743888310fe 0xe40be48af8dca 0x3e1c18182848073) (w 0x22c603b8de682fb 0x2766033804902a5 0x283e03b8df918c9 0x16ec2d684f10019)))) (q (q (q (w 0xe6390803889e3 0x2a4606480cf031d 0x13422c5c58b02f1 0x13947a94ae98732) (w 0xebc334860495d7 0x199c7a385189623 0x213433f86930d32 0x287c417882b1132)) (q (w 0x1544121825f09ca 0x380c2968e7f055a 0x19408c80eb0a1e 0x79c076450f80d6) (w 0x6441c0819881db 0x146682883388703 0x3afa25fc4bf08b9 0x14b47c4482f83ae))) (q (q (w 0x29ac30e88430456 0x12b42da8ea6909b 0x2c4e16380aa943f 0x190a58ecc750ed5) (w 0x15bc1264b1f9f96 0x15844ce89ab165b 0x3bbc4338ed89357 0x2d2481786929677)) (q (w 0x2fdc4ec839c969f 0x23d403b81e10cba 0x1f1c16f8511132e 0x22845b488a90fda) (w 0x1dac850843a93b3 0x464573899296a7 0xe14777886696b7 0x39cc49d899311a6))))) (q (q (q (q (w 0xf6c1f983ff07f2 0x44c86a499392b2 0x17f449d88d310e6 0x10f40df81eb03fa) (w 0x1df455885111326 0x26a42b988f51352 0x17042e48fd09327 0x26a43be89591326)) (q (w 0x2ac24c9c9a91c7e 0x2d0e10b899f1686 0x2d0c5aec57311e9 0x2e3c2fa4b439352) (w 0x77c5ad86e096bf 0x1b4c558857311ea 0x234c2e08b1d0a2e 0x24ec0f583b517aa))) (q (q (w 0xff410b899f1686 0x104c4ac8993078a 0x26744d4877d0e06 0x2f9428b8e0a87fb) (w 0x3bcc623499383be 0x1ad42b789a11336 0x29ac539854f0d46 0x26944cb886910ce)) (q (w 0x20da351c1190e02 0x39b422c8fc5109a 0x90423486b10d6a 0x3d9c2a68a8f0a9e) (w 0x213608c870114e6 0x2fb426f8ac91e91 0x19844268835113a 0x1dc78c89a10dc6)))) (q (q (q (w 0x2abc4d589a5132e 0x26ac2fa859d0b2e 0x2ac2351c9a90d46 0x23d4351884d8a22) (w 0x1a8e4d4909706d2 0x3cbc4698f731151 0x343421f82cb05ce 0x3c644d18683078a)) (q (w 0x1dbc33c856f1336 0x172449d83ff03d6 0x1c0c4ac86a30b82 0xda447a81190efa) (w 0x26a41fe9097133a 0x1c0c65d816287fb 0x231479d88b88d47 0x26a41fe8e3e91a7))) (q (q (w 0x24ee17c84d087fb 0xff64d4856107f9 0x39b24acc5611351 0x151c23485490e66) (w 0x2fbc32e8b8b08ae 0x265c4d08d3f1b0a 0x1f1c288899d134a 0x2da44338a7310e6)) (q (w 0x2ed44348a7f10d6 0x267c2d088f503ae 0x15ac55889591356 0x26a42b983fd1232) (w 0x23d61708f6887fb 0x26b248cc2d70d35 0x260c65643fd87fa 0x1a9c5c649599926)))))) (q (q (q (q (q (w 0x265e27e8b129307 0x268e036806717b9 0x19724d2d0230ee5 0xe7603b90b1073a) (w 0x2d2a4c1c98310d1 0x26ac16149ad8a2e 0x26ae2e28afc8587 0xb9469a83c517e1)) (q (w 0x2ac639e8e26955f 0x3de21fec72107f9 0x36f47bd841f07ca 0xb145bb4ac983c2) (w 0x2c4e39b876d1de2 0x2c1258ec5031c5d 0x12da582ca6b14fe 0x147c19f44b781ca))) (q (q (w 0x34d41f88d12867f 0x8ec81843f183d2 0x24925a1c26b0d26 0x26745a5c90101c6) (w 0x9fe371827e933b 0x42da5adc02308b5 0x2f3c5a44b658a42 0x40158ad696ef)) (q (w 0x1fbc3ed882908ba 0x1cfc63640018fe2 0x1c4e3898b369713 0x4a59bc1c91225) (w 0x331a1d8c6810762 0x2c342084b8b825a 0x55a208c2fd1842 0x10e2586c0f10202)))) (q (q (q (w 0x28ea5c7c35d07f2 0x130c57e4b959d22 0x107c20d87510552 0x2f72154cd951b2e) (w 0x36ba3a8cd3f2162 0x30c5344127824e 0x17f42cb8ef6979f 0x1dca5ebcf1b0bf2)) (q (w 0x2fc639886af1c3e 0x6ea606c459091d 0x2abc05f4c0f82da 0x1f4e3bc87d2983f) (w 0x114a243c05d090d 0x1bcc57f4453825e 0x3de0fc80f695ff 0x1e9a3dbc7010f6d))) (q (q (w 0x1b9446747a78e7a 0xf4638483d0919f 0x37b21a7c77d069d 0x1c046ba4c258d7e) (w 0x315e37e90ce987b 0xd1a1ddc7750775 0x17942ad43478c62 0x18c637286a48ab7)) (q (w 0x2e22352c009143d 0x3f7c8104a1f8d9e 0x163e234858e9713 0x2aba469c6ff11a5) (w 0x3f7c2084aaf83fa 0x2efe2238bbe8823 0x2c5262dc0c32145 0x13044b94b158396))))) (q (q (q (q (w 0x112e372844a92e7 0x2ce259dc5c91675 0x4146b84b398dfa 0x31d63738fc698bb) (w 0xaa2223c447188d 0x33e41c042a99b12 0x2c8478543818806 0x311e0618b208807)) (q (w 0x55a63cc77f1d79 0x5bc0b58c85801a 0x19547c88842991b 0xf5e13a83d68cab) (w 0x324e399857d0e95 0x32561ab90070699 0x2a7264dcd9304c9 0xce254ec6e5075a))) (q (q (w 0xcfa1bbc37706ea 0x2bac2a7433f811e 0x256e08c870112b6 0x287c5e8897b064d) (w 0x1db431686830da6 0x13144b643278ede 0x25b65cd8eb28c5b 0x124624984bf0921)) (q (w 0x12fe2ef81e7218d 0x2dc24bdc3d112a5 0x9646584aeb8d06 0x327609682931942) (w 0x328603881dd1bf5 0x25ee084811312f5 0x164e0b785a90b25 0x1da2659c1df11d1)))) (q (q (q (w 0x1bfc66b4cbb8da6 0x12147114ccb8486 0x1cf40b789a4890b 0x1cf42ef876c82df) (w 0x335e113879e934b 0x295a38ccc510e31 0x43e2628c7210ae6 0x2f743cf8cf79e8e)) (q (w 0x1c8452b4cf981d6 0x49e0f7812699f7 0x376a67ec6bf1c11 0x88459f46c38d86) (w 0x1984194832b071e 0x1cbc0ac8c9c967f 0x32767b6877d0e1e 0x5521e3c3c71cdd))) (q (q (w 0x107a689c14f217e 0xb541d2866d0aca 0x129c69c884685ab 0x159638385c70b86) (w 0x2762336c7ef116d 0x266c288869b0ae6 0xb0c33085a10ade 0x44c5bb470785be)) (q (w 0x26a43838e3e908f 0x34545ae47078e42 0x229c437856f1336 0x85c4cf884d0d36) (w 0xb7c16186610e0e 0x2d6a10bc7211352 0x35e46fb8d13105a 0xff44ca42c3a162))))))) (q (q (q (q (q (q (w 0x8fc3134217842e 0x380c79a43fd8cfa 0x1dbc39885c10c5a 0x2be433547078ed6) (w 0x36d2426c6610a16 0x85c4d048b788d2 0xe5417c8d8a842f 0x21bc2ac856485f3)) (q (w 0x3dec31a8823048e 0x784380811905a2 0x156608c90d2848f 0x29e45398c690671) (w 0x334473449958e02 0x267e28a87cc9337 0x258468a859d0ff5 0x26860f0881f10d6))) (q (q (w 0x19c60ed83a70ce1 0x76c1d385a115c1 0x27663588b8c9353 0x2b86281846916dd) (w 0x2b7e2e1852b15bd 0x1dca57cc07716d9 0x1dfc3d34b5ba06e 0x2d762d08e928f4f)) (q (w 0x2e361428b71173d 0x17f25cfc7370f1d 0xaa42ff45038a06 0x2d6a154c5a1074e) (w 0x189431486790476 0x130c3a346258e1e 0x40da261c59d0bea 0x23c05d4a399472)))) (q (q (q (w 0x2d6e089854c8177 0x34a2634c6691231 0x1fec3a488991c36 0x76c154474995fa) (w 0xa8e1518cc48553 0x39f2259c4b31561 0x6da44cc18f02da 0x2d4267852509da)) (q (w 0x1e604d8079017a 0x8f440887ed1935 0xffc7ad8946836f 0x2f4410b44cf87b6) (w 0x14961e1821689db 0x296a558c44f14b5 0x3d46e14c9b9962 0xd5c3798830998b))) (q (q (w 0x3314628854305fa 0x2d540d484409063 0x26342098a5b15a6 0x335412782b51062) (w 0xbf41ab827507ea 0x3312418ca570e12 0x263441889791562 0xd5c3908c9b14ae)) (q (w 0x28c2418c9c505fa 0x20c451180970aba 0x1c62418cc51121e 0x19b2558c8310df6) (w 0xb9c21f40298052 0x1cf43b64c9b877e 0x34dc6c24cc58e16 0x2ac42098ad299a3))))) (q (q (q (q (w 0x72c2e486e09a47 0x1a5433c8cbc9a53 0x185c11d84671146 0x37ec6f187cd0f86) (w 0x33c40ef8f710e9a 0x263465183ff11d2 0x3c6452380770232 0x296c2888c51121e)) (q (w 0x29ac53984468c2f 0x378c3df87bd08b2 0x254c0e585c91b0a 0x28f469185110c2e) (w 0xd945278a1300ee 0x314448781190e02 0x2ac452b856b1462 0x2ac452b856f1062))) (q (q (w 0x295c2b58a31012e 0x185e628890f1562 0x1a561e28aaf1fdd 0x2b3a418c3830509) (w 0x39141e2498d8b5a 0xf120c4c1e90312 0x2aac60743fb87f6 0x30c2555cd3505ce)) (q (w 0x24ea558d01303aa 0xd64770493b85f6 0x1ac474f4acf85fa 0x55a607c701023a) (w 0x55a618ce5301de 0x1d1a079c10301e6 0x1bfc7dc47e78fce 0x17542c94cbd85e6)))) (q (q (q (w 0x175606d902c8b27 0x35c5668d270649 0xd5c10b43c38786 0x33c617b8f6e86af) (w 0x1be637c86f71435 0x348e028804f0695 0x85a693c8cf15f9 0x11947da4d2d9bca)) (q (w 0x1b442c8838b0a82 0x243a1c5c1970d7e 0x1bcc6ab446598a2 0x3c6c2d34d3d8072) (w 0x1a2c27e8c709a8b 0x12e2345c2751aa6 0x44c49f44b981ca 0x31c60df8d671b0a))) (q (q (w 0x38c22efc5df218d 0x15ac5184d478d66 0x33162e98cc49a9f 0x272c0ab83051611) (w 0x2eec2a649cb8186 0x356c63581569777 0x13dc41b8d1e98d7 0x3546036845901ca)) (q (w 0x1f740268bef1bf9 0x2fcc41e8c650aaa 0x186c44188810fda 0x19844df82170452) (w 0xe726a9c0770dc6 0x3ef43e188a116d2 0x784288867101ce 0xc2403b8661012e)))))) (q (q (q (q (q (w 0xd944d78dfd073b 0x26ec4d88d531aaf 0x26ec4d88d569aa7 0xb846528af29aaf) (w 0x1f740268bee994b 0x1dc3f2883718ca 0xec44e34d678452 0x34c06a808f08a2)) (q (w 0x64c0cc81630a82 0x36439684551ab6 0x347478a88d90b2a 0xe3c1cc8d6714d6) (w 0x27ac48d88d51a9a 0x15ac4dc8b3d1a12 0x355c10b836b0452 0x354c35b86af0c1a))) (q (q (w 0x26fc06187050c42 0x26ec33081450dd6 0x3542b789b481ab 0x15bc12689b681ab) (w 0x35606a89c50ac2 0x3541b5c57311ed 0x1ccc2e18a8481ab 0x3a441ce82168763)) (q (w 0x11464dd89b1135e 0xeb446a8d4d1899 0x8a44f58d09071e 0xb3c57e4a858cc2) (w 0x115c23483af0736 0x25fc5d783b11812 0x14442d081d717ea 0xe6e371866100ee)))) (q (q (q (w 0x327c6048455170d 0x39cc46a82e103be 0x85c08283c10502 0x1bac4e3877d150a) (w 0xe6c48d86610a22 0xebe4d889bf1376 0x17244e3903f1279 0x224c7a44a858b82)) (q (w 0x21b459ec7f11146 0x14445b785fd08d2 0xed449e4bf580ee 0x23560ef81cb11aa) (w 0x21a45fa8a7f04fd 0x23546e985fd08ae 0xebc3688a8518c6 0x1984228839b1236))) (q (q (w 0x15844db824d138a 0x14442b988f700ee 0x26c406186211372 0x15bc4da89bb137e) (w 0x23e206ac56b01aa 0x55a1d7c36106be 0x3f40778453198e 0xe943fc445185fa)) (q (w 0x24f66a3831491ab 0x18ea423c1c9108d 0x10043948cb718b6 0x4dc3898b2f20b2) (w 0x1b5436c870504aa 0x26ee16f84228dab 0x25e43b781a912c9 0x18f465882930c5e))))) (q (q (q (q (w 0x1df433b844f07f2 0x18f617e835b173a 0x33624bcc40919b1 0x6fc50743f587ea) (w 0x32c472e823b0526 0x13cc17649bf8efa 0x1a8c36783410ed2 0xbb63828681019a)) (q (w 0x17f41a0c54716ed 0x144403b848310de 0x2d245048a191046 0x13ce0f08e910742) (w 0x1d342a3886d0bf9 0x144403b848301ce 0x28f45118a130452 0x13ce27981e105be))) (q (q (w 0x1a6c1c786d11d91 0x22a42de8b490a82 0x3644ce882108aa 0x159c0738bc706e6) (w 0x3cac50c851100ee 0x13cc37482d9140a 0x159e10b82df03c2 0x23c3e38c710331)) (q (w 0x1a441768d6f1152 0x150433c89df0a62 0x165422a860d02c6 0x186c396872b01b2) (w 0x29ac78a8d1d1fd2 0x329448e8d6711ae 0x19841cd838f0732 0x95c4ee86eb13d6)))) (q (q (q (w 0xcf437382290a22 0x274c4eb89c9139a 0xd7c1b086210ace 0xbb606a835b042e) (w 0x240474882d9121d 0xd841768905075e 0xbb606a835b042e 0x1592597c8b716c5)) (q (w 0x344c2b24bc78f3e 0xbb62b782ec97eb 0xbb262dc6810ed1 0xfe41e342ed8ac2) (w 0x318e2a18f1e878f 0x3972609cc130969 0x2c241a586c5068e 0x85a1a3c77d07f2))) (q (q (w 0xb7c3a64c71812e 0x3e6265bc07703c2 0x72c6c24cc7809a 0x3d5a66cca1312a6) (w 0x283c3a682a7009a 0x8a428880770f9a 0x351e0898d28854f 0x308c43986590001)) (q (w 0x1f0c3e385c31872 0x36146f186e10b1e 0x1df451f400180ee 0x40ef81d711c2) (w 0x28dc4f682ed0c42 0x158450c85111a8e 0x4241a38a3e8003 0x3544e98a090002)))))))) (q (q (q (q (q (q (q (w 0x15840a2856705da 0x9fc59740018612 0x29ac53f883d1b22 0x1f7c56b87e50fd6) (w 0x1dc08681170f3a 0x1a2c3938bb28fbf 0xb9c0fe895914d6 0x24946b388bd068e)) (q (w 0x1f7c15b89cf11ba 0x35406186210212 0x1d0c2f0856105da 0x34246a886e70a22) (w 0xeb41cc82290cc2 0x1b542a0468b93d6 0x3644a3845518d6 0x72c3be8fe90b2a))) (q (q (w 0x25645358d1d1e2a 0x359c15386eb03fa 0xadc4e788dd124a 0xbb406a80c30c42) (w 0x8a43308d090ac2 0xeb41cc83ab071e 0x111a36ac68b13d6 0x3743548b2f14ea)) (q (w 0x3c542f7861b04fe 0xa9c5358a7f1a3a 0x144437382291ace 0xeac3308d5100ee) (w 0x3642153c9eb0732 0x1b541538d8114da 0x18843a185e10d16 0xa9e28886e70452)))) (q (q (q (w 0x1a2e4748ad312b1 0x1dc59785c31326 0x7ac06e80e5149e 0x254c4ee80e31266) (w 0x1a2a36ac5111a8e 0x1b5441f87c717ca 0x2774071893303d6 0x1a2e2888d4712a6)) (q (w 0xc5c3bd82f10cb5 0x1efc3e18b191872 0x254c1fb868b02a2 0x351c4ee85e1149e) (w 0x8a40a2830904ae 0x178603b85110dce 0x2fbc17a804d0fb9 0x30e461183170ef6))) (q (q (w 0x5443df87c31632 0x196e03b86e70452 0x3ab461f8f0d0715 0xe2e1e485bd1ada) (w 0x1e0c32d80d9133a 0xadc4e789e51446 0x1c1431087170bc2 0xa9c17680d50186)) (q (w 0x15840a285670002 0x1e0c1c542b78612 0x3644e78a23133a 0x27741a38a5a8717) (w 0x514184838b04ae 0x30e4632438b8212 0xd2c25a823b1006 0x254c4bd83f705e2))))) (q (q (q (q (w 0xc2412b8d4713ba 0x17860848077028a 0x17844e783471449 0x35415b81090716) (w 0x4153851105da 0xc242b081450ace 0x25643be8a14854f 0xeb446d892303fa)) (q (w 0x284c33089eb1a12 0xa9c4e68a0504ae 0x5142b380010452 0x158417680d50186) (w 0x80c45d40018612 0xade2b988fe854f 0x243a1a3c24d1e3d 0x159e748838b8ae6))) (q (q (w 0x159c2f0c57311f1 0x24121a3c001068e 0x41a385678ae6 0x17240e88ae2868f) (w 0x6fc1658b308cb7 0xfe45ed82930876 0xe3c2b989110efa 0x3c7c2e4866113d6)) (q (w 0xe2c38285110186 0x1a2e2b988ee8527 0x7ac3be8cad18e5 0x30c2b988ed1222) (w 0xe2c4f5838f075a 0x3c7c12682930d16 0xbaa149c2b70e0a 0x10e46ad8199052a)))) (q (q (q (w 0x40e08180c3078a 0x168447781eb11d9 0x6fc2fe85ff0b92 0xbb40008292856f) (w 0x42b3834701aa 0x2f4469e40018ade 0x296a149c2fd07ea 0x285451f8a01073a)) (q (w 0x934061829313be 0x28942b989110ade 0x327431e4293842e 0x26a2175c2fd0dda) (w 0x282449482df0a22 0x168430a434793a6 0x248c48f839c8acf 0x23b231ec6610ace))) (q (q (w 0x18f447f86718ce2 0x275c1cd891c8c7b 0x18f447c89c9139a 0x25dc2b98347868e) (w 0xbac17e89790ade 0x1f0c3d0468b8186 0x1dc6a380e712a6 0x15bc0f08a130a22)) (q (w 0x1a2c51e846513ba 0x352417586ed0e0a 0x347444f468b8186 0x14444928fbd0b42) (w 0xca450282211802 0x240422885771732 0x286451180970cc2 0x25e4175868b139e)))))) (q (q (q (q (q (w 0x1bb417e82931a92 0xbb42b08001042e 0x2e5a000c0d50186 0x19843718a6b14fe) (w 0x123480187728527 0x99c34b8fbd0cf2 0xa4c3f28851113e 0x2e641a682210476)) (q (w 0x3f41c78b2116e2 0x30c408488b51dea 0x1c143108b8b1b52 0x289c33086ed0186) (w 0x99e16f82fd12f2 0xa4c1d38977124d 0xb7c17e8f7f0fca 0x364211892685db))) (q (q (w 0x2fac5cc838f1802 0x99c48182ed0442 0x25e43768a270186 0x274458082df05fa) (w 0x28cc50b80c305d6 0x99c5968a3084cf 0x28ca133c561142e 0x162c0c742eb8efa)) (q (w 0x79422b8c1c85db 0x42c47d787d70a9a 0x9a43fb804d0092 0x21444208af30fba) (w 0x8a43df87e5106e 0x26fc519442380ee 0x27442b78a070226 0x1bac2a086d91d22)))) (q (q (q (w 0x11461148fe908aa 0xfdc1e88103201d 0xfd422889491956 0x1bac06185410db2) (w 0xeb44938e9113a2 0x11542b08a1713d6 0x165406c82291fd2 0x108c5358d1d1e2a)) (q (w 0xe641d68561142e 0x27a431089eb0756 0x15bc50382291456 0x85c74885731206) (w 0x289c33080d504ce 0x285a081c56b0002 0x28c416c83d18ac2 0x99c2b981030847))) (q (q (w 0x40e2b5800101aa 0x274410b8e910845 0x40c1b0835b06be 0x3542b58001144e) (w 0x16d42d4800c8003 0x40e3678f6481ab 0x1a5a133cc010331 0x3d4196436185be)) (q (w 0x1dc68f44238602 0x308c519856f142a 0x96c19d44518f86 0x1ef44b58bdf14f2) (w 0x296c0a986e50742 0xb6403b81e10232 0x85c17987011222 0x12362e1884884b7))))) (q (q (q (q (w 0x78408c845102a5 0x28942b9891100ee 0x28540008a330ac2 0x15ac4ef84550ade) (w 0x28fc126887488a3 0x1fe444d8f488aef 0x1b561b28e168d17 0x8f440989eb147d)) (q (w 0x3d3452d833b0c62 0x1b5410b82d905e6 0x75c4088bf3126a 0x19746f1883f0396) (w 0x14fc48880770232 0x15ac51985110ae6 0x15bc50a803914a6 0x1c04228841308aa))) (q (q (w 0x3662228cc770002 0x296a29fc6610dc6 0x2104345477b849a 0xeac1cc87e5113e) (w 0x85c11489eb1a3a 0x104c52983651726 0xed4475468b8cc2 0x351c1148955194a)) (q (w 0x14f448886d5042e 0x1a2c2b08573144a 0x35dc288866109ba 0x16b42dd8a3314b6) (w 0x264431085b30b7a 0xe451f856f142a 0xe6c3bd453d8b2a 0x15845198911144a)))) (q (q (q (w 0x2854529856b0ae6 0x14f449a868b947e 0x15bc00083311362 0x5b469a8c8e8a7b) (w 0x23ac0cc8193011a 0x21c4684838f01b2 0x1b8c4c8822913d6 0x351c4aa81eb0cc2)) (q (w 0x41436a416d8a22 0x24d40b682170dab 0x15cc3458a331222 0x28941268a5b0ad6) (w 0xcc44d8853d0ac2 0x28fc2b78a150002 0x8f47bb416d8072 0x1fec57e8fbf059a))) (q (q (w 0xb547458d970cb2 0x29fc61188730dc6 0x1efc3e187c714b6 0x26c403b8d85049a) (w 0x1c0451f8a530662 0x285408c81e10b1e 0x24441ce87ba859b 0x93410b8a5b0ae6)) (q (w 0x285419889b10aee 0x277c2b78001147e 0x2dda0b6cc7702da 0xb560ea83a700ee) (w 0x3e3c13f84570e91 0x198468f8c690d22 0x308c45188b70a22 0x1f0c53f8a791872))))))) (q (q (q (q (q (q (w 0x3646cd87bf0f7a 0x1c0452983311362 0x1dc000856b1466 0x1b8c2b98911142a) (w 0x28942b7824d14b6 0x319229eca3f0ac2 0xe6406e84d11e1e 0x35444f588710756)) (q (w 0x1b5410b82f30452 0x26c4330839b126a 0x4643808a530662 0x2e1a345c6e300ee) (w 0x277c12d82cd0d86 0x93452d853d0d16 0x15bc50a86eb0002 0x289401c8451147e))) (q (q (w 0x28cc0b6872b0ac2 0x5b62b989110ad6 0x39b212dcec30ee5 0x179412d42cd95a2) (w 0x65a12dc7050d02 0x16ec04a81990346 0x1fe41f082468347 0x78419889b10aca)) (q (w 0xbe61ee82f8848f 0x2d7a228c2e32175 0x349a29ec5970e66 0x15cc481468b976e) (w 0x24ec19a47498ad6 0x1dee19889b10672 0x27423ddc6811d55 0x191412646658cca)))) (q (q (q (w 0x6dc61e80de8faf 0xcc44d8881117e6 0x2ba206fc22905e6 0x1f7619889b10756) (w 0x1c0406f43138626 0x31347e68c4281bf 0x1a4430690988fbf 0x203453588a30c36)) (q (w 0x171c3db48499016 0x16746678bdd0ff6 0x29cc3f987f704fe 0x29ac53f8d1d1e2a) (w 0x22a444f889d036e 0x1c7c35186790d22 0xeac3be8849187a 0x19844f5816d0732))) (q (q (w 0x242419889b10a22 0x1b8c3a4870111f2 0xbcc245824d121e 0x241410b82290002) (w 0xb2c60341b78ae6 0x212621e843b056e 0x23242e4886f0709 0x1c7c73988ef101e)) (q (w 0x5b442483f307fe 0x27ac1c783ad11da 0x1cb439385110cc2 0x23e44798217036e) (w 0x122c126890f0e92 0x40fa0dbc573120a 0x172447783ff13ce 0x9fc59787b70b82))))) (q (q (q (q (w 0x228453f8a7316d2 0x1a6c22c889f113a 0x23246748b79193e 0x242419889b10fbe) (w 0x14441b2848b11e6 0x47422343858cc2 0x33a40f988ef0b92 0x2da44518fc50d36)) (q (w 0x21ac4368a6b14e6 0x242415b886910ce 0xade33085110e02 0x5b415b877d0709) (w 0x2414126890f036e 0x122c2b988f90002 0x15cc55c8f1f0e92 0xade2458aba836f))) (q (q (w 0xada1c2c47919d9 0xe9c68c42b78e2e 0xfce48488ed2196 0x34740f4859518b9) (w 0x41419282211ff2 0x1154360816288f3 0x181458286830b2a 0x104c1b3838f1802)) (q (w 0x29fc08281b70e92 0x15941d290c48e3f 0xcc44d88d19083a 0x170462d484985be) (w 0x32e42fa8eed0e62 0x317443ac5950b76 0x1c1438f84790e56 0x85c37686e305be)))) (q (q (q (w 0x22a43f6889f1d22 0x14447de88a710de 0x6dc1f986370cc2 0x23fc00083311362) (w 0x21d238fc749120a 0x1c1423c8c5d0e52 0x85c37686e305be 0x22a43f6889f1d22)) (q (w 0x14447de88a710de 0x6dc1f986370cc2 0x23fc00083311362 0x11e638f8749120a) (w 0x1a0c39887271ec9 0xf2c60089f3080a 0x6fc38f8479071e 0x21bc780816d1092))) (q (q (w 0x229c477882514fe 0x3ef419988a9113e 0xfcc15b88ff0a22 0x3a443718661042e) (w 0x104c1b389b1120a 0xcc40db89090e92 0x6de2b989010002 0xade34190470ec9)) (q (w 0x85a199c5110665 0x318c0db40ff81fe 0x94e1298c6c836f 0x24921f9c7751625) (w 0x93479044798b7a 0x6dc38b8573121e 0x10340dd41b78ade 0x3004526471f813a)))))) (q (q (q (q (q (w 0x3c40b5871f195e 0x1674539895a8e3f 0x2d242df852d1036 0x15941d286690f3e) (w 0xbe419889b1048e 0x46438081e11d16 0x3a622dfc06500d6 0x29cc45182630a1e)) (q (w 0x209440887c70fda 0x16fc439886710da 0x1c0419889b100e2 0x91a287c2df0232) (w 0x2ddc3e383a510e6 0x78417c850f02a6 0x1ca604b81b68b7f 0x12ea3a4c1191c59))) (q (q (w 0x387461b44bb801a 0xd1c4ee4765837e 0xee41294849939e 0x460088c010796) (w 0x6960d181a50ed9 0x2f8c49186e31c65 0xa5404c42539412 0x321204cc0bd016e)) (q (w 0xe744a542958026 0x6ca1cec953128a 0x27444a4807705be 0x25c51341b3940e) (w 0x40ec2d482948773 0x5c14a45b58b6a 0x644044852690eb 0x3c5a293c007191a)))) (q (q (q (w 0x1adc779489b8222 0x285a3bdc3390ef6 0x22ee2b58561165a 0x1b0c1e582b70199) (w 0x1bb472e83251986 0x1f941498a26856f 0x6dc15b82211efe 0x4145038d4f12ea)) (q (w 0x3dfc14987e491c3 0x30043418d42923f 0x247c110832519fa 0x1c144708727144e) (w 0x41416f81b312ea 0x281c10b82d5124e 0x158450b81190ade 0x6dc45d8d4f0002))) (q (q (w 0x23860b6856b13a2 0x1d347bf84151011 0xc94194822105e2 0x249c08288e1071e) (w 0x1bb403b82df05aa 0x27442b78a07042e 0x158450b81190e02 0x353c00081b70ad6)) (q (w 0x1dec51348099176 0x1f8c5358a790d3a 0x1d347bf84150fca 0x408c87011456) (w 0x1a7616f81b700ee 0x1f1419c841502a5 0x23863f187eb14f2 0x32bc2dd80950349))))) (q (q (q (q (w 0x5b431b86831e66 0x8ec31f863b09ea 0x1b4c36b88e117ee 0x1a74110832d05e2) (w 0x1bb4382838f074a 0x1cb4395870112ea 0x41416f80770366 0x274440482d5124e)) (q (w 0x285c08c856f140e 0x353c00081b70ac2 0x25610b856b1176 0x13d479985bb13f9) (w 0xc74544863f131a 0x41438286d70db2 0x33608180cc834b 0x30040b68683081a))) (q (q (w 0x88411d81a5065a 0x25d43768f7f17ee 0x41416f8a07036e 0x300434180cc8207) (w 0x3ccc2dd808f0332 0xf6c0b6863704b6 0x40c61c88210832 0x2ddc0df81dd11be)) (q (w 0xb544938105012a 0x1cb40d9807705be 0x22ec6a788090e56 0x27445038a170232) (w 0x15ac2b7856112ea 0x25610b81b70002 0x254066c67702d9 0x14546524103842e)))) (q (q (q (w 0x289c739866111be 0x30c0db81030e4e 0x261c6a7856f140e 0xca417f86d50442) (w 0xd9437681050782 0x1d32081c217012a 0x1dea0d2c2e103a6 0x29ac1498a791bd6)) (q (w 0x1efc3de82cb05ae 0x25240e0911d0e9a 0xd940d288df1946 0x4643808a2b0186) (w 0x43938103124e 0x6dc2b78a0700ee 0x1f5c30b8a270dc6 0xc9a0d2c095042e))) (q (q (w 0xf6c2e0876f0c5e 0x29e4539877b088e 0x1efc3de816d14d6 0xd943768705223a) (w 0x46438082170186 0x6dc03b80010e4e 0xc9c0b641b38dc6 0x1dec22383db0b82)) (q (w 0x8ec5358a7914e6 0x74c6fd87bf0f7a 0x328c46f82e1182a 0x8ac11281b31292) (w 0x289c03b86e3034a 0x1c1439387d70c2e 0x28ac06183650dda 0x4643808217012a))))))))) (q (q (q (q (q (q (q (q (w 0x15bc5038001036e 0x2540668103124e 0x3dfa04ac3d1042e 0x252081c2d7044a) (w 0x85c39480958ad6 0x3360668216834b 0x75c0ef8c431195 0x15d45da41b3837e)) (q (w 0x694115c0010232 0x1f0a18ec095036e 0x144433086ab167a 0x24b449480771b0a) (w 0xc742ce85970b42 0xcc44d886210366 0x408c80c306ca 0x3343eb86170e4e))) (q (q (w 0x85c04a81b7034a 0x244c1ff816c8367 0x408c85111a52 0x6cc04a81b7034a) (w 0x16840eb822a8367 0x3343eb86170366 0x85c04a81b7034a 0x203c0df8de88367)) (q (w 0xf6c58b83390886 0xc7471d8b868457 0x10f421d81bf0522 0xbc436c80770456) (w 0x41436a8eb70502 0x33439381b30782 0xd940d287010232 0x85c37681b70002)))) (q (q (q (w 0x17043b6816c819b 0x1c1436885290a9e 0x40db81190e02 0x8ae3de8d848367) (w 0xc7600081b70232 0x2ed42ca8cbf0a81 0x1f0c3e38c2310e6 0x464288807702a6)) (q (w 0x43768217020a 0x6dc18e8a730366 0xa4a18ec217012a 0x19644e98afd06ee) (w 0xb3c16b8c2310e6 0x1d343df87c30f8e 0x26c44eb80771b0a 0x3a2c2c780cd0662))) (q (q (w 0x6dc08c80950e02 0x268447243278002 0x1f0419889b1048e 0x1f1c43987c51046) (w 0x36143e188a304ee 0x1c0417c8e8b0b1e 0x88453c83270232 0x414000816d056e)) (q (w 0x1ce43958095036e 0x122c382831d0e4e 0x2772123c2170a86 0xadc1108247196e) (w 0x408c80cd02da 0x1c143938739020a 0x85c18e872b130e 0x122c04a81b70a86))))) (q (q (q (q (w 0x6dc00081190456 0x1b043958e3c8457 0x1a0c0b186a30dae 0x16ec04781991806) (w 0x1bb412d86371ade 0x85c082817b012a 0x77c46b81bf02da 0x8ac0f081cb127e)) (q (w 0x91e06681b7012a 0x40e0818b831231 0x1fc43b784bd1ff5 0x3d2434888930cf2) (w 0x16ec14a425b93ae 0x1c1c06085410d02 0x3f145b1846f08aa 0x2da40d98bef0cba))) (q (q (w 0x22744508a7f14e6 0x1c14310825b113e 0x1c0437683311362 0x275c10b81050002) (w 0x1984371851100ee 0x6dc0b68637019a 0x1ccc54140c1812a 0x22da0d9c5c30b2e)) (q (w 0x96e2e3846914ee 0x1b8c33081b30181 0x24fc123872713a6 0x1dc12d85110396) (w 0x464066822b03c2 0x30604a8001036e 0x91e4c3872b161d 0x85c12380c113b9)))) (q (q (q (w 0x6dc04a822b03c2 0x31c404a40c1819a 0x1e2a060c1b70182 0x85c15b8325079e) (w 0x8ae06180950bd6 0x9e10b80270771 0xa4c1ce811119b1 0x207c5c087c1004e)) (q (w 0x26c4310841b103a 0xf6c04a85eb042e 0x419881b70182 0x135c04b40278916) (w 0x7840134295927e 0x103476a8467052a 0xf3c600878b057a 0x8ac1948221071e))) (q (q (w 0x3340db80c10bd6 0x2540b186d70186 0x9e10b86ed1cba 0x8ae0f080771abd) (w 0x1d940d8876902d9 0x85c37681b70e0a 0x1b5c36780c1019a 0x5b20b1c09502c6)) (q (w 0x24fc0b18c01081a 0x1dc2888d5f1a8e 0x25c013872b0456 0xf6c04a8217020a) (w 0x406681b70182 0x29ac3bd40278186 0x1a44454889f1022 0x144437186610206)))))) (q (q (q (q (q (w 0x58e4eb89d313ba 0x101431b81a310e9 0xccc1ce41b18186 0x58c0b686810362) (w 0x91c04b87010232 0x122c04a89b1020a 0xcc406681b707b6 0xb1460086790002)) (q (w 0x58e06182170182 0x170458f4027804e 0x8ec4ca8eef08ce 0x4646c28a7b0f7a) (w 0x3fec65d41b180ee 0x10141e581a31842 0x4140f081cb127e 0x58c04b816d0362))) (q (q (w 0x30c01387270e5a 0x25410b86ed0e0a 0x3340db80c107b6 0x4c25d40278002) (w 0x58e12688488183 0x58c2e191011265 0x9dc32c824d068e 0xcc44d885110dc2)) (q (w 0x1aac2458145042e 0x1f0c4518c2300ee 0x1f1c43987c51046 0x4640138c371b0a) (w 0x2540668001036e 0x170c2cc8e88804f 0x6dc0138096819b 0x692013c095042e)))) (q (q (q (w 0x53a013c0270a86 0x25e40d87bd02fe 0x15bc5598a0d0b7d 0x85c31087170cee) (w 0x4643808095004e 0x58e0b68001036e 0x1d341c78105190d 0xb7c68c863d0a1e)) (q (w 0x51419889b103c2 0x28245068119042e 0x3b647398ee88347 0xa041698e1911b6) (w 0xcc44d8838f06ee 0x283408c87010186 0x228c3de8a7917c6 0x6963e388730f86))) (q (q (w 0x27cc3588cc91a01 0x29fc53c8a73034a 0x46438087bf0f7a 0x168460741a59412) (w 0x1f7c0fe892304a6 0x3dc470c88db0b92 0x1cb40d189cd034a 0x5b40b186450e4e)) (q (w 0x85c37687050c42 0x6dc04a80c3004e 0x158450240958002 0x9c04a81638ade) (w 0x9c5968162812b 0x6962b78a128347 0x9e01380950346 0xbbc3ac858910e9))))) (q (q (q (q (w 0x25639b87750dd2 0x9c184825702c5 0x304a0d1c1b7028a 0x285c4ce892503ae) (w 0x43942d885bd00ee 0x68c374800105e6 0xc2412b8a1912e2 0x5b40db8145004e)) (q (w 0x24941cf827a8363 0x68c00082f3133a 0x285c0f08a190dce 0x95c0d889cf0ad6) (w 0x6dc0a280270612 0x16f46548b128347 0x1c142b581a30b6e 0xc2412b89710dd2))) (q (q (w 0x1dd40db8145004e 0x1ee20d1c16d0e6e 0x6c60368c1b1822 0x68a115c0771825) (w 0x3940d841a38ac2 0x4541208a0e8363 0x12d40a3833a848f 0x1f943f18b1914f2)) (q (w 0x51e03b82f318ca 0x21d2129d09d0969 0x94a12bc5ab0b72 0xcea13dc0e500d6) (w 0xbcc4088bf30626 0x1dc12942818dca 0x415a14ac0dd04a7 0xf8c4b342b794c2)))) (q (q (q (w 0x1ef40268c66857b 0x45403381530f9a 0x28645078026858b 0x15842b78a05036e) (w 0x1a6c15587f685a7 0x228c16d88cf0d22 0x202c4068b1914fe 0xb6c40943138cc2)) (q (w 0x2fcc53f8ec712c2 0x21cc4348149104a 0x13a427385fd16de 0x44428882b10cfe) (w 0xcc44d88d37112a 0x1fda0a4c6611aa2 0x29fc16d88cf1082 0x22a444f87ed17e6))) (q (q (w 0xc4c5ba81490d22 0x1884169810b0f3a 0x354450e83311362 0xb140d18a230cc2) (w 0x15ac50b85111432 0xbcc2b78561140a 0x52600081b7004e 0xb160a4823d0001)) (q (w 0x233c1628cd10fe5 0x1f1c5f98a7f05b6 0xcc44d888a9113e 0x288c3308d51143a) (w 0x15ac50b8a190346 0x9c2b78561140a 0x3e5a162c001036e 0x26c411581030d96))))))) (q (q (q (q (q (q (w 0x2ca2169c2f30662 0xc7633082d30732 0x2fcc46288cf05a5 0x3e02169c661063a) (w 0x233c32085fd09d2 0x203c5358a7f10de 0x1a6c78882d31016 0x18840a482c50d22)) (q (w 0x288c3308511143a 0x9c0008a190346 0x28140db856b142e 0xa520a4c56f0ac2) (w 0x27ac0a387dd0216 0x354450e82f30292 0x28640d18a230cc2 0x15ac50b80270002))) (q (q (w 0x15bc2b08a05036e 0x1fb41658cde8293 0x186c1c78883087e 0xffc795807713d6) (w 0x72c4e789470efa 0x9c37281bf03c2 0x524354816d0cc2 0x285c50c81a31446)) (q (w 0x15bc50281b70ad6 0x3e5c60c42958ac2 0x3741cc8bdd09a2 0x8ac4f58103048e) (w 0xbcc19889b10452 0x1aa414a86610dca 0x14443308d510292 0x28742b58a171432)))) (q (q (q (w 0x9c2b08a051446 0x15bc0d181b70002 0x13441e687be8207 0x1a140a983ab0732) (w 0x1dc11489eb141e 0x1b9408c83311362 0x6dc08182f30362 0xb0a0a4c0270002)) (q (w 0x236468e87c50b3a 0xcec441880b101e 0x9ec34284d10502 0x1c0417983311362) (w 0x437411486e50232 0x28344f583ab0732 0x401386610292 0x526081856f036e))) (q (q (w 0x91e0a4856f1411 0xa560a78c111d8d 0x14b4063819f02cd 0x21c41138141177e) (w 0x1fcc3fb86cb0f96 0x3d3453983311362 0x1c0453c833b047a 0x1692063c2f30232)) (q (w 0x217c10985650462 0x3745ee879d0f3e 0xa54113874b0cce 0xe642aa8735119e) (w 0x18c461e8a37018e 0x29fc53c8873153a 0x1efc3de87c71632 0x524123807702a6))))) (q (q (q (q (w 0xbcc19889b10c42 0x6dc08181190e02 0x52601386e50002 0x14ac68f84691e89) (w 0x20a4455845d0922 0x3743ce87910426 0x3b1c113874b0cce 0xe642aa8735119e)) (q (w 0x308c3188c3d018e 0x1f0c58c8a7f14f2 0xcc44d887bf0f7a 0x1dc372870105e6) (w 0x1a6c263845c82cf 0x145461188a31982 0x199c2d2419f85c2 0x67c46088cf0e96))) (q (q (w 0x1cd41cc86e503ca 0x16743338a9a833f 0x144412d867f17fa 0x20a4455852b033e) (w 0x1f54449885f0426 0x12dc5ee879d0f22 0x3d3461e83dd07ce 0xbcc19889b114f2)) (q (w 0x46403b86e50e02 0x59c6cd80e501ba 0x424a0cfc73504e2 0x96c2cb8d1f0fde) (w 0x153c10986ba83cb 0x11bc2958c930f3a 0x20a442e84910b4a 0x1a3c13542138e96)))) (q (q (q (w 0x1e4423782411b62 0x1d2c33381e50426 0x22e43f18835119e 0x26c41cc8735033e) (w 0x1b9438082f30662 0x39406e811900ee 0x12420cfc1671b36 0x3e5c4138bdd08de)) (q (w 0x13443f1883504d6 0x1dc19889b1018e 0x18c45ab8f7e83cb 0x2a72109c2d70446) (w 0x792118c0e3213a 0x67c6cd80e501ba 0x8c410986e502ce 0x28dc179811900ee))) (q (q (w 0x40c0db80010c42 0x36220b3c149004e 0x227c46082770b4a 0x12946c88a6b10fe) (w 0x2f74268885f0942 0x8c41cc824101ba 0x51c109827b04a6 0x59c03b822913d6)) (q (w 0x1c0417983311362 0x40db81030232 0x59e0a480270dca 0x1c04179880b20a5) (w 0x1ad484f419f8232 0x186c06e85ef20d6 0x29ac78a8d1d11b2 0x15ac50381cb033e)))))) (q (q (q (q (q (w 0x40c50686e505e6 0xeac1148001036e 0x3a444f5856f004e 0x59c01381490cc2) (w 0x5260b3856f1412 0x1d3c3ee8147141d 0x2f742348bfd0afa 0x1abc35a907f0aa2)) (q (w 0x111c46c861b08ae 0xa0442c8883118a 0x94c13d822901ba 0xbcc19889b10cc2) (w 0x51e37281190e02 0x115c41b8a6b0c3d 0x2f745fe8b630cc6 0x29e45398c3d091a))) (q (q (w 0x144438083311362 0x1c5466c416784b6 0x337c59482cb071e 0x59c3de87e30ffa) (w 0x374499816d158a 0x9ec11485f713ba 0x1b9c03b84f304a6 0x353c5098a4f147a)) (q (w 0x68c01382f30292 0x40c08c85430ade 0x31a000c001036e 0xbcc54e86e50c62) (w 0x1a6c2608f82804f 0x7547ee40c78d26 0xf6121803c8207 0x27c85685b50331)))) (q (q (q (w 0xcc01b80bf013a 0xde04481e90076 0x85a01dc3c1042d 0x12b448a414986ca) (w 0x198433390ea82cf 0x67e81280bc82db 0x17fa0d1c5ab02cd 0x4cc3c941b79552)) (q (w 0x4ce0f583ff0bc6 0x3e820f2cd17042d 0x1d042bc42138bca 0x91e2f2907a8463) (w 0x33c2138c6bf126d 0x41410b427b8e6a 0xb0e59f82168503 0x2b7a162c6e50ffd))) (q (q (w 0x171c28142d38b2e 0xc9e61a8216863b 0xd1e2868667175d 0x2ee2180c301042d) (w 0x85a1b2c7330b2e 0x4141334377916a 0x99e08e8068820b 0x12521b1c363042d)) (q (w 0x1e721cec62d0a16 0x61c08a810b003a 0x1f3c79b814f02aa 0x760ea88250f8e) (w 0xb441bd819d04e5 0x74131841b2026 0x6143e388251586 0x761d381d50f9e))))) (q (q (q (q (w 0x85a0cec3cb042d 0xcac10b42338466 0xcae531821684c7 0x85a194c329042d) (w 0xecc10b435b86b6 0xece1df821686f7 0x85a196c32d042d 0x2a5c10b4325864a)) (q (w 0x40608082168773 0x85a078c0f1042d 0x3d410b40ef81de 0x3f607e821681eb) (w 0x85a191c323042d 0x1bcc10b4107820e 0xd661ac8216877f 0x85a17ec2fd042d))) (q (q (w 0xbfc10b431f863e 0xdbe184836e85ff 0x85a11ac3090469 0xf3c10b43218642) (w 0xf2e61782168783 0x85a1e6cc01042d 0xc2406943cf9732 0xe261c4821681a7)) (q (w 0x85a202cb9d042d 0x33ac10b402f805e 0x106e61082168833 0x85a21dc8a5042d) (w 0x33bc10b444396fe 0x115e6448216888f 0x85a248cce1042d 0x330c10b449599aa)))) (q (q (q (w 0xf6618483d88943 0x85a252c95f042d 0x369410b44bb92d2 0x52e0a58216898f) (w 0x85a26bc9fd042d 0x25dc10b44e9959a 0x13d6308821689e7 0x85a281cd1b042d)) (q (w 0x3bac10b450f9c3a 0x162658782168aeb 0x85a2d5c677042d 0x3d0410b45b79e96) (w 0xf4e18483d28b73 0x85a2dfcddd042d 0x381c10b4205840a 0x184675482168bef))) (q (q (w 0x85a30bcb89042d 0x400410b461f9fee 0x18f680682168c5f 0x85a31fccaf042d) (w 0x37bc10b46419f6e 0x19de7e482168c8b 0x85a33fcfbb042d 0x3e410b468595e2)) (q (w 0x1a764c3821681f3 0x85a351c3092219 0x317410b46bb9752 0x1b563d082168d83) (w 0x85a376c75d042d 0x87410b43bb8776 0xb6618482d8843b 0x85a26ac4d5042d)))))))) (q (q (q (q (q (q (w 0x12c410b46f39f3a 0x1c1657f82168963 0x85a227c44f042d 0x1bc410b444d889a) (w 0x1c1e61282168de3 0x85a208c411042d 0xc241c04727961a 0xe0664a82168613)) (q (w 0x85a394ccfd042d 0x2b3c10b46c38d86 0x1cb664d82168e57 0x85a211c423042d) (w 0x368c10b4739a0f2 0xf0e1e182168e83 0x85a3a7c7df042d 0x4410b471f8e3e))) (q (q (w 0x41608282168023 0x1f7210bc11d0579 0x33744ab42bd844e 0x9ac64c84928ebb) (w 0x16b42dd88748ecb 0x3d0c30986da8b5b 0xedc16381b501a6 0xbbc21883c919fe)) (q (w 0x422462589a51ba2 0xcec26789470212 0xbcc1af89711b96 0xcf412186ff0292) (w 0x1e0c0008a1b0826 0x289439b831b0dde 0x34c1458a1881a7 0x286c209833d0292)))) (q (q (q (w 0x120450c40d38002 0x200c43f80d31446 0x6d60008a1b0292 0x1fcc5fb867d12dd) (w 0x394864428b9f2e 0x19f46658a18858f 0x287469b8f970fe6 0x450d863113ca)) (q (w 0x288c3728555058e 0x52417981b501a6 0x2862069c413067a 0x450d80d3197a) (w 0x3cac209833d0292 0x39d439740d38292 0x34c3c1831b0293 0x1b2a0dac6eb0002))) (q (q (w 0x14443f1828b14f2 0x15ac50b81631162 0x90c37f89e5143a 0x155418b80011436) (w 0x6d451186e50c62 0x285a0dac2f31e56 0x2e7c3b7428b8ada 0x436a177c70b0ee6)) (q (w 0x23da18dc013001a 0x105c04a429f853e 0xb7c6a08f5b0bb2 0x2561f180011436) (w 0x2b219ec2df1c49 0x165473d40ad8f66 0xa4a1e4c503064a 0x19841e48417871e))))) (q (q (q (q (w 0xf3462f863e8793 0x133e1f1841c8863 0x266404d816b0955 0x5bc12381bd0372) (w 0x30c387840b202e 0x18c63718a3a8957 0x3762365c6a7129d 0x15a4325477b8e1a)) (q (w 0x104c3b483d50f1e 0xf2457990cc87ab 0x1a5c454889f0fda 0x291477383d50cf2) (w 0x1b5c17e89c30a72 0xb7c19486850da6 0x24341d389310e86 0xe3c1d0814b0442))) (q (q (w 0x28ec33086e30826 0x8ec80b8ee487ab 0x1a0c5c682650466 0x32444548a450fda) (w 0x1b8c4c486790d2e 0x88417e8a3b0cc2 0x165468e87e48d0b 0x7b450881991efe)) (q (w 0x1a143b7878f0ad2 0x1b440a582210ee2 0xb7c20986bf0d9e 0x24c41d0838f0e86) (w 0x28ec330890d074e 0xefc0a546858816 0x28443f68f7f0442 0x1e3c34b85691152)))) (q (q (q (w 0x1a145d8876d0cf2 0xb7c209870f0816 0x24341d0838f0e86 0xefc1ea46859476) (w 0xe84209868506e2 0xe561ca88d487ab 0x8b61d5822d115d 0x24f21a3c59d068d)) (q (w 0x1a163728b1914fe 0x10b63b4842d0ee5 0x1af635e86cd04c5 0xf1a176c2ed0331) (w 0x2c6c0a743c78ef2 0x1e4e3748aca8d9b 0xe841cf84791445 0x34c1b4890088f3))) (q (q (w 0x16f45a58b2281a7 0x114c202436988f2 0xb94101843888a7 0x1e862b58a2088f3) (w 0x28623c2c7851441 0x1e1437d87b39606 0x1adc1fe89208df7 0xc4418a8223044e)) (q (w 0x1f2e16790088f73 0xb161d685a10589 0x26da3eac5991c25 0x243a3a4cc4f0e92) (w 0x14c406047d79966 0x46414a40c18a66 0x14402783548fbb 0x17402f47df893e)))))) (q (q (q (q (w 0x1b263648dd680bf 0x1f7a3f1c6dd0e8d 0x2c843b547df80be 0xeb407187dc8fef) (w 0xe3c5a447dd83ae 0x344c858910a8fff 0x2cac616854a9013 0x171c33d847314e6)) (q (w 0x21bc00f8bc69027 0x2fe47e048498f8a 0x212242fc59d0cce 0x217a438c8572232) (w 0x217e2e48f1b1502 0x6162fc8abd0309 0xcb2441c35b0775 0x16ec71548958466))) (q (q (w 0xfce38183f2914b 0x22ae04481010331 0x2912365cf110d95 0x15ac50882d91e32) (w 0x243439087a10ad2 0x15b42ae87210ad6 0x14945998a249163 0x15742b4824d1162)) (q (w 0x22d608c85529163 0x1c84245824d0f41 0x18ae236862a8f43 0x1d62126c48b0499) (w 0xf4e39b8fd507a6 0x8c331879f043d 0x1d6210fc61d0c36 0x2d2230ec7571ab2)))) (q (q (q (w 0x1d5e47c890f0742 0x2ad4095824d1441 0x93641390ea8257 0x29ac30d86a90e35) (w 0x16cc481461b903a 0x10740df8b67020a 0x8843b882df0c36 0x23cc14083cd0296)) (q (w 0xefc482871711f2 0x1c6c3538b728297 0x186e36e83a70386 0x102436e8e910295) (w 0x2414330861b11da 0x23e4488840b11de 0x26aa0a5c3db196a 0x3ca230dcbd7163a))) (w 0xbdc11387b91a56 0xc4435686b705ea 0x2f7862a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,1805979735667294212),(6,119860593524869),(8,631419243840446822990715346996),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,71947000860293157122647744867849150484),(15,1261025489527685125),(19,68627642574071256218776735126068305945),(20,262470492037476336092465086485),(22,7674638256168252850309),(23,846777894210412596),(27,557135889089923028013420781701),(28,2080933),(29,106115556941876),(30,1333122118913024036),(44,67102725648525156399890567),(47,9076694405056833142919),(48,139103321989303),(52,3800421132487614677014),(57,9150485859658302169097),(60,4543754980432328064379527609065607),(65,109961364504713),(66,12886352016),(74,23295503728187505714020536721920342919033122922518),(75,1020090702294815356998461366294),(76,515044717463179285298995593348),(81,609136323133382041685091147919),(84,113260906021007),(86,130869171668525777130995720),(93,62871706577752443885592718),(96,14161658060),(97,163),(98,292182261426435133267654123539),(99,7464194160325571712986632149139500),(101,71115847932763770206471923401461334045),(102,35666890756857257301090326),(105,1121513967912951894),(106,1013431426018943109),(107,9408979022453853921468),(111,130870131137938629398536221),(115,15680187379546696720392),(116,1033125766064871882756),(117,19949194611137382822494212),(118,8191345248066774179987),(119,84122639949876),(120,86321663205428),(121,10537312390),(122,10000425012),(123,8117414155484079988869),(124,55617007907890002828402740),(126,84122639835188),(127,10268876852),(128,86321663090740),(129,702640711069343769),(130,66497340275413366634283060),(131,10000310324),(144,56826890376897407092906645875910033412),(145,9150301217023463555192),(147,6789117975588439728263),(149,9335169481426064302200),(153,9408807857625299656851),(156,74357461301979076927676551),(160,51509734987502575441508606129532452868),(163,309517050082199012590687264793),(164,9445854497302812344504),(165,7047480478460130828312),(171,9798992004),(175,77078245444448234050519202),(177,16710811720),(179,1153060609204125915),(182,99143871261569238289686598),(183,5172623584951930333804486771073181),(190,609124836788429574634028155030),(191,11806335077677747380245),(194,240188780772595860250367836180),(196,3914975527847423274356054047203469),(198,32946955232168386186657838),(206,103915459944500),(207,35561068079107432087209217391078809742),(209,140754468896987),(210,138555176222792),(211,62870636590030026458628232),(213,8486033757492134617136),(215,552184127567573824471785635976),(216,30528070408622418444886021),(217,37783211994024354503123024),(218,762646327728140965562447994905),(219,29319845686869884097708052),(227,864777999537676313),(242,9002857885867223064628),(258,631417429234187241342173872180),(263,11400619292548458135574),(264,548888),(265,631424986976000288374280937622),(266,213861857525859),(267,309520676343049933326802747423),(270,106113812078644),(271,59152998822036289212844369990027124742),(277,30528070408622418444886036),(278,563006585048571949),(280,5030641764152748960410517814575252),(281,95118829854772),(282,11544076341),(283,11544076420),(284,31133418915280302805082134),(291,77076658808251026444042385),(293,463918594066161671),(294,119997989111268247358480454),(297,30528070408622417975099412),(299,16980353230),(300,126455515504774),(301,3579060206902842671112),(305,9002839868169239298100),(307,3800421132487614677023),(312,138003474841748),(313,32038858770779428822024222),(315,202317320953929),(317,8458074325400159676511986035105811),(319,14020088505353087230043),(320,10537312308),(321,29319919527907518755242016),(322,102266259734690),(324,96725429056282854917668884),(325,117658012614742),(326,3726679187790869446685),(327,126034501461787381667758092),(329,1878069770868719652),(330,309503145738019844644566908948),(332,7708162438157717955229591945134102),(335,55011733089109426536095768),(336,9445800431014116835488),(337,130302598029444),(339,62871263752303636082950277),(340,517287690242321594003520894080182775193629),(347,1265564827779276817),(348,62871226944392128122421384),(350,309517048606315360509657128978),(353,40545186275558394884053733392129949748),(354,15385147560757058314260),(355,11363716796102272557061),(358,3813588059840100953665745122611838131057639428),(361,37783285731457754636795936),(362,4612014816936260214806),(364,1139537709519003701),(365,14020912673430744506413),(373,1157562008465842272),(374,465521675725584822268471689356),(375,631424382218050680967256342718),(379,487335527061643587385114881192299791220756),(380,37783285587324972227100694),(382,12282388532),(383,12550823988),(384,12013690932),(387,631425893780982409545748070559),(388,623993416772075996859885322293),(392,1387141674136010772),(393,122112982218899628302663733),(397,981897982155931678),(398,12986944724889437282336),(399,103915862663220),(400,103916265316404),(401,103916265185332),(402,846777896022474804),(403,1121500773102043188),(404,9002857885867223187508),(405,828757449729155124),(406,9002857882567748780084),(407,1711436585126035507),(409,3579060203603771187231),(410,1396149973036613654),(414,3800322047248498425878),(415,61964864567030738534408327),(416,235234904220529295845415395336),(419,4612208489315644702752),(420,3800466176181677580313),(421,855785096552431766),(423,9408960995957830770838),(425,2892073),(427,106115288719412),(428,101717107744820),(429,136901614297140),(432,1657393389731881025),(433,106115288473652),(434,37783211944483109334384672),(435,12886237208),(436,5131996863904376369832074265665568),(437,136901411913752),(438,1116998273120780341),(439,1116994424628510773),(441,130868618288730361081012232),(443,1121499673590276148),(444,886461786547796974848522444832),(445,106115557187636),(446,1540298698364862486),(447,292187098531855315663392735270),(448,609124836751513567388557918260),(450,9408879922918737567889),(451,29319845655344686706098184),(452,1153058409375260724),(453,138555176222744),(456,14905446628856040955950),(458,15089999660526313381934),(461,2535563674273743309084675524501529),(462,940933566386332929874429812744),(471,1121498024322269208),(472,309520072655047512639608119328),(473,106115557072948),(474,77378373727300121617735825),(476,56825417196149820548546612),(477,77078356174431381487894580),(478,77380440041896940131590327),(479,2007092),(480,139100905775156),(481,77078356151918331220361268),(482,869298643609600157),(483,77078356151918331220648109),(484,8458220415020029315552949557428260),(485,1121499673590530100),(486,851275997957562420),(487,1121496923536261172),(488,136904230830166),(489,348491518001465400756106920877851969552437),(490,42374172952919336915589312409745498173),(491,1135012671898640540),(492,1135011021691519029),(502,1139547059999326328),(503,9224241334949502181530),(504,477898356109135971996419629198),(505,77078356174464369454448802),(506,8523265057949247488175),(509,7121303503895436451997),(510,1612353544697692207),(513,631423775873361286408464285858),(514,1148524020133707828),(519,10367565622014466637846),(520,609140250887782074881311670324),(523,1878104956851757092),(524,1148518520964980788),(525,9002839868169843277876),(529,1098981674178469940),(531,232759023736076107085114449942),(533,35667370448773167937273921),(534,77078245480485829779923105),(535,1153061709319733421),(536,42373604926609097886983108837594243124),(541,5111771392894879038907413972549684),(545,1139514621251829812),(547,633902378470018916152197267508),(548,1010196854899879905402200621122),(549,37783433305411991298613273),(550,990912327699300404),(551,1148524020133584948),(552,3579091732649453518865),(553,77076142267887915081842740),(555,5030641753271088278661519348006964),(557,1459208065542299652),(558,1459221259950268420),(562,16912449560),(571,14942322109752514502662),(572,58337681405931764069900433),(573,9150553421901131186296),(574,8523301086194899755143),(576,1603350193733673013),(577,29319661187924843016134681),(578,4990047236500344315688311944822918),(579,126457260597399),(580,1035945575865442438),(582,12618104424505784590358),(584,77075810226505035684167732),(586,9076626847213594787892),(588,16644907207),(592,1022418281489924148),(594,9445872512247319167028),(595,15053020595190753755202),(597,347129224992730474656288945580729219186808),(599,37782953658532082238308398),(600,846777896962039860),(601,9445881518899636977883),(602,1387164214124494868),(603,14499438108649850052614),(604,2150158270771006118239077379776518),(605,9002839868168165466164),(607,77077101530108245583274134),(609,940940819941250617650820399181),(611,1139516820879081524),(614,9445872513900345000145),(615,11806208971389683367967),(616,262463237744594294381683556356),(617,40877614983828106289944744062851145801),(618,1157564209166524468),(619,66498668612138852926332980),(623,202317387915335),(624,202316515500080),(625,202317387915312),(628,1148557007965921332),(629,68726255165469),(630,869298643609600052),(632,547227834528895546174341185669),(633,6789203555527171481652),(634,1121500773101920308),(635,15385071001762416197637),(641,66497856883326622303944756),(644,12987070831176427577376),(647,604171565252549014224962224180),(652,51509978423461354364497504169739141142),(658,139101174472756),(659,36558009417785308485768611325489086597),(666,9150454357554480742416),(668,35062833729470457977372708),(670,37783211944483109334548540),(671,1878069770868981828),(678,1540282755446259734),(681,28412966809682178847457300),(682,11363757363134139375652),(683,19647258394216945212899348),(684,11843201538727830822919),(685,77076954032733892203765910),(690,1010265462141159845005101645856),(691,4612172460517820178457),(698,1121496923536334900),(699,1144024262353887285),(706,35062833729470459655233572),(707,126035128804232467466305562),(708,140754468184116),(709,995397782834733202),(711,3579060206902842753046),(713,9224385467181551575197),(723,307041169708493860410606764060),(725,1148554809747972148),(726,14832746653),(727,1107986675685154966),(730,123709890871453),(731,990907379896852532),(732,9076622339214444511284),(735,77075773283466846197825588),(744,262472306053458110236139733022),(746,144295842390971137499199812168315419279364),(750,1603350193733673028),(751,77077101530108795473338518),(752,136902083084312),(755,100615985537171),(763,990898031430934580),(765,3657725123997295453804159946385163409892196360),(770,1711436585126035516),(776,9408663727593414115380),(777,1884387),(778,4612172457769041109017),(779,628947897897719350260078379060),(781,3925101313739088668212658934113614508121653279),(782,9445872513900344737964),(783,631405037375439139094697246743),(786,59488125375526724659727945237533573190),(789,108203214782563296289038391),(790,14020088513050675093573),(791,5608481308422950846488),(792,136347831435381),(793,1391668916484759605),(794,19647332212727234408218646),(795,140202430685341),(796,633902377437019262421562548381),(798,8523220017003157962804),(799,77075441242078467832651828),(800,477897449488571743164013379608),(802,66497709259834436726456372),(806,4237626170582651432904893260144566382616428548),(807,45639901498305302726123528),(809,28412966787176825497002004),(810,38094991692897557402730144775817828058288905273394),(811,1333121019401314312),(812,106397573627091220791820296),(813,3579060203603771228191),(814,1477224663142137881),(818,1008911878036652085),(821,13134644785966536564809),(822,262470492037476336092465086468),(823,307042076661112988414421516332),(824,386283236050324936998131343384),(825,16913375404),(826,15906472108),(827,77078356043813246653898804),(831,5756073231430671646748),(834,126035128867268016761905172),(836,131407076245678),(837,517249969381982002508687944186045084901422),(838,3579091728798947942420),(842,36557684857128993526488914619855372424),(843,1657393389731881008),(846,139100570230836),(847,626472622282292606750177099964),(849,9334737104521325355032),(850,68009641239055924328562821),(853,240186664672854735527751106568),(861,1148557003939094580),(862,1112490274037334068),(864,73752592464708102165602356),(865,950360687451996212),(868,1148548762098712766),(869,111234383827305894330892335),(870,287220224957082512602662354964),(874,46527969929404910373749817134335336456),(880,29319919473868719394070550),(886,604170356326697856800236478516),(888,9408979012556504358964),(889,7121289979352054923316),(890,9408965499556786856047),(892,126458199482487),(893,117658012532791),(898,103366442246196),(899,138001260150836),(905,8523251546600273862791),(906,77380661164111953040498845),(908,16912425078),(910,240188780588128432159266676761),(911,5172564143276018035603335202086964),(912,121),(913,8120999991),(914,15089828501747556081668),(915,86321663098932),(916,1130504672546816052),(917,100616321048628),(918,77378373754327766762922036),(924,990907380232396852),(925,136354542321736),(928,9445881522748330090548),(932,963870386418819095),(934,1771049578256566239240),(935,633902376256387097212742672436),(936,983009019209995686307134906386),(937,711647910324084761),(938,202326044966977),(939,96723363592958178486386712),(941,1657385142790660173),(942,5192774760820757443078421294063766),(943,12618009843414641926166),(946,54504352029562670621589363099101954056),(951,1153061708313116862),(952,1351821),(957,1148539965200187542),(960,1103486374659940518),(962,117658012811350),(966,61146455422690468036405137889680211972),(968,1751936540138848260),(969,1148557009912299708),(970,1441205211435073553),(971,7379409246058533036055),(972,8191210140627843006487),(973,1751958533056086060),(974,1823994134176776196),(975,1842008532686258180),(976,139103322161225),(977,10920927395334150471705),(978,9224480056518695641235),(979,1148541614736023735),(980,3800452665382795665430),(981,176478864670768),(982,4543769842966944693432111093366920),(983,3350797),(984,3514641),(985,117655865311318),(986,1769972931565568044),(987,1540282755446136851),(989,9445881510652964102334),(992,3449113),(994,3514649),(995,3547417),(997,202317052379183),(998,24181209932196912868540424),(999,3547421),(1000,3383583),(1001,1148557007093506231),(1002,2150175606465101724096830399414301),(1003,9297843639466133823521),(1004,2398315440155648008200),(1006,37782510923150869070585881),(1007,4990047229548098434626918186107015),(1008,2150158273491089243907087965470759),(1009,14020088513051010891868),(1011,2535603292888878156238792583053332),(1012,113260906135695),(1014,3547433),(1015,14352044320389790793794),(1016,14499618272979467206722),(1017,1783483730447679532),(1018,14794766178158820032578),(1019,633902378359595186575514108066),(1020,1842030525603495980),(1021,14942340130748496445506),(1023,175934544551968),(1024,3121461),(1027,2693440828436576935956),(1028,123622995624126565484593177),(1032,3547447),(1033,15237542086271478456399),(1034,14462535618802949144606),(1036,9408965514402811355326),(1042,3547457),(1045,3252551),(1047,29319919473868721944240153),(1048,1130507421997170850),(1049,1013429776952729733),(1052,1661872247864344584),(1053,1445708812874547232),(1054,3514697),(1056,10920927395334150545433),(1057,126035018231867610875183154),(1058,29319845686888028522807328),(1059,3210026235788670476296),(1060,583945312973940147264935068014817856077830),(1061,8389599335),(1062,4612140935870990065712),(1063,31133418946813199529541654),(1065,3449175),(1067,3514711),(1069,11437512807084491972630),(1071,2535593389368157981768329250201625),(1072,77380440041904638726308024),(1073,12618036865013211799574),(1074,1878069770868981796),(1079,3514721),(1080,4783680003882639405619235282971340653503627282),(1082,14631420108),(1083,292170473846215007778004713480),(1085,11990861078954968186946),(1086,15532901667780881588322),(1087,3481957),(1089,9408979025199075967028),(1090,7464194160325460987491691713216556),(1092,35667370448773167937093670),(1093,3481959),(1096,1396163717401862163),(1098,73751411773999945809436724),(1099,684627416702812184),(1100,262729560241413001934077090652983817019532),(1101,10330469445491778330632),(1105,3481969),(1106,7564011834922329342097),(1109,66497856775238581174181940),(1110,1008886589873487968),(1111,4612149944718371233828),(1112,139103321989175),(1113,309520072655065530336719372324),(1114,28412966809694823700963348),(1115,12101501009351378804744),(1118,69822587354720235020370070),(1123,8377269068686499480202566817071126),(1127,1711436585125765173),(1128,77078355922229802355146912),(1129,14056914436754229215254),(1144,8301958157414907936913),(1146,162730271252497),(1149,626464157218677831915835392145),(1150,1878056574514593845),(1157,12987070831177568067609),(1163,1261043631469527057),(1168,419247152002633912475140212974032112369668),(1175,255944016192933682284735817875106930245337399871873046),(1185,711649014467035166),(1196,633883637574137173534135525521),(1198,232759023736076107084845989908),(1201,77380661434360918045065336),(1202,7895918115861831000198),(1203,309520675531379683284700364822),(1206,9335178530957926088861),(1209,307041169708493862060008423452),(1212,9408879910273146044591),(1214,77378373745327715944538272),(1215,3579082721602243395592),(1216,1441187618913198097),(1217,13023964331421091987516),(1218,1585320401457348681),(1221,14942159953224739758086),(1222,8080520668986331078804),(1223,255041944922882352690147565590),(1225,436900842579345425),(1226,15237402456538739040278),(1227,131402243891334),(1228,1117012568181407864),(1229,74357756485899307659485362),(1231,22065478896266235223351304),(1233,14647043593583743614985),(1235,15237447501881062907935),(1236,4612122911576070422557),(1238,12986944728738600034321),(1240,1491011),(1241,8389599319),(1245,2693517401724668813332),(1248,15237474527328594223135),(1253,631408966642751471642056114308),(1260,15385147571205036466236),(1265,9150409303414520447096),(1267,5192928283823149576956596672807072),(1269,68726255222837),(1271,15237506057473788264470),(1273,1711436586065633340),(1274,1441205211435089937),(1275,1148541615004549255),(1277,1116972980930379896),(1279,9408979025202230313134),(1281,9445872513900345000140),(1295,77078282306397989200248994),(1302,1148557008301383839),(1308,9261301457382376915087),(1313,69521425837985653746557078),(1320,631418941572030871144412455062),(1322,53803323994527478711566364),(1326,12618036868861838114889),(1327,626473226892776309469433274421),(1330,711652309847171095),(1331,6383316631413488566420),(1332,1148524020670759074),(1333,3416421),(1335,554659404659050867546205044872),(1336,1585320400316006429),(1337,3383639),(1340,3383607),(1342,292172589650934328110566522900),(1343,3416445),(1345,309521886338974382107604516944),(1346,619045282396224069032445927478),(1347,15638249545),(1349,544759509646406076895413289100),(1350,35666780058348179494699027),(1351,1540282755446104086),(1352,6936696433976968110220),(1353,1148557009912430812),(1354,1153061709319864540),(1356,3121521),(1358,11363757328498918924313),(1359,11363568183911840456729),(1360,33249039036551113044525088),(1361,12618009843414641926169),(1362,436889299250749445),(1363,31133418915280305019854873),(1365,4503172830366779974592985813885070),(1366,13208400242012121243718),(1367,544751954487240799467821211788),(1368,19647332181191590783664148),(1369,105561169920064),(1371,10268639304),(1373,8053653528),(1375,9408979022452780179644),(1376,9150310206077084893214),(1379,141303955292224),(1380,3568289390562598732611920067987327424508715033),(1385,141295566651456),(1386,2393579378500882581724951430348822),(1387,89471357796394751366332422),(1388,24181209932196912868524040),(1389,9408668240540568117398),(1390,292183169190877664491052728342),(1392,29319919505397218072068104),(1393,3579091728801162821664),(1394,202317388062737),(1395,631405037375556232685008658455),(1397,9408970012505484394658),(1398,3121511),(1399,84122639171612),(1402,9408979023553500029150),(1403,61151627840759842286550525659614412832),(1404,29319845686892427106058265),(1405,1855536379099480096),(1406,262470492037476332793191841836),(1408,136904230830152),(1409,8121139301),(1410,15385147566807593812028),(1411,77380661164109754017243289),(1412,9408695262688423854230),(1413,9408852893621573304462),(1416,1711436584051908637),(1417,633902378470275654318923940002),(1418,3579060207449779937300),(1419,105015844151461),(1420,3416373),(1424,1148522920622260386),(1426,1098999268512260244),(1427,1148557009912398008),(1428,1387164214594297909),(1429,3383655),(1433,140204712927420),(1434,5608368697541545656344),(1435,5829873724570430832665),(1436,31133049903827740552118294),(1437,29319845718411576177057817),(1440,1157562007794753622),(1441,7464659669004569897140990215847944),(1442,1878069772278341724),(1443,11843332145867213127700),(1444,175926223011872),(1445,7895909108658213396501),(1446,228702781145120),(1447,4058770120714012196896),(1448,1121498015665127448),(1449,42540468498610616175906491167111872696),(1450,633902377326298265033976938658),(1451,2531625),(1452,13577366643733887983633),(1453,12617996332615759814681),(1454,12987070831176628543513),(1456,2629929),(1458,68009641311112967805321352),(1459,711652310518341665),(1460,3449161),(1461,29319919527915765965029384),(1462,29319845686892427106058248),(1463,29319919473868721944264712),(1464,1148555905367113890),(1465,309521886338974364513270726688),(1467,2398346963153747886088),(1468,109961364504585),(1469,57429880105957135337283726),(1470,6247616059698611166873592529346613),(1472,3449129),(1473,3023145),(1474,202863116861476),(1477,8523224525002509590663),(1479,77076142290422408846508185),(1480,309521886338924839761984585760),(1482,1116961435118215221),(1485,1139514621251829917),(1488,1873550777609060384),(1489,3121495),(1490,2810167),(1491,1333121018596032550),(1493,616568495512473054213994610712),(1494,6937188265686194419643231341428758),(1495,309520072655047512638869700640),(1496,9408965508355497320607),(1498,1585320401322975264),(1499,1711436586065240109),(1501,29319919527919614054105110),(1502,3579060201952221798408),(1504,28412966863738020437475350),(1505,28412966809694825110355993),(1506,31133418946815949248544841),(1508,2951807853052454813704),(1509,3578997151559720419336),(1510,53199193175658590463164552),(1511,140200686117036),(1513,180876911181872),(1514,633902377326338797979305238685),(1516,1585320401456799761),(1518,1787965337157812228),(1519,19647258394216945212899336),(1520,77077212197062438848536726),(1521,109959552278600),(1522,1261061223655587857),(1523,12101528030948740333593),(1524,2629913),(1526,1477234008990990344),(1527,1477234008990990361),(1528,7261734061884462672133292884287558),(1529,3547445),(1530,58491711198742370810111272033871667220),(1531,1333105625097617433),(1533,15237433991081509568534),(1534,14610298737421724516418),(1535,202863116861448),(1538,3023201),(1540,3984933619668022067232),(1541,141303955292260),(1542,12101519019901194911749),(1546,10330505459994743455761),(1547,1333121019401379878),(1551,36557989103176568615828316027817656456),(1553,3481929),(1555,3578997151559720312852),(1556,109960827248721),(1557,1008928926440464542),(1561,9335178504568707457172),(1563,864776896871931929),(1564,3481897),(1565,2433305),(1566,1396163716932059143),(1567,77380587498732847067537556),(1568,29319919505397767626555414),(1570,19647332181193240051105812),(1571,140200551833772),(1572,11437373174605322436639),(1573,9445881522749001547966),(1574,633902376256405123706014400657),(1576,16912687228),(1577,9408771818932743168154),(1578,963857191877664901),(1579,1612345298226176079),(1580,18135842811238431282331656),(1583,66497856833787026402869393),(1584,17047691336),(1588,202318528774189),(1589,66497856775239681491214470),(1591,7674638256168252850185),(1592,53332085735449),(1594,881497936505247464562423439365),(1596,77077323035185856701276317),(1597,98530332314965985953374214),(1598,846808417636857832456608858151),(1599,77380661420849020926410911),(1600,309521886412770368900701847590),(1601,33249260460539738727956502),(1605,15237474527328594370598),(1609,14020088509750731038780),(1611,609136019573626447386241278105),(1614,5172631016822336345951229082615961),(1615,59378527404049),(1616,2398292923256754323473),(1618,486432742637248529),(1619,9445881518349948297423),(1622,633883637721715641268445642897),(1624,9408708773487305965734),(1628,37783433390988083417710640),(1630,463926290647785494),(1634,9445881510652964200638),(1635,262474118556631218402674139167),(1638,108203214782563296289038374),(1641,77380661434325732129390767),(1643,15089733919009360986118),(1645,9408965512751395758175),(1647,1333121018596032520),(1649,66497856797758229383905413),(1650,463918595073040409),(1651,105564995960997),(1657,6494006103054195196039),(1658,109960827043889),(1659,67798660490775583349769749641025552413),(1660,3925075450783618357533252707112160277534130180),(1661,16913465468),(1665,12618104419006816657427),(1666,8818548029330207408160),(1667,9298059818841827450941),(1668,486442088486084625),(1669,40877493286893093070546677368456577159),(1670,633902378211913112409670434975),(1671,12618036865012607426579),(1672,950363987329343654),(1674,12986944727637813633049),(1678,15385147566807594008612),(1680,9445881522747390484639),(1681,855785096552194183),(1682,1153061699789250623),(1686,106115154288692),(1687,202326179414064),(1688,9408978994412750373017),(1689,37782658542159797328248864),(1690,869296994543485073),(1692,15053020599039849799746),(1693,11879620740),(1695,1261025489796145157),(1696,631425893781112969950113751062),(1698,479138177808791629520348145693450481958940),(1699,3579060207452598558745),(1701,3023129),(1703,138555176222816),(1706,106115690315806),(1709,8117414157133615865989),(1710,2081016),(1712,1265571975679049776),(1713,3726535066004113006600),(1714,67102393472023290447011975),(1716,1612345298024710199),(1717,77380661434362020106969276),(1718,1153060609606557853),(1721,136353871233096),(1724,2804229396311583113222),(1725,287231407963658335234835030038),(1726,11437445232199360462895),(1727,1585320401323008032),(1729,108211479504872670568833097),(1730,1261048029985841174),(1734,14020088509750529458235),(1735,14020088509750529450013),(1741,10330568534580795744276),(1742,9408965514403885097150),(1743,13134604257418516668484),(1747,1382790498151249048521751127997607798269591556),(1750,1098999269787467924),(1752,1477224663142154265),(1755,67132261031769992436841700808414363654),(1756,108312969494662),(1757,1261048029985841172),(1758,11806479192865621934111),(1760,1333121018260299781),(1762,154484605239304),(1766,136902083346496),(1769,29319919473868721810046984),(1770,8264573720276410548248),(1775,1932097572630560800),(1784,1117015866313211991),(1785,2941239),(1786,14905446623357811671084),(1789,1771058585455820980232),(1791,111234678907652679548665902),(1792,1657393389127729200),(1794,77078245480477032680317118),(1798,557121078272726585324201902213),(1799,743153318653796369),(1800,9445881518900173586555),(1810,31132238211059700178616342),(1813,66498484090639526938181777),(1815,12986944721041146249247),(1816,14020088513050138124341),(1817,309521886338974382107604000793),(1819,1035950524204638342),(1820,77380661434355418943291554),(1824,12618126954048994861078),(1827,1657384043010195473),(1828,13208400238163494821961),(1829,1661881594988331040),(1830,4058720595962860273696),(1831,20771581045703950444968154482511970326),(1836,8121122903),(1839,12986944724889504325663),(1840,55616491367525793297211525),(1841,52896666541324006669254792),(1843,62870636553997930703454343),(1844,74357424264358697190703278),(1845,140204712665245),(1846,3813588059840100953665745196412329075820142596),(1848,33249260510085932839911446),(1850,16712016102),(1851,1148557009912316094),(1854,477902286077402023408285507729),(1855,1396163716931960851),(1856,126455716831366),(1857,1855527031841275912),(1859,13134604257418516668452),(1861,37783285731457754636484630),(1862,37783211944473762277589024),(1863,1648378493358686247),(1864,68726255263797),(1867,84628017354219986402648089),(1870,1585320401456848913),(1872,29319845718422571293335581),(1873,8389599350),(1874,9445881518899099820187),(1879,13208332683068834390071),(1880,9445881514501254660255),(1881,1139548160517439645),(1882,2924853),(1885,1148557009173881015),(1888,35062907538964753838374980),(1890,77380661420850670529659086),(1891,11363757332347545362452),(1893,77077323026172059369865375),(1894,9408852908469007302810),(1896,7379161553578062700611),(1897,1144031963700273247),(1899,1585389670891126816),(1900,12986944727638752878617),(1901,8121000023),(1902,136353804632183),(1903,9408708772936409096342),(1905,15237474527328594370615),(1906,9408663734191356371094),(1907,9408965504507206557855),(1910,981897982155882520),(1911,15237433991081979469849),(1916,16040902799),(1917,633902378470284662617622954104),(1920,14020088509751603241019),(1921,2150158273491163044391430960373764),(1922,6493907013966452818001),(1926,1941645),(1928,202315508604967),(1929,9408965512753745240223),(1932,463918595274367001),(1933,1585320401457225760),(1934,136347495612440),(1936,8053768216),(1937,9150292209824074612856),(1938,2150098842092411620113823582699524),(1939,86441664369572614550757395),(1941,117653515968549),(1942,1148557009912447198),(1943,1657385142522028080),(1945,1008926177124515936),(1947,122113314174702019414515744),(1948,12101501009351378804804),(1950,16644243480),(1951,9408852910117267636248),(1954,262472305979671133941301526556),(1955,119687567288493311217205314),(1956,13578452015094321250382),(1958,11437373172956055117849),(1959,9224480056518695600277),(1960,9445746397715199426717),(1961,262474119257666047147497807878),(1962,2150190460839210870385627984396327),(1963,262474118076966323544475885574),(1964,1396172513494884405),(1966,4990042272347147856988088348958871),(1968,12101528030949210136644),(1969,3726512549107098583048),(1971,15237433991081509568537),(1973,1477288985042165785),(1974,9408708772937214402710),(1976,10330613578273650843665),(1981,11806353092076257017881),(1982,309517654397566396360810561565),(1983,1333105625097601049),(1984,33551602663459632861003820),(1985,33551491928950896100589612),(1989,6003845802398177097205290543136772),(1990,1387144422915153940),(1991,13578136763118928650248),(1993,9408695262138332397718),(1994,74960780054225078624641049),(1999,126455515504783),(2002,1148557008100139191),(2006,9445881521098123124919),(2008,9408708772937214509209),(2009,435579043755355389315240166094248790573088),(2014,202317387923521),(2015,14905446628856175190060),(2016,35666890761360860283920409),(2017,144295676237479092629783422816950273032236),(2018,1477236209624883205),(2025,1657385141381210181),(2026,77380661434359820144066734),(2027,59243416400319521383055493),(2028,14020088505352482988085),(2032,13134604254669603110948),(2033,631424986385772028161695146137),(2034,1153061707239112815),(2036,1603350193599184932),(2038,5608458752490387791896),(2040,3800484190578979282969),(2042,860288145685758111),(2050,7424129473428275626161102909792309),(2055,8264965591174996852832),(2056,4503148070659668846165739286274198),(2059,9150409306713055330424),(2060,31133566489237843035340822),(2061,4058720597062371901472),(2063,1950114168351137830),(2067,9150598490336890331256),(2068,84628386433217747979804692),(2069,9408956492908697215096),(2070,2150175607069896720337864199553028),(2071,3023169),(2073,3800466176182080241686),(2074,1157562008867749952),(2076,262470492037476332793661702193),(2077,1013431426018943123),(2079,9408965514402811355295),(2080,1441187618577834016),(2081,9408965512752537133215),(2082,8486204919017993150497),(2084,5172633493308243056721180897829014),(2086,309520979644560129890420490272),(2087,32038895686789422534418462),(2089,28317910111547137574119073653030055515311594217494),(2090,1010265461440143036158560649282),(2091,1585320401322582033),(2092,8523220018653901873302),(2093,9150233644879191466009),(2094,9408884439712303341743),(2095,126456051982423),(2096,262474421489161483201370275844),(2097,1657385142521823249),(2098,3984857043629741932592),(2099,436900845264027665),(2102,12986944719391476154397),(2103,122113314174702019078783005),(2105,77380587507724103134396444),(2107,4058770138308480204832),(2112,9408979022452780179613),(2113,136904835907737),(2114,62871263855894124295209100),(2115,1477234008990990353),(2116,9445881522749001294014),(2117,1914090321282146352),(2118,1261061223655571473),(2119,67405252188283597323616392),(2120,633901771793477301443161743505),(2125,131407076245671),(2131,168797668150216573936684183444274720972806),(2132,41210530509533317509903960959219826808),(2133,8264843959344669401113),(2136,1261055726567235591),(2138,3468379739159299039239),(2140,71334740861516989099909265),(2144,74959046177398833338679416),(2149,702645111263600673),(2156,1144000071621419033),(2159,136352931709024),(2160,8296352314546926130891102370185220),(2161,1585388571379441696),(2162,77078356151939224357576866),(2163,1441187617906622493),(2165,99143871148963304418385990),(2166,1333091880531075077),(2167,14905446628856040898589),(2168,14905446626656480772125),(2169,11363716799951167463444),(2170,108309143691281),(2171,10330505479785952755729),(2172,1010265461440143036156815343645),(2173,16644833376),(2174,16644489270),(2175,16644571200),(2176,53171269989667405922270528087676682269),(2178,77078356052819889910890526),(2179,446468079699696563647250176208109058965570),(2181,15089733919008555704326),(2185,9371846809432397373465),(2187,35666780058359724836593683),(2189,15237506057473787895815),(2190,10330568511489306730504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5628b81d90bfd 0x1ab6072806b18b1 0x1b7669a81f30881 0xb848468d4b1c8d) (w 0x22c403089b68e37 0x6d43198a188eb3 0x1e1448080011436 0x240450b8c710e2e)) (q (w 0x18ce3ac87170f0a 0x18cc4db87090291 0x4374878301a6 0x289473a8b268293) (w 0x197c54946338002 0x3cac37383690b0a 0x1e140008a1b1432 0x14440a489cf0e2e))) (q (q (w 0x1e1448081e102c6 0x28940a489cf0e2e 0x1f0a1b4c63306b6 0x201c0aa86232116) (w 0x78416f8077184e 0xda42b58a168c67 0x1d240e4809486d3 0xfcc2ed8a19128e)) (q (w 0x1e1448086e912e2 0x5244e78a250e2e 0x2562d88369136e 0x31c45be8b57182d) (w 0x1e1448086e91432 0x28943ba87370e2e 0x273c0008a1b0486 0x285c1b489b70292)))) (q (q (q (w 0x5642024095812a 0x3b743d987848293 0x273c51287170292 0x34b449241498f0a) (w 0x21f432041598b42 0x1be43f183f5117e 0xbf436f86a70d52 0x3f433081591606)) (q (w 0xa2c69884531446 0x5144b886fb136e 0x273c1b18a190f0a 0x5262098a250292) (w 0x5220acc6ef0785 0x37cc6b441498ac6 0xda617f838c8517 0x114e4fd81231ac9))) (q (q (w 0x10e2320c0390de5 0x19041b183ff1a76 0xa9a36fc6f303e2 0xbfc383838d035a) (w 0x1a6c47385350a02 0x3474434889f062a 0xd8c21c82cb0b42 0xa9e51d866103e2)) (q (w 0x226444f8e4711cd 0x198415389310792 0xbc01a8a3b02c2 0x8641108a2f0dbe) (w 0x314421c82cb0de6 0xd8c1ff843d0ef2 0xca2153c64103e2 0x12c21e4c6bf0da6))))) (q (q (q (q (w 0x420c2d546df86c6 0x19847be46f98002 0x28ec28b82e118a2 0x80c49888e702b2) (w 0xbfc4be81bf03f6 0x52415389510b92 0x8141b186f9145e 0x2e820acc6f30432)) (q (w 0x17240e285a11a3a 0x28ec3308a2f0292 0x63c2c585f68df7 0x1dc437d893103f6) (w 0xa9c4a886f30442 0xc0437c815915a6 0x864102841305fe 0x5661b184b10de6))) (q (q (w 0x81662889b30291 0x56436f86c50786 0x3a8a0acc64106c6 0x149462885431dba) (w 0x5240ac85730433 0x18143308a3a854f 0x26b417fc86914fe 0x239c2d085c90603)) (q (w 0xa9c517893112a2 0x2c1c22082030ae6 0xec1c7814906c6 0x29a42b6852518a2) (w 0x80e0ac821d0766 0xa9e2928ea318a1 0x168418043c382b2 0xf0c517893111ce)))) (q (q (q (w 0x5242a185731dba 0x1494628803b071e 0x17041bd8d350ada 0x13b410182bb0ede) (w 0x5641d9821d14d2 0x3b747518a588407 0x149462881490a86 0x80e0ac82030ae6)) (q (w 0x26e4180c7011d45 0x28cc3be8a2f0292 0x1494628856d0406 0x3b74153437b82b2) (w 0x80c0a485430efa 0xbfc2fc42a782b2 0x24c42e485a1038a 0x5243be82a712a2))) (q (q (w 0x1494628803b071e 0xa9e1bd81590406 0x80c2b685730f11 0xa9e0ac8525054e) (w 0x8660a4821902b1 0x28ec31886611165 0xd8c30684a10442 0xec49885a1071e)) (q (w 0x8640ac852518a2 0x28c05a88e685ff 0x29142b883150e16 0x1b8c14982c310d2) (w 0xc7c51d87710976 0xefc1c785430442 0x291218fc9310b42 0x1e4757864b090a)))))) (q (q (q (q (q (w 0xc544738ab70ae2 0x22e44618b2b10de 0x150c51d86610c0a 0x24c42d089c3071e) (w 0xc7c35e87292086 0x80c219843505fe 0x52401d852518a2 0x296410e84ed06c6)) (q (w 0xa9c0ac856d0432 0xbac10140798ae6 0x522101c56d00f2 0x28bc2928c510602) (w 0x1e410189b902b2 0x149410240798ada 0x1d7c4a8420382b2 0x327420284190212))) (q (q (w 0x81617e83630292 0x8662d085731261 0x42411d90191475 0x1ac452c84051f62) (w 0xa9e03c82fd0292 0x22e453982050071 0x8741c782a70e96 0x86403c872b077e)) (q (w 0xec2928c510406 0x5260a4846d02b2 0x3142102c203156d 0x5642b985250c62) (w 0x15cc52281490406 0x56410e84ed07ea 0x80c03c82fd06c6 0x80c2b98a2f040a)))) (q (q (q (w 0x206203cc0ff0ada 0x2f220a4c77d13ce 0x1e1c17541598486 0xeb42d086048407) (w 0x8661628868840b 0x2fea10ec16517f9 0xd6424842a7823a 0x2fa46c242eb825e)) (q (w 0x286a17fc1e1083e 0xcc437f8edd0002 0x22403e80b48603 0x4b409282bf1286) (w 0x311c2488c97069a 0x1c3c17e819d079a 0xbf425883590832 0x19fc20c88cd06b2))) (q (q (w 0x398a18ac3670662 0x225c31f80890062 0x18bc09883cf0836 0xd6c27a8327069a) (w 0x102c38782fd0dd6 0x2d9c46490cb1e7a 0x76c0e881e3062a 0xc562098367037e)) (q (w 0x243218fc84b1219 0x28b4232856b1d46 0x241c09d89010dfa 0xd521b1c3151206) (w 0x176c20583631486 0x240c38781bf05fa 0x148405d4363862a 0xcc45d5831e8177))))) (q (q (q (q (w 0xd4218fc9070e1e 0x52c12c890d06b6 0x1c3c17e831f0812 0xd6c1488d0a863f) (w 0x674046890d0796 0x1c3c17e8b210296 0x6542c887728523 0x16d4344801313ee)) (q (w 0x23405b851d0a42 0x4a0cac05700a2 0xba45b280bd0a3a 0x2dc4142836902e6) (w 0x15c12783cd032a 0xc7c148835500a2 0x104c1b3870f05fa 0x1824259419591da))) (q (q (w 0x2f44fb851d0026 0x16440af429196ca 0x2a2c4fb82750576 0x2cc29081050322) (w 0x3e14085b3001e 0x13fc0af873d0025 0x23c4fb82e90576 0xa4400780b7011a)) (q (w 0x174027800f8e1e 0x104c1b380b380aa 0x734464819511da 0xd8c47781c3166a) (w 0x9d60df83151206 0x6740468a9105d9 0x174c0af429184f2 0x14742908eed0e7a)))) (q (q (q (w 0xba405a80b70576 0x13fa176c367016a 0x121c28e85d90d0e 0x3b342b483cd1dda) (w 0x33c06885b30326 0xbb40478089112e 0x15a404042ed86ce 0x157462a40819206)) (q (w 0xa4448182ed0102 0x2dc40508eec8103 0x175c0af82ed8e7a 0x57a18fcc550d4a) (w 0x33c47882ed1e7e 0x2044cb831f112e 0x65413a862f0522 0x240c2098367037e))) (q (q (w 0x70c4768315166a 0xd8c47781cd1192 0x6562b689488103 0x20420c83150386) (w 0x65620c819484eb 0x39a2176c56d0101 0x2c8464b834d179a 0x3ec044829100fa)) (q (w 0xbb449388df115a 0x1c3c17e812d024a 0xd6420c841306ce 0x20413a8195039a) (w 0x582096c1bf062a 0x184412c805115de 0xd6413a812d0b72 0x20638781bf0102))))))) (q (q (q (q (q (q (w 0x102c0de809d1f3d 0x40c4898a550bb6 0x7240df82fd0662 0x254a081c08103aa) (w 0xc6a096caf51d46 0x4b42e985d90176 0xb0419389510dee 0x9647408409057e)) (q (w 0xbf4528894d0e1e 0x16cc39381988177 0x3e4c590819d011a 0x24e43a981bf0176) (w 0x72417e810314a2 0x16cc08240bb8102 0x4165908409011a 0x4b617e8a511272))) (q (q (w 0x17c0288057001d 0x24e405d812d06aa 0x104c17e8a510ea6 0x2040e4870f037e) (w 0xc9c87d400f8206 0x78400789490816 0x134a007c0810392 0x1afc503815f0b82)) (q (w 0x289c05a84bb00fe 0x964195899b013a 0x1c3c17e83451d02 0x4dc2058a2912ea) (w 0x285c80780890202 0xf3444a405f8276 0xd6c87d40bb8c7e 0x1c3c17e805f069a)))) (q (q (q (w 0x249c46f89490816 0x182c26585b680bf 0x2ea081c00d01aa 0x1afc36881030d0e) (w 0x2c2ed8c7f1d62 0x383404240bb8202 0x18fc28780a70592 0x2c19682330062)) (q (w 0x1fc24341038202 0x2144198e0d09fe 0xf3405382c918a6 0x176c35f87610206) (w 0x180c0cc40858016 0x410c31f83cd0122 0x104c080800b010a 0x6fc2ed816f0176))) (q (q (w 0x118c33984da8017 0x20c01f40858126 0x40404285210996 0x67419085690126) (w 0x3406a80930332 0x28b417e83450016 0x4c40ab816f0202 0x17c2ed870f026e)) (q (w 0x7840e481d5001e 0x6fc040814503ba 0x62c2db400b8816 0x1ca41e481bb1b72) (w 0x39a45d882bf0da2 0x404005834d1336 0x102c09b813102ae 0x17c38782fd0bb6))))) (q (q (q (q (w 0x7840e481d5001e 0x2e0df808103ba 0x1a1c27f8569090d 0xf342ec851d0142) (w 0x23c40c98ecd0636 0x250c4b280cf01a2 0x24e40598c551272 0x1d4c2ae84130b66)) (q (w 0x754007805f0016 0x5140ee81e10392 0x24c2005c1bf0102 0x249437e856b1d46) (w 0x244c516813b1266 0x3c02f800b1256 0x7740f081c903aa 0x2492005c1bf0102))) (q (q (w 0x75449889331366 0x360058001145a 0x243423289b31201 0x4516800d001f) (w 0x3b9c218400d8016 0x18143988595007f 0x1b2202fc66113e6 0x228c1b08b430cf2)) (q (w 0x17c46288c10fda 0x1984508864b00ee 0x239c1ea8a3b0ad2 0x30c38782df1366) (w 0x1c4c2ed87270002 0xfa02fc2fd0816 0x18dc419803704e2 0x176c47480378b66)))) (q (q (q (w 0x1c4c393805f0186 0x104c516840b05fa 0xfc01b88dc807f 0x34393800f03ba) (w 0x4ec09880c302ae 0x176c2058713145a 0x6fc20982fd0252 0x2542007c00b0002)) (q (w 0x2c00081c90e42 0x26cc59a4037801e 0x401b890d1202 0xde0bd85eb0016) (w 0xa1430086031d49 0xcac01a8503031e 0x25e40ab80f9079a 0xdc1ac8b8b01f6))) (q (q (w 0x1c3c0df82fd0186 0x299c19240358016 0xd0c2048b21079a 0x2a443b88324806f) (w 0x32417e8979079a 0x17643b9403f802a 0x64c35f903b0d02 0x126431d405f8a1e)) (q (w 0x43b986c9143e 0x3fb44774081802a 0x176400b88f1038e 0xf3434180810ba6) (w 0xfc1a2805f033a 0x32409280cf006e 0x104c17e8035002a 0x3c005870f037e)))))) (q (q (q (q (q (w 0x7540e188ee802f 0xd459b88ec806b 0x3c00b856d006f 0xbc30382b8802f) (w 0x25e45aa83cd0a06 0x1dca01fc08905fa 0x3542c586810e7e 0x17e04488ab031e)) (q (w 0x1cf450f847f10e9 0x17c1e686830ee6 0xa4401fc03f068a 0x18bc46486a50296) (w 0xd9c4868897166a 0x6fc20981c9039a 0x17ac00580010e1e 0xd409e81350bae))) (q (q (w 0x3c00b812f006e 0xa44590803e806b 0x250c3a981010d4a 0xdc01a88ef1272) (w 0x4bc2eb8135027a 0x6fc209800f002e 0x240a007c00b0e1e 0x5e5b389490392)) (q (w 0x285a01ac12f0276 0x7845178a271db6 0x2c00780350002 0xd600580011e7a) (w 0xd64061897909e5 0xd600582fd006a 0xfe0ed81d11225 0xfc6ea81c3124d)))) (q (q (q (w 0xcc40a28419007f 0x240a02fc035001e 0x17c040d0cb2156 0x32007c00f006a) (w 0x3601b80810aba 0xcb406a86bf0425 0x55c04882330332 0x40441e6872702d6)) (q (w 0x3b942ed821b0372 0xbf4205871320b2 0x5c44a140358e1e 0x66404682851156) (w 0x1c9c1e685b30326 0xde49c825504a2 0xbf401b81051f25 0x3c01a89390ea6))) (q (q (w 0xd600581c9037e 0x16cc1df85690d81 0x52c1aa8251079a 0xd41b3890d166a) (w 0x6fc20982fd0bd6 0x2c00780010e1e 0x3bb201ac00d02f6 0x232412384310b76)) (q (w 0x5ec481862f03c6 0xde00b81bf0bbe 0xee445681011149 0x237c123808d1e66) (w 0xf3401b81dd03c2 0x3b942ef821b0c7e 0x5c205871320b2 0x6fc17e800d006a))))) (q (q (q (q (w 0xfa006c00b001e 0x51417e833109e6 0xd64061863d0832 0xd6005800f001a) (w 0x180c0bc8ca72075 0x19142088a670b52 0x106438780fb01f2 0x9e4061863d06b2)) (q (w 0x250a01bc6210b7e 0x3f407780190386 0x641df84108033 0xd645c58035006e) (w 0x2c007800d0832 0x6fc20982fd0e1e 0x1bac38486168017 0x2c01c872a801b))) (q (q (w 0x3c0058910801f 0xbc706818e8033 0x78446f402f8112 0x78c48140359192) (w 0x2c5c679403783ba 0xf3404688ad0796 0x3fd4200810101e2 0xc9c0068351092a)) (q (w 0xbf44ba8a2f0e12 0x33cc69d83ca807f 0x40431783cd011a 0x341a884951fea) (w 0xd9c4868709064e 0x104c17e803f03c2 0x1c840bd800b037e 0x3c01b8035002e)))) (q (q (q (w 0xc4731834c807f 0x98c0448ff5079a 0x1c2402fc41b0652 0x243431788970dd6) (w 0x20e0bd82fd06ce 0x1bac384810100bd 0x7844ba8a2f201e 0xfc09b81310106)) (q (w 0xbf400b8037006a 0x1c8400781bf0826 0x148c2da8526802f 0x404016851d0a42) (w 0x4dc15a8157013a 0x12ec05b402d8262 0x405c81381010112 0x344436387090b26))) (q (q (w 0x274016834d0f02 0xba016c2fd080e 0x4dc1e681570202 0xb601680c30262) (w 0x5c01681c912a9 0x244439081bf0016 0x23aa00bc00f0016 0x5c00c802d83ba)) (q (w 0x2c01640178016 0x2434140800c8033 0x1c84007800b0032 0x1dc405a4019802e) (w 0x55c028805719ce 0x3c408081bf0826 0xd4424a83cd0796 0xbf4384800d0b5e)))))))) (q (q (q (q (q (q (q (w 0x296400c80170016 0x2432006c00b0e42 0x436200bc93103aa 0x2c488800d0016) (w 0x2c6ae400d801e 0x2552005c00d06b6 0x1c844a8835b0776 0x35aa006c93912a6)) (q (w 0x7dc765400f8e6e 0xb664983648033 0x40d2017c7010601 0xefc21140358002) (w 0xfe3bc8740806f 0x3982028c00113fd 0x7a419f405783f2 0x20e372855480bf))) (q (q (w 0xfca042c6ef0345 0x476240938dd2 0x29e3bf86388143 0x2562059c4d50b11) (w 0xbf41c040b583fa 0x3262d7817c8177 0x1fda067c6511f01 0x72426740d18e1e)) (q (w 0x3be1d086ec81ab 0xa2078c4450cd9 0x7a46354029888a 0x3f604484f081f3) (w 0x2b82081c1eb1555 0xfec0c441058b8e 0x5600a871e824b 0xbba096c6fd1025)))) (q (q (q (w 0xe84342412f8002 0x4de0f98c1e826b 0xec209ec6a717e1 0x7cc34a414b8b2e) (w 0x5be28b845082bf 0x217a0b8c701042d 0x7a4218417d8396 0x50611381408313)) (q (w 0xb0a0c7c1e91131 0x1b8c3f341958dc6 0x106c41883c8833b 0x12c20d1c6d30d7e) (w 0x19320dcc2fd06b2 0x210466f80830092 0x70e03b82290f46 0x3940a88021062d))) (q (q (w 0x71e1df832c8043 0x24c400b80e30529 0x4ba00bc3a1121a 0x29020e4c40d0d06) (w 0x241a0e6ca4b0002 0x1d520eec0010ae6 0x104c517869f0a22 0x7640c080ae83ef)) (q (w 0x16f44328a56815f 0x2b4c61f41818b2a 0x24c40c08e0114ae 0x22a425a80d9015e) (w 0x1fb41c78b190f62 0x337c7b187e50fd6 0x144c03a82f305c2 0x2d1c79b40af8452))))) (q (q (q (q (w 0x28842368b5a8303 0x343c2fd41d99422 0x1dc23688531702 0x43aa10bcb6917ce) (w 0x1e7c5fe882d0a0a 0x19e03680671346 0x1b63b78aeb0ed9 0x23fa10dc6c30a81)) (q (w 0x88420b42338f2e 0xf41ee814084c7 0x30e419b8e7f1afa 0x1bfc3fe880314f2) (w 0x3d6213ac24305e6 0x4f43a542798516 0xa2e2b990fa827b 0xb3c34b82af174d))) (q (q (w 0x233c3da88148523 0x3e2157c66105b6 0xe6487942b98b5a 0x1544272854e8587) (w 0x20c66b84a68593 0x1a42041c4af0cce 0x100a176cc69019e 0x37449042ef8e1e)) (q (w 0x343c4d140038006 0xc562e482a68603 0x271218bc2070e9d 0x21d218dca471e32) (w 0x23fa18fc7bb198a 0x39b2190c9070c56 0x297435c852b058e 0x156c2ef8874864b)))) (q (q (q (w 0x7fc0f688cc864f 0x16743a2888483ff 0x141c717432b8b2e 0xd0e1719062867f) (w 0x7bc25f824710e9 0x29fc595813c83df 0xd1600d80f0827b 0x240a1a8c1d714e1)) (q (w 0x172474e43618516 0xd9e28284a686c7 0x3b7a1b4c5c12091 0x38aa1bdcebb2136) (w 0x338c19641f983f2 0x2f3c03641018202 0xe062ce8d7e80db 0x418206ac2df01a9))) (q (q (w 0x20242b243b18986 0xe642e1853c8773 0x14447888f570fc2 0x1e421ddc46f08da) (w 0x20a43cd821504f6 0x9a4167822708ba 0x1dc1dd87a317ee 0x11bc236851118d2)) (q (w 0x233c7c782ec842b 0x22dc23682150cce 0x144403b8bef0cba 0x1cfc1f7427b94fe) (w 0xb9469a81ad078a 0x69e0f581a7016e 0x143469c8f5321c1 0x28e47f141ad8a0e)))))) (q (q (q (q (q (w 0x3632172c129037a 0xcbc19b43c38732 0xf5609481ee866f 0x29ba1f7c8a30655) (w 0x13c53743f383fa 0x34cc48243fb80aa 0x100648188ff121e 0xbda0fcc0fb03f1)) (q (w 0xb0c2888c690656 0x33d461486988587 0x27d4817834285ef 0x20945f982888687) (w 0x100e32f90768513 0x6c408581150f39 0xe7c1798d7b0302 0x42e37380e303b6))) (q (q (w 0x12c78880dd0105 0x2fdc0aa869b09c2 0x2e043e088a317da 0x207c4108b1916d2) (w 0x2ddc5a48ae3103a 0x1dc1d082df0a22 0x15845ca404b83c2 0x4561b988728107)) (q (w 0x144403b868d0bfa 0x7842af8a1105be 0x19720d8c5c10303 0x169c26284c917a6) (w 0x17b42e285cb05be 0x20c4fc8a4b0302 0x239a203c55f1422 0x23ec6d6865f21ea)))) (q (q (q (w 0x1cdc0e480f312da 0x284437785eb0826 0x1c4429781390abe 0x101c4a88a590186) (w 0x295c2ca8a450362 0x3daa09cc9310106 0x3641b98dad107e 0x6042f682df0c66)) (q (w 0x295c37781e10b2a 0x4e450880770106 0x358c51d40838abe 0x20c2af8a1100ee) (w 0x20c2a18f208107 0x21b445181f68107 0x17ac57185fd071e 0x158404141398a22))) (q (q (w 0x147429088748107 0x6c65ca8a568303 0x20c2b0855d145d 0x271c840891a8107) (w 0x1b4c84d876a83ef 0x12e2203cb090696 0x1f0a204c46b08e2 0xa540a7839907de)) (q (w 0xbc41158a1087df 0x157c51d81d701c6 0x1cdc30989310db6 0x296438690e52102) (w 0x28bc2ca852f0dde 0x1584486808313b6 0x13ec847422b8186 0x55c02c877a85e3))))) (q (q (q (q (w 0xffc09981eb08f6 0xaac30d40598bc6 0xb6c4678e010d22 0x2c6453f88a310e6) (w 0x14443df87c30f8e 0xfa457e41338cc2 0x442c14a8a7d0732 0xa52155c111094e)) (q (w 0x129c155910b0756 0x3e447341118222 0x8a44f58ca5071e 0x1640038a3b0cc2) (w 0x129c8858154800f 0x20fc08785cb0f8e 0x1dc5f787cd16de 0x28ea02cc1cb0a22))) (q (q (w 0x1dec0848d850266 0x43e0e589f91496 0x29fc099c1c31475 0x3743f68bf314d6) (w 0x1b84439886901ca 0x43c2e085fd0d1a 0x25440e5805908ce 0x27e45258511000e)) (q (w 0x276c2ca8a571ae6 0x24c42cb859d0106 0x8ac52c8a570b42 0x1662b08a2f121a) (w 0x18645880611385 0x28ea02cc55d00b1 0x308c3b2408393d6 0x158c02c410f9872)))) (q (q (q (w 0x70e13f888480b3 0xe1a115c50d15f9 0x157c155ca1100ee 0x16449881d701c6) (w 0x2aba16dca2f121a 0xfc4058809f0b5a 0x4cc6c243878186 0x1fb45f98a6b14fe)) (q (w 0x37443988690f8e 0x1641558bb501ca 0x4ce50889f91496 0x40c1b7818b0871) (w 0xc9c04f813b0376 0x178c00385bb0b5a 0x77c4a888e707fe 0x295c09981bf0396))) (q (q (w 0x28442888a591cd6 0x30c16d8a2f121a 0x3452003c9db0abe 0x28441558077022a) (w 0x1c2af82df03c2 0x157402c890d145e 0x1660618284800f 0x2e6a08ac0c316e1)) (q (w 0x30c1e641338186 0x62e06184ec8277 0x110a142c0c30789 0x30c68642ab8186) (w 0xc9e061844685b7 0x31321e2c0c31959 0x30c69a43cd8186 0x108e06184f2882f))))))) (q (q (q (q (q (q (w 0x39f2218c0c311a1 0x30c1da44338186 0x10d60618bd4876b 0x4242221c0c31c71) (w 0x30c87244458186 0x114606188fa888f 0x22f2183c0c3060d 0x30c053445d8186)) (q (w 0x118e0618882814f 0x4da05ac0c30169 0x30c1f841378186 0x11ae0618b1287e3) (w 0x63a05dc0c30175 0x30c0af418f8186 0x40e061810282bf 0x622092c0c30249))) (q (q (w 0x30c06841898186 0x24e061809281a3 0x68a237c0c30eb9 0x30c0a441a38186) (w 0x11c606186dc8293 0xc5a175c0c305d5 0x30c17743178186 0x1b6061806c85df)) (q (w 0x1a061c0c3034d 0x15c4fd40078ac6 0x1a0c02c4057824e 0x69e1878268824f) (w 0x1f2c167823f17fd 0x9a61fe8afc847f 0x1a1fec83b0ead 0x413c19c40078ac2)))) (q (q (q (w 0x228c33581c288f7 0xe641d58a6b14fe 0x2ed4699886910da 0x70e330860f0a22) (w 0x11fe54e88010409 0x67611486610339 0x239c03981d30299 0x29fc467802680e7)) (q (w 0x20fc41b883517e6 0x132426284c10cba 0x13242628ec0890b 0x3b02243c5a712e6) (w 0x124626484c50982 0x20f444e8fd31ec1 0x1256285888d1656 0xc0224cc02b01e1))) (q (q (w 0x1f347a387bd14e6 0x11b408c871d2052 0x3aea180c0e303ae 0xc044e18fa51a0a) (w 0x2a5455f865f071e 0x292c4fc85950b3e 0x39ac49881d71442 0x1845178511000e)) (q (w 0x75c2888af91422 0x29144988a2f08da 0xb643778e6b00c2 0x29645108a5715a6) (w 0x24340038a1113b6 0x414a250c0830603 0x2022258c11905e6 0x129c258880f0f8a))))) (q (q (q (q (w 0x16742f785c70b92 0x173c4a844b38756 0x12141b78f45014e 0x292c4fc84b3145e) (w 0x28444ed8a591442 0x1c76e89c3121a 0xc0425083ad1262 0x215c01082cc814f)) (q (w 0x202c4078b190f8a 0xb346a384b0859b 0xbcc37285110b3a 0x1e6a1b7c3ab0232) (w 0x21747a684b107d2 0x46417985a5059a 0xeac053836f090a 0x3b7425083ad0732))) (q (q (w 0x288452589f91386 0x1b9448680071422 0x14c32140a78602 0x1b5c21f83f30ece) (w 0x1c4c1f881bd048e 0x3e404d901704aa 0x7ac1fc870b1ab6 0x3424187871a80a7)) (q (w 0x351c4a8805311ce 0x296451085eb0a22 0x165448680071422 0xeb44988745071e) (w 0x11a4282883880a7 0x1dc1658f4509c6 0xc7c100843f097a 0x24c40298a2f0efe)))) (q (q (q (w 0x12841c783ad0e8a 0x292c4fc80a707f2 0x1c50889db1442 0x29645228301121a) (w 0x26e4f98a3a80a7 0x10fc06782cb0d25 0x26c1c783990e8a 0x3d345db83db055a)) (q (w 0x21544088a7f1146 0x2f042a7885910a2 0x270c76e82f30232 0x8043bf80071442) (w 0x1c4c07982708137 0x3c4c00c86d30996 0x1dfc1fc831f0e16 0x5441878f7e8033))) (q (q (w 0x29e03b87c70fda 0x14543b5873f0a69 0x22a4349869b0cf2 0x644a88113014e) (w 0xe3c3a2843f0596 0x80404d83f90942 0x15fc51789310efe 0x165c2cd87330afa)) (q (w 0x276c51080530946 0xc0448680071422 0x165452c8a450e16 0x292c0a38a3a80a7) (w 0x284404dc0071442 0x31e4265827084ab 0x30ec7c542719f5a 0xfc603b90b502a6)))))) (q (q (q (q (q (w 0x24344e182550601 0x219c5f9802684ab 0x15e2013c39910e6 0x67451d43f3800e) (w 0x3eb4138873101b2 0xfcc3bf831f0b66 0x170404183ad1262 0x67652c83f9148a)) (q (w 0xe740a883bb034d 0x2fbc13d86a70a92 0x29fc5b488a300ee 0x21ac43687c70fda) (w 0x14442fa887310d2 0x288452589f9145e 0x1b9448680071422 0x54604183ab0662))) (q (q (w 0x69e50882531475 0xc3c452905b07e1 0x69c06c80e501ba 0x44c0538859151e) (w 0x10fc00c82cb12a2 0x1dfc18f85b30402 0xe3c1d6893102a2 0x28844fc819d0106)) (q (w 0x291448680071422 0x95452c83f90662 0x66029830113b6 0x203c53f88570531) (w 0x72c11c40539016 0x6ec0988176814f 0x17ac4a88ac11616 0xfe43b6873f0f4e)))) (q (q (q (w 0x5464ed877f0e1e 0x81c0c0841718dd 0x27bc3de8073029a 0x38c0a881130382) (w 0x1c510846d1262 0x1db439f87a71422 0x1dfc3b786790e1e 0x28ea039c9db07f2)) (q (w 0x20fc17087ed19be 0x1404813849311ce 0x1cc1008f5100ee 0x1884486876f1df2) (w 0x28440038a2108da 0xfcc3d3877f07f2 0x9544ed8a590032 0x29ac2408a3a80e7))) (q (q (w 0x176c4a881d910a2 0x24341f980730b82 0x296400c80070602 0xc4c026833a8033) (w 0x16742f687fb1ea6 0x19e43ad407385e6 0xac39880f10ee6 0x14fc68e88a30e8e)) (q (w 0x12c4405880d14fe 0x1b9403989eb0756 0x170c2e086610232 0x233a015c5c90b8e) (w 0x3a3c1f586911532 0xc4c19d8f4d055a 0x1fc43fd88171126 0xbcc2ce85ed0fea))))) (q (q (q (q (w 0x171c2e186610232 0x14c25840738b92 0xac03989eb0756 0x1c2c2458a4b13f2) (w 0x46476e86e5148a 0x25441ff86611386 0x276c0038a210b92 0x11c02688768057)) (q (w 0x17c07c40539ea6 0x239c1c285ad1332 0x12c4407886f20ae 0x3b74525838f0756) (w 0x28844e189510c6e 0xc4c19d4073800e 0x3d4c029804d0be6 0x16742cb82f30ff6))) (q (q (w 0x54615682ae809b 0x2fcc53f8f671dde 0x5de454889f113a 0x27e433084df0099) (w 0x5dc08c8edd0916 0x292c0038a211386 0x29fc0a88f4c809b 0x2164428881117e6)) (q (w 0x292c0268bc30a9a 0x1c51089c30232 0x139c2839076809b 0x464179805302a3) (w 0x141c08840538396 0x2f0c5de8c41008a 0x167402681cb00a6 0x122c52589f90b2e)))) (q (q (q (w 0x28844e181191dba 0x2eea026c661000e 0x72c0be8e8b00a6 0xac02689eb00e6) (w 0x28ec330847f1262 0x1b94522848b1496 0x4641798edd14ae 0x437c0038a211386)) (q (w 0xb6400c8a59121a 0xae0038a21148a 0x224c4048d4b1e91 0x17bc2f687f1094e) (w 0x198452589f90b3a 0x28842e385c31476 0x1f1c404404d800e 0x8145d788c51a72))) (q (q (w 0x292c4fc83ad03ae 0x14e0038a210dca 0x1ce1c2847d0571 0x27ac684838f11ce) (w 0x13402989310452 0x24342e185c912a2 0x28ec330802b14b2 0x291416c8a570032)) (q (w 0x3e2026c0071442 0x34241c788e708fa 0xac486822913d6 0x165400c8a3b0cc2) (w 0xb6452b85a11262 0x4460038a21148a 0x2bf403282cf0e99 0x34e20a8c1511ea6))))))))) (q (q (q (q (q (q (q (q (w 0x31042a980652216 0x44c0e58151177a 0x165c2ce811112a2 0x24342458a4b13f2) (w 0xe64114804d0cc2 0x6451d89eb0756 0x288452282d914ae 0x1cc4a8404d800e)) (q (w 0x24c443488e71db2 0x1342758d1d1a12 0x198411489eb071e 0x6452c890d1476) (w 0xac52282d914ae 0x62015c0071442 0xae0158a2f0ad2 0x17b4253910b07dd))) (q (q (w 0x165c08c85c70bde 0x28ea026c24b0b3a 0xac0038a211fe2 0x42144734073921a) (w 0x17a40eb90770a2e 0x3be415d865f09b2 0x24c451785c10cf2 0x2a540b38a03099a)) (q (w 0x3e9475d87d31faa 0x1bbc39b8e6b00c2 0x276c1fc8a5715a6 0x3c42ee41118e1e) (w 0x53c3df8a6b09ee 0x1cd434541518cc2 0x21fc33e8f831182 0x19843728d9f1d82)))) (q (q (q (w 0x40cc0a841678c1e 0x1f9444f829082ef 0x4b457e8a6b0303 0x12044f588790732) (w 0x28ec52589f9045a 0x16742cb80071442 0x1cc4e185950222 0x243452c802b0c42)) (q (w 0x22046cf419d800e 0x5dc06e802910e2 0x5de81986610dca 0x67600c819d21bd) (w 0x295c08887d307d9 0xd14255411193b6 0x77c2f888e702ce 0x188452589f902a2))) (q (q (w 0x25442e385c30b82 0x1c510822d0b92 0x1fc044813682a3 0x77c47384ab0a36) (w 0x12f42868999036e 0x1704310848b02a2 0x1984029893103d6 0x28842e489510b86)) (q (w 0x17c48584137800e 0x2f7429f81670f7e 0x292c4fc8f470052 0x288411685c70b86) (w 0x54606e80e5000e 0x2ebc434830f1a39 0x143433086e70702 0x1fc04480c2834f))))) (q (q (q (q (w 0x226255851b048e 0x26640d381df11ce 0x122c09b8151097a 0x7ac2e0862107f2) (w 0x198402989310c6e 0x17244a885c31476 0x222061c0071442 0x59a044c1eb07f2)) (q (w 0x77c0db81a70052 0x16b404488e70a2e 0x122c52589f90186 0x24c42e385c10c42) (w 0x19842e4895100a6 0x1c510822d0b86 0x1cc45a240899476 0x151c3129049110e))) (q (q (w 0x1c3c37e86210212 0x7ac04485c10c1e 0x17244a880531262 0x6744ed83f90b86) (w 0x1cc4e181110cc2 0x28ec52c802b0c42 0x1c510890d0032 0x1fe424690548113)) (q (w 0xe64539886f0302 0x27ac43c888114d6 0x27e411686fd0902 0x1c5108a3b1496) (w 0x75c1b280528187 0x17c0094053875a 0xe3c47380f9048e 0xfe411489eb1a12)))) (q (q (q (w 0x7ac0848a3b0cc2 0x44c4a8863713b6 0x2a0a009c0071442 0x84c47387310a2e) (w 0x7ac00985ad048e 0x44c4a880531262 0x276c1fc80c30212 0x44433086e70e1e)) (q (w 0x1c5108a3b0c42 0x1cc4e1819d0112 0x644868a590056 0x2f7a009c01921be) (w 0x163c81c8bfd1346 0x6608c81e11d1a 0x72457e828705b5 0x1c2c2f585c10b8e))) (q (q (w 0x147c22f90b88057 0xe140f489990612 0x1674015816f11ce 0x288452589f90b2a) (w 0x17ac209878f000e 0x14e31b8a570742 0x393c5d7850d0055 0x284451d866100a6)) (q (w 0x254406c80dd0032 0xbe4745829507c2 0xe844b38171002e 0xb6452b878f0dca) (w 0x104c52c8a4b13f2 0x3b7400981e10bd6 0x288448689c30232 0x32f451d4017800e)))))) (q (q (q (q (q (w 0x270c08c8017148a 0x5e0038a21121a 0x288452282d90361 0x284200cc013000e) (w 0x14e0038a21154e 0x1b342ab82f52071 0x1244243839f01c6 0xde46db40738dce)) (q (w 0x2c64595911b1046 0x53c3df87bd0f8a 0x215c5d640898dfa 0x2ab40ab888d08c2) (w 0x24c483080410b7a 0x39407180dd2216 0x129c3fd808901b2 0x288437e8a4b13f2))) (q (q (w 0x1063778a3b000e 0x1042868e4b0eb5 0x25445d8867900e6 0x27e42e085c30b92) (w 0x1e9451d860f1496 0x184c52b86ef0e6e 0x40cc387862100a6 0x1060038a2103c2)) (q (w 0x1ce0f0839f084d 0x17f4743868f083d 0x219c0a7830d0616 0x20943e38a6b1086) (w 0x123442c885114e6 0x1bf42d385810afe 0x784819860f0dce 0x2fcc010408980e6)))) (q (q (q (w 0x14b443990610f8e 0x2b742fc86b90a56 0x1bf40f080891776 0x188c80f40218dce) (w 0x3c6c83b8c4110e6 0x10401086630a1a 0x28840f08a4b13f2 0x40b2010ca3b000e)) (q (w 0x29ac44e8c750eb6 0x223c4438b2b0f8e 0x151c5d886250cf2 0x42430786fd0b82) (w 0x106205810d022e 0x1f641888eb5043d 0x129c1cf8725045e 0x43408b86e70b4e))) (q (q (w 0x4b42838afa8113 0x169c07180888187 0xde463a8f248113 0xa2453588431656) (w 0x21a443388250f8e 0x3e630786e710e6 0x55c0c8807f035d 0x266402f808f01e6)) (q (w 0x239c0f482472092 0x17e2fe8bd90a02 0x210c6bc830d1fc1 0x17c43480f914d6) (w 0x16042bf85991262 0x27e42ca80890af6 0x1b9c24586fd1496 0x295c39b8a3b0c1e))))) (q (q (q (q (w 0x254408681170212 0x78431080c30226 0x23f202fc0071442 0x1e74416839108b6) (w 0x2cac1bc8c750e4a 0x219c41287c714d6 0x17c2fc887310d2 0x1bf40f08a4b13f2)) (q (w 0x45c51d860f0916 0x17e0038a21021a 0x143481586f520ed 0x10402f84bd0cc6) (w 0x8408989510816 0x295c37787370f4a 0x1c5108a4b13f2 0x184c51d870f03c2))) (q (q (w 0x2122010c62100a6 0xab45f9911b0006 0x2dcc46288b91186 0x1cc433c8e311902) (w 0x2544205876d0ede 0x292c4fc85c10b92 0x288437e870f03c2 0x8b433086e7000e)) (q (w 0xe1d088af045e 0xc727859d02ed 0xe8437e8a4b13f2 0x288437386610296) (w 0xa2001c1e1000e 0x2c1409a812d0b3a 0x34e44348867175e 0x8bc00187250aca)))) (q (q (q (w 0x1984457878f0296 0x1b9c01087430742 0x27e4029848b1476 0x28842f584131496) (w 0x5c00c81e1000e 0xe0098a59121a 0x1cec4e1809b14ad 0x291416c8003145e)) (q (w 0x5e0038a21121a 0x14ac6498ba310c5 0x28847ca89c28033 0x243400b8569000e) (w 0x1cea00bc003145e 0x1c5108e7108da 0x44c2e08a3b0c1e 0x110c4a8846b0cf2))) (q (q (w 0x28b42d88a45085e 0x288416c86ef0eee 0xc517890d000e 0xe52c80170e1e) (w 0xc52b8b950025 0x4e03b88468007 0x1d3200bc7ab083d 0x2a7c2a540218212)) (q (w 0x1efc3de8b1914e6 0x26045f48be48053 0x111c3858efa8083 0x29141ed8a5915a6) (w 0x1ff453c885b0672 0x276c179802f1652 0x1c52b8a3b0dde 0x2140f885e880a7))))))) (q (q (q (q (q (q (w 0x2b4c6988fa50fa6 0xc02989c314b2 0x1c52b89db0bd6 0xbcc1218b3880a7) (w 0x3b9c36780a280bf 0x19ec43d40898e16 0x26e34d869902da 0x2f3a051c68707f5)) (q (w 0x1d2a079c42518be 0x219c53f8a731c82 0x393a07cc98510d2 0x2940ab4111a09a) (w 0x1640cc90a90122 0x2f840de8089050a 0xffc0f880ed02ba 0x2462d6808981f6))) (q (q (w 0x2965e7842118bd 0xb94236805f1385 0xc0038a21148a 0x14e041805280bf) (w 0x144407c89830be9 0x2f144ec886881f3 0x291209ac5110bea 0x91c75783ed088e)) (q (w 0x2bc06f88e7111e 0x39ac1ff89311476 0x7c40848a4b14b2 0xd744e1811d12a2) (w 0x1bbc00189db00a6 0x28440038a2114ae 0x37e04180030ae2 0x1d42368ee31d05)))) (q (q (q (w 0x2bc29a41378a26 0x2c1c21e8a3b076e 0x7c452c8ad307fe 0xc510811d12a2) (w 0x284406f805313b6 0xdea0a8c00714ae 0x29641e387d308ba 0x295c37781511386)) (q (w 0x14c08489db0006 0x272a029c08301be 0x5842a08d230066 0x168449881fb01f6) (w 0x1b6436283f90b2a 0x11b45b740339eda 0xc2458ab68107 0xa82029c05301bf))) (q (q (w 0x54600181f107fe 0x302483b82cf019d 0x172408e81c50f52 0x2844288815112a2) (w 0x197c55f8595001e 0x137451086ef01ae 0x39ac49883a9072e 0x2b4c4b187d31386)) (q (w 0x295c0038053071e 0x222007ca5913b6 0x8f419d40d78b2a 0x43c65c880d095e) (w 0x48a087c07505c2 0x239c123815b01fa 0x1b2421b8731021e 0x244340876f0ee6))))) (q (q (q (q (w 0x7ec50889f90112 0xffc1ae8edd1386 0x3dc22940898e16 0x35c044409181da) (w 0x7ec1cc86e500be 0x14c00783ad1262 0x270c1798a110a22 0x29641ff800306ba)) (q (w 0x171c2e185c113b6 0x9b202fc0071442 0x20fc3f6826b057a 0x22603a82e1210e) (w 0x239c04882470b59 0x42408d85470112 0xe3c52585c100be 0x7ec0038a211422))) (q (q (w 0x14c00783ad1262 0xffc001835d1386 0x28ea02fc9db14b2 0x2464738089815e) (w 0x165406b902b03f2 0x2964508838f000e 0x3c1d6893103f6 0x276c1ae89c300a6)) (q (w 0x11ec5fd40af8006 0x261443988671022 0x292c3d48a45015e 0x14c00783ab1422) (w 0xbcc0038edd1442 0xc4ed835d1386 0xcaa06bc05f0336 0x2bc5228ee3113a)))) (q (q (q (w 0x3c1d5839913f2 0x14440038a2100a6 0x276c1ae89c31422 0x502057c05f0006) (w 0xb84136826b047a 0x16b40fc40fd80ea 0x239c12381ef021f 0x21cc40887ed01fa)) (q (w 0x42408d80af130a 0x292c1ff805f01ae 0x7ec1cc8a59071e 0x14c00783ad1262) (w 0x270c50880071442 0x17e00189db06ba 0xeb449881fb0111 0xd744e18053001e))) (q (q (w 0x226508800313b6 0x2bf43b982a50229 0x2be38584dd0d02 0x1cf40b981270ee5) (w 0x292c4fc80af1332 0xa9c44e40af8e16 0x2bf4449823d1e92 0x16344cc84dd0fe2)) (q (w 0x64c0cc808d015e 0x1d1407d81f9014a 0x27e42ca85970b3a 0x270c0fd838f1496) (w 0x29652285c906ba 0x8f423484af05d9 0xa9c451848d0a9a 0x2614433886d14e6)))))) (q (q (q (q (q (w 0x22447380a501af 0x25442e4811d0f52 0xd744e18edd00be 0x29644ed800313f2) (w 0xeb449883ab0732 0x1c5108053001e 0x24202fca110a22 0x3c1d6893103f6)) (q (w 0x284400189db00a6 0x2c4791818e8113 0x10cc0818be100aa 0x2460fd83ff0872) (w 0x28842e489510112 0x24c402f85c1000e 0xe3c52c800f075a 0x29600189db00a6))) (q (q (w 0x6f405486d30425 0x1c3c094834b1eda 0xffc04880a51386 0x28842e085c912a2) (w 0x7ec52c838f000e 0x14c00783ad1262 0x29602f800313b6 0x1fb453987b701f9)) (q (w 0x2a643988671022 0x24481585e5021d 0x24c452c838f0112 0x276c029800f075a) (w 0xd8a044c05f0006 0x8f415340918152 0x1a6c26e889d15fa 0x2bc165858d0bd2)))) (q (q (q (w 0x664079808d0872 0x1d1407d81f90326 0x27e42ca85970b3a 0x254451085eb1496) (w 0x35c1c781fb079a 0x1ea4522809111ce 0xbc0448951023a 0x276c0018a4b13f2)) (q (w 0x24c41d5839914b2 0x2884029800f075a 0x17c5088511000e 0x16b42a0402f814a) (w 0x1b6422a821301f6 0x3db45b586d30d8a 0x14440fd81290066 0xce1fc870f1422))) (q (q (w 0x21cc06782b30159 0xd8c08280832036 0x1d40198951039e 0xce50885111442) (w 0x1f429d82351fad 0x16c4f18f2301ee 0x11e417382ef0192 0xb2c01988e70a6a)) (q (w 0x270c38783f9171e 0x1c02f80a5005e 0xeac1cc8a59071e 0x3c1d6893103f6) (w 0x37c00189db00a6 0x1d42898082801f 0xce03e90c0805f 0x4012029c5bd08a1))))) (q (q (q (q (w 0x19bc4498223007a 0x21bc797906d0fe2 0x5c53c8b811146 0x207c41088231352) (w 0x2d2414682df1036 0xbcc1cf81db0a22 0x292c4fc85c30b8e 0x288450889c31dba)) (q (w 0x2844571800f000e 0xf6007839f03b6 0x295c79787370de9 0xb7c41089a91146) (w 0xf40ed85111692 0x28440078a59073e 0x16e2e08ae2807b 0xe7c0ed8a11007a))) (q (q (w 0x1724571403d801e 0x76c1cf803d12a2 0x1c5108a11001e 0x30242628c9e807b) (w 0x297c1f0865f1f66 0x292c4fc879513ea 0x296439b82df0a22 0x1bbc09c85c70b86)) (q (w 0x3c01e89310b7a 0x17e0038a211422 0x17c41080e71475 0x17e508800f00ea) (w 0x17c473812b00ad 0x1bbc09c85c101da 0xf449880fb0b7a 0x2544209836d0006)))) (q (q (q (w 0x3c50889c30666 0x2dea02fc0071442 0x14c02b840d013a 0x17c0f188e70256) (w 0xdb4199895103ce 0x29642098a211386 0x1c07d800f1422 0x15e001803d1262)) (q (w 0x3f8c0e481331865 0x17042e4895103ce 0x17e07d87370bd6 0x2dc77284cb1649) (w 0xf543d6808f056a 0x102c109809d0066 0x254409580530bce 0x6fc0f181d111ce))) (q (q (w 0x15c387805f0272 0x1bbc2de873701f6 0x284452c84130006 0x24c42f580071442) (w 0x3c0d8800f007a 0x5942c3400f81be 0x15b451740338b9a 0x562001c003001e)) (q (w 0x1844ed400f88da 0x16845c8403d94ae 0x26f2029c6e5075a 0x15e00081dd0232) (w 0x40ee8e971379 0x2554089884e80bf 0x1d655389de80c3 0x28fa03ec39f1375)))))))) (q (q (q (q (w 0x285452d85a10386 0x449a8a491402 0x15cc00140898006 0x29248898910811b) (w 0xc00380950002 0x11145bc8ad8811f 0x18676980608123 0x1d43c1835f0121)) (q (w 0x11b4288808f00c2 0x292450a80e303ae 0x25400089351222 0x103a030c003000e) (w 0x28ca03ace970232 0x1dc4bf406180c2 0x1860308088811f 0x24d403081d71221))) (q (q (w 0x2062030c08d1466 0x1f1c1ed88731dae 0x15c02f80e314fa 0x482f87370d46) (w 0x19e403a88ee80bf 0x17042e48f2d207e 0x360c6ce40898e6e 0x219c1ff8a731656)) (q (w 0x22442785fd14ca 0x144439b805f08da 0x2a14236882e80bf 0x402f88f7137a) (w 0x28d202fc5110e6e 0x290435189d50216 0x22602f80011362 0x1d472682df11f1)))) (q (q (q (w 0x3cb404986790b2a 0x219a048c46d0a22 0x2442e085fd1dc6 0x22602f85110112) (w 0x23dc4de8aa7135d 0x254000805f0112 0x2a4a02fc0070006 0x170412b86790806)) (q (w 0x1dd47d687d31d76 0x422412b40898e6e 0x2534048c40b07a6 0x435180e3162a) (w 0x1ba400380950e06 0x4412052c0030eea 0xcc42e085c91a42 0x1dd447c882f0153))) (q (q (w 0x2f446640ad88da 0x25fc16582e300c6 0x165410584ef1c9a 0x3484050867909fa) (w 0x17042e48f2d0126 0x28628887370eea 0x14ac29680230f19 0x2da44518a5d1ec2)) (q (w 0x21ac436804314e6 0x213c0618b6f10ce 0x2b405085fd1da2 0x144404480a508da) (w 0x17c0038003012a 0x2380c2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,16643981365),(2,1805979735667294212),(3,14429388853),(5,100609676443681),(6,824245601549320222),(7,31133049948873632766099464),(8,631419243840446822990715346996),(9,3210062267336414715929),(10,631416521322206814367086944308),(11,3984857043629607616544),(12,2535588433678918157543288817025046),(14,71947000860293157122647744867849150484),(15,1261025489527685125),(16,5571132902835755360264),(17,344402977764739906635576333576754581209117),(19,7160000107138605286774914670829593),(20,5699649280888357548574376473108505),(21,191585237866578502268691095040398377315874234834567214),(22,114852565071879088181313568),(23,31133418946813199529541649),(25,1032479775090480891390486372381),(26,141303955112000),(27,103365100068916),(28,2080933),(29,106115556941876),(30,1117016410968490048),(31,1148557009039663156),(32,3578961117262458830865),(37,2535563673064559171998771275276313),(38,1393940871747516498953555138100741448470462489),(40,1148557009912053934),(41,37783433305404294717243421),(43,1121496369619197975),(44,12483674284),(45,8227684746174851940384),(48,9371954905722615955509),(51,446468079699679226743785983839210970431497),(52,3800421132487614677014),(54,77380661402826375878418604),(57,240188780588150949056281255958),(58,2231320098346495903486449459372057),(60,12953264180),(62,2693517397876378116116),(64,1008892088639037473),(65,255044968012293734397047472136),(66,17181941979),(68,631425893780982409541116887072),(70,10268639285),(71,3579082721602243395609),(72,348491518001465400756106794772112520478773),(73,1148557009912316124),(74,139104932773974),(75,1020090702294815356998461366294),(76,515044717463179285298995593348),(77,4103783587766372553906785576390204010241998896),(81,42373990416197056582913399904653156487),(83,31133418915280302737924118),(84,633902378469991846719771041856),(89,139104932306996),(90,9445602261634724896913),(93,9076667379610039926836),(96,14161658060),(97,3800466180030908194848),(98,292182261426435133267654123539),(99,7464194160325571712986632149139500),(101,71115847932763770206471923401461334045),(102,35666890756857257301090326),(103,4095636594410358423596),(104,9445881521099196784812),(105,1121513967912951894),(106,1441187618577702937),(115,15680187379546696720392),(116,1033125766064871882756),(117,19949194611137382822494212),(119,73751264200036359472685117),(120,32039854985043498058162180),(122,10000425012),(124,2535588431865492539136797263233046),(127,10268876852),(128,604181237028121879175312220212),(129,67102504229048926839382158),(130,3579060206902842753032),(131,10000310324),(136,2535588431865492539136796390588438),(144,56826890376897407092906645875910033412),(146,58337644381824382372290701),(150,1860043277463117903),(151,77077802691066369758724286),(154,2535588433678991958033132256043068),(155,31133418946813199529730065),(157,103915527053364),(158,4650267562737920703461336545780831281530585148),(163,309517050082199012590687264793),(164,77078208478886550144745632),(165,37783211994024354503122976),(171,9798992004),(175,544751954929949145337651363976),(177,16710811720),(183,436900845264011281),(190,309520677413105222383829245977),(191,11806335077677747380245),(194,240188780772595860250367836180),(196,631415917375805841116434145332),(197,106115557081140),(198,32946955232168386186657838),(202,4949363559028124375487693542096948),(207,35561068079107432087209217391078809742),(209,1130504673217904692),(210,138555176222792),(213,8486033757492134617136),(214,31240913386211436382409867150947665915512153489412),(217,37783211994024354503123024),(218,762646327728140965562447994905),(219,29319845686869884097708052),(220,103366375186484),(227,846774597487591476),(228,77077544405123038908375199),(230,8053940326),(238,16710942744),(242,9002857885867223064628),(251,76473561092631298669199388),(255,1013398437380734992),(257,141303955857504),(263,11400619292548458135574),(264,548888),(266,171562331702812975552694018761479656068648930399428485131824177177),(267,1042376646607885936212406829081),(268,13023964319322235707412),(269,73752592446691504901226548),(270,980480550526275350749570637851),(277,2150175605558518093897895155974188),(280,5030641764152748960410517814575252),(281,7379409281793667956759),(283,11544076420),(284,31133418915280302805082134),(287,56630217924616),(291,77076658808251026444042385),(293,463918594066161671),(294,119997989111268247358480454),(299,16980353230),(300,126455515504774),(301,3579060206902842671112),(305,1878104959536308325),(307,3800421132487614677023),(308,487303957693912170445850968085708375801900),(313,32038858770779428822024222),(314,93393430738892324908490805),(315,202317320953929),(316,3800470670434718113845),(319,14020088505353087230043),(320,10537312308),(321,29319919527907518755242016),(322,106115557081245),(325,15033639008),(327,126034501461787381667758092),(329,1878069770868719652),(335,55011733089109426536095768),(337,130302598029444),(340,517287690242321594003520894080182775193629),(341,139100905914420),(347,1265564827779276817),(353,33618529911249951687279400788778163948113950580756),(354,15385147560757058314260),(355,11363716796102272557061),(356,12618104419007622406166),(358,232728608583637165739036098337929867728914925345775638),(361,37783285731457754636795936),(362,4612014816936260214806),(373,9408807852128613900340),(374,911161651830858970556420014126),(376,8228180198765087563912),(379,13577704437347924058184),(380,37783285587324972227100694),(382,12282388532),(383,29319144643056483430506518),(387,77078356174436329290252447),(394,15237447501880391680031),(395,77380661308229890432180276),(397,76170812957718852141654041),(398,12986944724889437282336),(400,7261672150977268609114671004704792),(401,103916265185332),(402,255942917925610919816231795776972032517671646166163481),(403,77380661434328480975609908),(404,9002857885867223187508),(406,9002857882567748780084),(407,1711436585126035507),(409,3579060203603771187231),(410,1396149973036613654),(411,7708083209995277477868291561545766),(414,3800322047248498425878),(415,1585320400450224159),(416,235234904220529295845415395336),(417,495449289687285777),(419,4612208489315644702752),(420,3800466176181677580313),(423,9408960995957830770838),(424,1585320400315981849),(425,2892073),(427,106115288719412),(428,101717107744820),(429,136901614297140),(432,15033171992),(434,37783211944483109334384672),(435,123314344715804304030113858),(436,5172633493308242912589500080373855),(437,136901411913752),(439,766336078199395474430864339075934347914703467798627524633),(441,130868618288730361081012232),(443,1121499673590276148),(446,1540298698364862486),(447,292187098531855315663392735270),(448,1585335794821341216),(450,9408879922918737567889),(451,7121240437007643230353),(452,1153058409375260724),(453,138555176222744),(456,14905446628856040955950),(458,15089999660526313381934),(461,2535563674273743309084675524501529),(471,1121498024322269208),(472,284381912989084403609086895779987547857029789875585028),(473,106115557072948),(474,9445602261633114284177),(476,58491711198742370810111272035281010713),(478,77380440041896940131590327),(479,2007092),(480,139100905775156),(481,14020088509750529450037),(482,77378373745326616365760657),(484,1130506872912248884),(485,1121499673590530100),(487,1121496923536261172),(488,136904230830166),(489,348491518001465400756106920877851969552437),(491,1135012671898640540),(492,1135011021691519029),(506,8523265057949247488175),(510,5111642635038066760941626619854872),(512,623989487025112304991684788248),(514,1148524020133707828),(515,5192928282312287508890284713238678),(516,17614360255191490793514664174337335317),(520,609140250887782074881311670324),(523,106115355779217),(524,1148518520964980788),(525,9002839868169843277876),(529,828760199649271860),(533,35667370448773167937273921),(534,77078245480485829779923105),(535,1153061709319733421),(536,9408978994412817670304),(537,58337681405932864185557137),(538,77380661294719091550183581),(541,5111771392894879038907413972549684),(545,9445881522748464226476),(546,77380587377133459648798865),(548,1010196854899879905402200621122),(549,37783433305411991298613273),(550,990912327699300404),(551,1148524020133584948),(555,5030641753271088278661519348006964),(561,1148557009911996468),(562,16912449560),(567,633883637795502617563149607062),(568,77378373754334915199230097),(571,14942322109752514502662),(577,29319661187924843016134681),(580,1035945575865442438),(582,12618104424505784590358),(586,13245257697513156747337),(588,32039854985043498058162213),(594,9445872512247319167028),(595,15053020595190753755202),(599,37782953658532082238308398),(603,14499438108649850052614),(609,940940819941250617650820399181),(611,1139516820879081524),(616,262463237744594294381683556356),(617,40877614983828106289944744062851145801),(619,66498668612138852926332980),(624,202316515500080),(625,202317387915312),(628,1148557007965921332),(634,1121500773101920308),(644,12987070831176427577376),(652,51509978423461354364497504169739141142),(658,139101174472756),(668,35062833729470457977372708),(670,37783211944483109334548540),(678,1540282755446259734),(681,28412966809682178847457300),(683,19647258394216945212899348),(684,11843201538727830822919),(691,4612172460517820178457),(698,1121496923536334900),(699,1144024262353887285),(706,35062833729470459655233572),(711,3579060206902842753046),(725,1148554809747972148),(726,14832746653),(744,262472306053458110236139733022),(746,144295842390971137499199812168315419279364),(750,1603350193733673028),(752,136902083084312),(770,1711436585126035516),(777,1884387),(778,4612172457769041109017),(782,9445872513900344737964),(783,631405037375439139094697246743),(790,14020088513050675093573),(793,3800466168484559265812),(794,19647332212727234408218646),(795,140202430685341),(807,45639901498305302726123528),(809,28412966787176825497002004),(810,38094991692897557402730144775817828058288905273394),(811,1333121019401314312),(812,106397573627091220791820296),(813,3579060203603771228191),(818,1008911878036652085),(824,386283236050324936998131343384),(826,15906472108),(827,77078356043813246653898804),(836,131407076245678),(838,3579091728798947942420),(843,1657393389731881008),(846,139100570230836),(847,626472622282292606750177099964),(853,240186664672854735527751106568),(854,2213847999418753818629),(861,1148557003939094580),(868,1148548762098712766),(869,111234383827305894330892335),(874,46527969929404910373749817134335336456),(880,29319919473868719394070550),(888,9408979012556504358964),(898,103366442246196),(905,8523251546600273862791),(906,77380661164111953040498845),(908,16912425078),(910,240188780588128432159266676761),(912,121),(913,8120999991),(914,15089828501747556081668),(917,100616321048628),(918,77378373754327766762922036),(924,990907380232396852),(934,1771049578256566239240),(936,983009019209995686307134906386),(951,1153061708313116862),(962,117658012811350),(969,1148557009912299708),(972,8191210140627843006487),(974,1823994134176776196),(975,1842008532686258180),(976,139103322161225),(978,9224480056518695641235),(983,3350797),(987,1540282755446136851),(992,3449113),(994,3514649),(995,3547417),(998,24181209932196912868540424),(999,3547421),(1000,3383583),(1001,1148557007093506231),(1002,2150175606465101724096830399414301),(1003,9297843639466133823521),(1006,37782510923150869070585881),(1007,4990047229548098434626918186107015),(1012,113260906135695),(1014,3547433),(1015,14352044320389790793794),(1016,14499618272979467206722),(1017,1783483730447679532),(1020,1842030525603495980),(1021,14942340130748496445506),(1023,175934544551968),(1028,123622995624126565484593177),(1032,3547447),(1036,9408965514402811355326),(1042,3547457),(1045,3252551),(1054,3514697),(1058,29319845686888028522807328),(1062,4612140935870990065712),(1063,31133418946813199529541654),(1069,11437512807084491972630),(1072,77380440041904638726308024),(1079,3514721),(1082,14631420108),(1092,35667370448773167937093670),(1093,3481959),(1096,1396163717401862163),(1101,10330469445491778330632),(1105,3481969),(1106,7564011834922329342097),(1114,28412966809694823700963348),(1123,8377269068686499480202566817071126),(1129,14056914436754229215254),(1146,162730271252497),(1157,12987070831177568067609),(1163,1261043631469527057),(1168,419247152002633912475140212974032112369668),(1175,255944016192933682284735817875106930245337399871873046),(1198,232759023736076107084845989908),(1201,77380661434360918045065336),(1209,307041169708493862060008423452),(1212,9408879910273146044591),(1215,3579082721602243395592),(1218,1585320401457348681),(1221,14942159953224739758086),(1222,8080520668986331078804),(1223,255041944922882352690147565590),(1225,436900842579345425),(1226,15237402456538739040278),(1231,22065478896266235223351304),(1235,15237447501881062907935),(1236,4612122911576070422557),(1240,1491011),(1241,8389599319),(1245,2693517401724668813332),(1248,15237474527328594223135),(1271,15237506057473788264470),(1273,1711436586065633340),(1302,1148557008301383839),(1333,3416421),(1336,1585320400316006429),(1337,3383639),(1340,3383607),(1342,292172589650934328110566522900),(1343,3416445),(1347,15638249545),(1350,35666780058348179494699027),(1353,1148557009912430812),(1356,3121521),(1360,33249039036551113044525088),(1361,12618009843414641926169),(1362,436889299250749445),(1363,31133418915280305019854873),(1368,19647332181191590783664148),(1369,105561169920064),(1373,8053653528),(1376,9150310206077084893214),(1379,141303955292224),(1380,3568289390562598732611920067987327424508715033),(1385,141295566651456),(1386,2393579378500882581724951430348822),(1387,89471357796394751366332422),(1388,24181209932196912868524040),(1389,9408668240540568117398),(1393,3579091728801162821664),(1394,202317388062737),(1395,631405037375556232685008658455),(1398,3121511),(1403,61151627840759842286550525659614412832),(1406,262470492037476332793191841836),(1408,136904230830152),(1416,1711436584051908637),(1418,3579060207449779937300),(1427,1148557009912398008),(1429,3383655),(1433,140204712927420),(1437,29319845718411576177057817),(1440,1157562007794753622),(1444,175926223011872),(1445,7895909108658213396501),(1446,228702781145120),(1447,4058770120714012196896),(1448,1121498015665127448),(1449,42540468498610616175906491167111872696),(1452,13577366643733887983633),(1453,12617996332615759814681),(1454,12987070831176628543513),(1456,2629929),(1460,3449161),(1462,29319845686892427106058248),(1463,29319919473868721944264712),(1468,109961364504585),(1472,3449129),(1473,3023145),(1474,202863116861476),(1490,2810167),(1495,309520072655047512638869700640),(1498,1585320401322975264),(1499,1711436586065240109),(1502,3579060201952221798408),(1504,28412966863738020437475350),(1509,3578997151559720419336),(1518,1787965337157812228),(1521,109959552278600),(1524,2629913),(1526,1477234008990990344),(1527,1477234008990990361),(1529,3547445),(1530,58491711198742370810111272033871667220),(1531,1333105625097617433),(1533,15237433991081509568534),(1534,14610298737421724516418),(1538,3023201),(1540,3984933619668022067232),(1541,141303955292260),(1542,12101519019901194911749),(1546,10330505459994743455761),(1553,3481929),(1556,109960827248721),(1557,1008928926440464542),(1563,864776896871931929),(1564,3481897),(1566,1396163716932059143),(1568,29319919505397767626555414),(1570,19647332181193240051105812),(1572,11437373174605322436639),(1573,9445881522749001547966),(1578,963857191877664901),(1579,1612345298226176079),(1584,17047691336),(1588,202318528774189),(1592,53332085735449),(1597,98530332314965985953374214),(1598,846808417636857832456608858151),(1600,309521886412770368900701847590),(1601,33249260460539738727956502),(1605,15237474527328594370598),(1609,14020088509750731038780),(1616,2398292923256754323473),(1624,9408708773487305965734),(1635,262474118556631218402674139167),(1638,108203214782563296289038374),(1641,77380661434325732129390767),(1645,9408965512751395758175),(1650,463918595073040409),(1659,67798660490775583349769749641025552413),(1660,3925075450783618357533252707112160277534130180),(1661,16913465468),(1665,12618104419006816657427),(1667,9298059818841827450941),(1671,12618036865012607426579),(1674,12986944727637813633049),(1678,15385147566807594008612),(1680,9445881522747390484639),(1682,1153061699789250623),(1686,106115154288692),(1687,202326179414064),(1689,37782658542159797328248864),(1692,15053020599039849799746),(1695,1261025489796145157),(1696,631425893781112969950113751062),(1698,479138177808791629520348145693450481958940),(1699,3579060207452598558745),(1701,3023129),(1703,138555176222816),(1706,106115690315806),(1710,2081016),(1712,1265571975679049776),(1718,1153060609606557853),(1729,108211479504872670568833097),(1730,1261048029985841174),(1735,14020088509750529450013),(1741,10330568534580795744276),(1742,9408965514403885097150),(1747,1382790498151249048521751127997607798269591556),(1752,1477224663142154265),(1757,1261048029985841172),(1758,11806479192865621934111),(1760,1333121018260299781),(1762,154484605239304),(1766,136902083346496),(1769,29319919473868721810046984),(1775,1932097572630560800),(1784,1117015866313211991),(1786,14905446623357811671084),(1789,1771058585455820980232),(1791,111234678907652679548665902),(1792,1657393389127729200),(1794,77078245480477032680317118),(1799,743153318653796369),(1800,9445881518900173586555),(1810,31132238211059700178616342),(1817,309521886338974382107604000793),(1819,1035950524204638342),(1828,13208400238163494821961),(1836,8121122903),(1839,12986944724889504325663),(1843,62870636553997930703454343),(1845,140204712665245),(1848,33249260510085932839911446),(1850,16712016102),(1851,1148557009912316094),(1855,1396163716931960851),(1859,13134604257418516668452),(1861,37783285731457754636484630),(1862,37783211944473762277589024),(1864,68726255263797),(1867,84628017354219986402648089),(1872,29319845718422571293335581),(1873,8389599350),(1879,13208332683068834390071),(1880,9445881514501254660255),(1881,1139548160517439645),(1885,1148557009173881015),(1891,11363757332347545362452),(1896,7379161553578062700611),(1900,12986944727638752878617),(1901,8121000023),(1902,136353804632183),(1905,15237474527328594370615),(1906,9408663734191356371094),(1907,9408965504507206557855),(1911,15237433991081979469849),(1916,16040902799),(1920,14020088509751603241019),(1921,2150158273491163044391430960373764),(1922,6493907013966452818001),(1926,1941645),(1928,202315508604967),(1932,463918595274367001),(1933,1585320401457225760),(1934,136347495612440),(1936,8053768216),(1939,86441664369572614550757395),(1948,12101501009351378804804),(1950,16644243480),(1955,119687567288493311217205314),(1959,9224480056518695600277),(1961,262474119257666047147497807878),(1962,2150190460839210870385627984396327),(1966,4990042272347147856988088348958871),(1971,15237433991081509568537),(1976,10330613578273650843665),(1981,11806353092076257017881),(1985,33551491928950896100589612),(1990,1387144422915153940),(1994,74960780054225078624641049),(2006,9445881521098123124919),(2014,202317387923521),(2015,14905446628856175190060),(2016,35666890761360860283920409),(2017,144295676237479092629783422816950273032236),(2018,1477236209624883205),(2028,14020088505352482988085),(2034,1153061707239112815),(2036,1603350193599184932),(2068,84628386433217747979804692),(2069,9408956492908697215096),(2071,3023169),(2073,3800466176182080241686),(2076,262470492037476332793661702193),(2079,9408965514402811355295),(2080,1441187618577834016),(2082,8486204919017993150497),(2091,1585320401322582033),(2092,8523220018653901873302),(2094,9408884439712303341743),(2095,126456051982423),(2096,262474421489161483201370275844),(2098,3984857043629741932592),(2099,436900845264027665),(2103,122113314174702019078783005),(2105,77380587507724103134396444),(2131,168797668150216573936684183444274720972806),(2136,1261055726567235591),(2138,3468379739159299039239),(2161,1585388571379441696),(2163,1441187617906622493),(2165,99143871148963304418385990),(2166,1333091880531075077),(2167,14905446628856040898589),(2168,14905446626656480772125),(2171,10330505479785952755729),(2172,1010265461440143036156815343645),(2173,16644833376),(2174,16644489270),(2175,16644571200),(2176,53171269989667405922270528087676682269),(2179,446468079699696563647250176208109058965570),(2181,15089733919008555704326),(2187,35666780058359724836593683),(2190,10330568511489306730504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3104104804f1e09 0x6a462a813f0546 0xaec1828a930212 0x334c12b84071df2) (w 0x3aec05480510862 0x3eb41fc835f0fa6 0x25438180010826 0xf4a021c7370eea)) (q (w 0x2412027c5e504ae 0x2a4c183865f053e 0x1446ce82570582 0x23bc81f83ff0bca) (w 0x76c0e2904511f2 0xc000802303ae 0x24a011c0610e6e 0x231c2e0886721c6))) (q (q (w 0x1cdc3ba8703109e 0x102c027405f88da 0x246c489804320e6 0x1c0c02f81190226) (w 0x11b447687750dd2 0x1c04a80011256 0xc1c48d40438006 0x1446ce8f190582)) (q (w 0x30dc0e5891307fe 0x8c476892b0086 0x1cdc00180950002 0x1c72011c00700c2) (w 0x9243fd85c121e2 0xf6c19d8a711cee 0x40cc53e8a7910e6 0x4643de87c7019a)))) (q (q (q (w 0x38c37e82f31d2e 0xa8c733404383ae 0xc145498c55027e 0x101c77c82bb088a) (w 0x30a40288cd304ae 0xd7c3e98ebb0a02 0x1c0c000808907f2 0x34844a2404f8eea)) (q (w 0x8ca028c5c10b92 0x273402880730122 0x75c02189b5009e 0x283450588ff1246) (w 0x1c0c000802313c2 0x25403087750dd2 0x8e0468003000e 0x10e0008f191451))) (q (q (w 0x101c1c7810912b9 0xd7c3e985c116a6 0x1c0c0008fad07f2 0x1cdc0018775012a) (w 0x1f2027c00706c2 0x6fc218405181c6 0x1444e8835f009e 0x249c07180431372)) (q (w 0x2540118361140e 0x8e0308003000e 0x288c288821916b9 0x1c3c28b4b1202) (w 0x241c3ee8a46809f 0x22d46928a7c80a3 0x17e071811900ea 0x243c1d685a10801))))) (q (q (q (q (w 0x144236877d00be 0x263c4ee405f8002 0xff2039c7dd0232 0x17c039890f0b42) (w 0x15cc288800100a2 0x2bb419040518006 0x1dbc39886790e96 0xffc09a85c11032)) (q (w 0x1b941d685a10efa 0x448788f911de 0x76c0e2857303ba 0x417c030805103ae) (w 0xc0008023009e 0x11b40eb808e80a3 0x26f44e2836b0b42 0xc000804f00a2))) (q (q (w 0x3e0c365404f8046 0x2cac4518e49095e 0x1abc39987350cd2 0x3a34433886d0d4e) (w 0x16842ff8053175e 0x14440eb86e5075a 0x279450d89011446 0xc00080070f0a)) (q (w 0x16846998a3480a3 0x17e0008a47075a 0x101a039c07715b1 0x19e427c8e710212) (w 0x134c3698fad1b3a 0x11b4071807280eb 0x3c4431340738a22 0x12bc7c18b2b1146)))) (q (q (q (w 0x199c433886d0b8e 0x4d435787350cd2 0x14c1698baf0bfe 0x243c37283ad0b42) (w 0x1bf423680730422 0x52202fc51100be 0x16841fc81350b82 0x23e41d786e5075a)) (q (w 0x75c0ed9045121e 0x184000805f037e 0x8c028804f0006 0x24aa027c0030ae6) (w 0xd3a028c0011e32 0x2dbc3e685c10212 0x24ac236851100ee 0x17e028891b0002))) (q (q (w 0x11b402f84831239 0x1c49280011256 0x1a24068405f8006 0xf642f282e70706) (w 0xf140a4844108e2 0xd7c48988cb00e7 0x72c0ef877d07f2 0x246c02f81bf186e)) (q (w 0x2494001800100a2 0x15cc4764051800e 0x184001804f00a2 0x1f7447f404f8046) (w 0x1c0018573140a 0x13c0118a131246 0x7cc614805280a3 0xd7c81f81490e62)))))) (q (q (q (q (q (w 0x231415440538816 0xb1400e881d10d2 0x17244a28053139a 0x27842e085c30b8e) (w 0x38c2d086e5141a 0x94002401d83ae 0x1f3c3e48319030e 0x45c089816917e6)) (q (w 0x21cc3598735021a 0xd942258111030a 0x38c0eb801d1216 0x28144f0800311fe) (w 0x16841d686e5000e 0x248c02889b50ae6 0x184001804f1426 0x125403340058046))) (q (q (w 0x3204666814d0a5a 0x8ec3de88351906 0x19e400c8cb113de 0x1dbc08486d30e62) (w 0xfe41af834f1f5a 0x11b437e80e30efa 0x662e083ad0dca 0x27a400c89bb13a1)) (q (w 0x451480e31456 0x353c02189b9075a 0x281c50b89270046 0xc030800706c2) (w 0x183c03a4019800a 0x1df423687030002 0x289c00ec35f07f2 0x26e40008a2913a2)))) (q (q (q (w 0xa46dd40258086 0x11b437e80e3004a 0x249c00c80011452 0x1c1b08a07142e) (w 0x66002800300c2 0x1df41fc835f00e5 0x7044e888df1292 0x640df81d503a6)) (q (w 0x285c49380431372 0x8c0028361140e 0xc000800700c2 0x662b98910800b) (w 0xa011c2270d59 0x1600280258ade 0x4343928bdd19ed 0x12014ca71022e))) (q (q (w 0x282a002c0030ad6 0x29e43e2885b1b36 0x46476387fd100a 0x13e3c289008087) (w 0x90c7638119041d 0x254511405185e6 0x291c7358a4880a7 0x17e00180050002)) (q (w 0xef450a8f1903ed 0x1e0c6b68e6b0d8e 0x1bac0bd80010b7a 0x1f5c327846e80c3) (w 0x2b1c1af80b503d6 0x3c6403b89531aaa 0xd24288846d0636 0x140308d4f1426))))) (q (q (q (q (w 0x15cc000800700a6 0x6202fc05f0006 0x1402f838b1cd6 0x2cac6c1405f8006) (w 0x26bc41a844314e6 0x17842368f191b62 0x16f4049842f0b82 0x27744ef8511158e)) (q (w 0x17c4e889cd13aa 0xc02980050002 0x17e001856f000e 0x16a030c51b10e9) (w 0x29243c98093071e 0x282a02dc00103c2 0x16f4000805b0ade 0x25cc539848c80b7))) (q (q (w 0x2d2414180171036 0x2a4c1c785c10cbe 0x278450a87930126 0x40cc2b782df141a) (w 0x1bf42de81e102f6 0x2d3a033c05b154e 0x312c1c7865f0cf2 0x1dd43c98a930816)) (q (w 0x285411989b50e06 0x19c08c856f05be 0x142de805b154e 0x514001800700a6) (w 0x69202dc05f03c2 0x402d8a47154e 0x17c003800300a6 0x110c44e8d2e80b7)))) (q (q (q (w 0x2a4c21788c70cbe 0x1c2451987370eea 0x28a42368f191372 0x14c16f8b010002) (w 0xc6a785bd000e 0x289c307842a80cf 0x102c32f8c4b0cf2 0x11b451987751526)) (q (w 0x16f40008a290dfa 0x252458087091a9e 0x19c08c81131372 0x1c029800500b6) (w 0xa02dc05f0006 0x16c55d406783ba 0x2484350827880e7 0x1e747c683911f7e))) (q (q (w 0xdfc037867d01d2 0x47c007811b04ea 0x1bf410882df0486 0x312a007c51108da) (w 0xf6c5398b2b1b06 0x197c34d9065113a 0x24c549838f0b82 0x15dc38187750f26)) (q (w 0x19c039848b0a22 0xc02980050b7a 0x1c02d836105be 0x234487405f80be) (w 0x17e202dc05b00be 0x15ac02d405f9a8a 0x165c204405b8006 0x2fbc32c8155176a))))))) (q (q (q (q (q (q (w 0x201461187c510de 0x2182033c0771006 0x1c240698a250efa 0x281403381b5136e) (w 0x279450e80011436 0x1bac001800700b6 0x2d041da40678006 0x72c0ef894711ba)) (q (w 0xc00280d300ce 0x23140164067800e 0xb7c319804b06e6 0x19c4e783a103c2) (w 0x16c3728a0500ee 0x450d8a1d13ca 0x9601280070006 0x1f1c32a88730701))) (q (q (w 0x51c2a287bf0f7a 0x26f43e6815305e6 0x1cc41af805720be 0x292401a903f086a) (w 0x27c437285c10b86 0x14446a3894d1482 0x1dc082800113aa 0x8541878e8c805b)) (q (w 0x1f6c3f688a315ae 0x1524439886910da 0x17f46e984b70232 0x1a3485a8b6f0dc2) (w 0x29044f886e5005a 0xb603b85110002 0x5ac0a180a30509 0x105c0dd81bd0e2a)))) (q (q (q (w 0x1dbc39f835f1df2 0xd41ff903f086a 0x27540f585c11492 0x30f45ee404b8002) (w 0x39406e82cd17fa 0x14f407c80430b3a 0x144452089f10dca 0xdba021c2f31416)) (q (w 0x10c01389850b2e 0x15c82f89bd04b6 0x12c01a83b506be 0x275401681df11c6) (w 0x27c40a28005000e 0x351c4a680771482 0x402d8a0b0a22 0xd0457140278006))) (q (q (w 0x9c1d081e10906 0xc0008a0b00ee 0x45c5ee402780b6 0x1d1c197837d058e) (w 0x17bc1e187f3095e 0xb62e186e50772 0xd7c1fb81eb0291 0x26c450089c91282)) (q (w 0xc92016c5c1005a 0xb476889850b3a 0x21b4687827718d2 0x29fc539812d114e) (w 0x20f461187c717e6 0x8fc41f8837106a 0x1dc5538d4717de 0x1bf4372846d0a22))))) (q (q (q (q (w 0x105c1c78714805b 0x228c02682f70e96 0x216c469880d176e 0x19e44da81190486) (w 0x1cfc21a876f06be 0x40fc3be83ff0e62 0x278450686fd0dca 0x28542e489450b82)) (q (w 0x1f044044035805a 0xd1c021c81f094e 0x27341d081e11692 0x1b942e185c7006a) (w 0xd601689e1141a 0xd1c1b2911720c1 0x12e37e86e50046 0x219c358852b0761))) (q (q (w 0x2f0407280dd1172 0x464121805117f6 0xed41af89b505e6 0x72c0ef894511b6) (w 0x1df437e86e50096 0x3c0a025ca0d142a 0x14f40618023068e 0x236c61481df1326)) (q (w 0x33944da835f016a 0x1b9450a877d0096 0xd401689e1141a 0x30e487690608047) (w 0x442c16787c3151a 0x129c57e8f551012 0x12e23984750dfa 0x251460482cb0e29)))) (q (q (q (w 0x16740be850d0cce 0x7ac1af846e809b 0x46411989b51aaa 0x14ac7458fc10212) (w 0x1df4026804b0b2e 0x1bf40a286e5142a 0xe641c789e1141a 0x3d741c3404b8756)) (q (w 0x10cc21c827d0606 0x4384835f07ee 0x222c261826880a3 0x219c35886b50a56) (w 0x3d9c5e0880d1172 0xbcc08c824310b6 0x251446d8051136a 0x12c0df81cb03be))) (q (q (w 0x283437e86e508e6 0xe3c01a802d13c2 0x12e01183ab0732 0x2bf45bc8c29047d) (w 0x28543be804d016a 0x1bf40a282d30186 0xd7c1c789e1141a 0x236a026cce5136a)) (q (w 0x72c0ef894500a2 0x33944da804d037e 0xe3c1cc83ab0096 0xd401686e50046) (w 0xd1c1b280428047 0xe840f08b490186 0x278401a8023139a 0xc013802d141a)))))) (q (q (q (q (q (w 0x9402d86e5000a 0x267a011c0030ade 0x52408488df037e 0x80c1fc834f016a) (w 0x1dc236835f1466 0x28a45038f191372 0x3ef2012c5c10002 0x13842e8850b0cce)) (q (w 0x85c45f88a11926 0xe8416f8e910026 0x27a4372802513a2 0x281c0008a291456) (w 0x29cc63e8bf68027 0x36c441f88350fda 0x2d446f851505c2 0x11b41af820307f2))) (q (q (w 0x45148f191372 0x281c00986651466 0x1c0118a170ade 0x4e001805b000a) (w 0x23e4477877d0869 0x1a477c87988047 0xffc47b876f05e6 0x8c477835f03d6)) (q (w 0x448385c10b92 0x57a011c8f90efa 0x1c542d68063024a 0x23241c3824717da) (w 0x3b8c09b8109106a 0x7ac23682f300d2 0x99a012c91107fe 0x73c017402785e6)))) (q (q (q (w 0x23dc1d780b51192 0x23e40008907004e 0x23dc00e8904804f 0x8c01388ef004a) (w 0x241c48888f90efa 0x3c034401d8002 0x2da4126400f85e6 0x2d241a3881f1e8e)) (q (w 0x4f441a40238a22 0x2a647ec4025906e 0x9488386671f7a 0x1b942e080230bde) (w 0x3a441d0846d0a22 0x227409687ee8047 0x1444875809b1052 0x2a94090402588da))) (q (q (w 0x322c45382c3048a 0x20f45f98a731656 0x1674012883f106a 0x102c011853d026a) (w 0x144410886e511de 0xb7c1d089110dfa 0x242400788f71d22 0x1c0c00e83a10cb6)) (q (w 0x15cc55d89071222 0x140bd80030002 0x4c1b0805b009e 0x1c84001856b000e) (w 0x1dfc1ff8eb08007 0x1e28f8060800b 0x21d2007c59d0891 0x3aca009c98d114a))))) (q (q (q (q (w 0x1f5200ec0030782 0x5c60483a30726 0x167c065402383b6 0x46481481b70f8a) (w 0x1246d3402583c2 0x25fc3e685c301c2 0x11b404186331796 0x1dc0f081050a22)) (q (w 0xc01d8012804f 0x1a6c16782ec805b 0xc7481c841c805f 0x206c4338f1b1b7a) (w 0x269c2e481d11d16 0x1c0419889b10516 0x67a01ac3e3023a 0x27c1238103002a))) (q (q (w 0x18dc01680070bca 0xc1ff828103fa 0x50c02e8010805b 0x27477381bd0792) (w 0x16cc00a8189081a 0xc0fa85db0502 0x173c2e68fc28023 0xdf42a683e90c5a)) (q (w 0xcc44d88995091e 0xba00ac11d14e6 0xbe33385a31b1e 0xcd419c823d1be9) (w 0xf9c1f487f88087 0x26c425387fb0086 0x166c01940438662 0xbc02140338a56)))) (q (q (q (w 0x474634801508d2 0xb5c3348dfe802b 0x1fc4021889304de 0xcc00a850b0a0a) (w 0x29fc19889b1023a 0xbe0e88238802b 0x39fc68182c918f5 0x26c44158bdd0a5a)) (q (w 0xc5a019c1190662 0x2fd2021c0030efe 0xd4469f90b10baa 0x2b52024c1d71216) (w 0x90c03486b70d72 0xe94063404b88da 0x219c44e8b490bf2 0xb7c1218f671036))) (q (q (w 0x40cc19e83e1095e 0x5a026c1e10232 0x1462f6800f072a 0x2a943e68725001d) (w 0x18cc288810516da 0x78416f807708da 0x15e27a8156801f 0x8620882210041)) (q (w 0x208c3e0886f0091 0x341c4918b49103e 0x1d0c47f89e1141a 0x2b6c098805680b7) (w 0xc1ad82fd0816 0x15d4140802080af 0x86001835b0e12 0x187c02b80a7127d)))))))) (q (q (q (q (q (q (q (w 0xc00089d513be 0x17615b8f7080af 0x18682b835311e9 0x19e03d807f02ad) (w 0xd5a034c0030651 0xc1d9406f8006 0x1d6001832c80e7 0x3d203dc0030501)) (q (w 0xc191407d8006 0x20e001810680ff 0xbf2044c003077d 0xc292408d8006) (w 0x24600183c0811f 0x2d42049c0030795 0xc09d40958006 0x27600183ce8137))) (q (q (w 0x62a04fc00306ed 0xc1c440a18006 0x29600184048147 0x106a053c0030831) (w 0xc21d40a98006 0x2be00182aa815b 0x115a058c003064d 0xc25240b58006)) (q (w 0x30e00184c6817b 0x13a2063c00309ad 0xc07540c98006 0x3460018c708197) (w 0x13d2069c0030845 0xc0f240d78006 0x37e001857481bb 0x19da071c0030b55)))) (q (q (q (w 0xc35d40e58006 0x3ae00186d481d3 0x2ca076c00308c5 0xc38240b38006) (w 0x3d6001844e81e7 0x1bc207bc0030899 0xc20840f98006 0x2ee00180ba81f7)) (q (w 0x33e207ec0030329 0xc39541038006 0x41e001872c820b 0x1ce201bc003006d) (w 0xc01f410b8006 0x43e0018d2c807f 0xd62088c0030d39 0xc1ad41158006))) (q (q (w 0x3fe00180fe823b 0x1e201dc0030075 0xc00640798006 0x48600181a2801b) (w 0xbaa005c0030015 0xc0dc41238006 0x49e001821a824b 0x402094c003038d)) (q (w 0x3e5451040038006 0x4ae6a78a568203 0x35606a8be91135 0x4b60388dc5122d) (w 0x55a098c3d704b1 0x37604480f301ba 0x1f603e808302ad 0x24c2041c7211475))))) (q (q (q (q (w 0xe3c1d3806900f6 0x1b6406340f38112 0x4a414d82368267 0x1ec04481990006) (w 0x26c09980d28007 0x31c36c800281a7 0x195c5b090e68253 0x276c03c890c8267)) (q (w 0xd3409880dc826b 0x474046800101ae 0x15a406340d78e12 0x16cc10080030db2) (w 0x3d4c4ca403b8076 0x194c40d817e818f 0xf8c2e48b3b134e 0x31400f80ca8263))) (q (q (w 0x4c44d386530f7a 0x3160f081190b92 0x44044c5850d0049 0x40a098c1e120de) (w 0x3a209bca7101b6 0x2e9462440e983d2 0x21ac5b48f388273 0x44043ce831d08b2)) (q (w 0x46c08f81db20de 0x1e7a09dc5990b3e 0x17f42538547181a 0x208c5b4886f063a) (w 0x167c2cc813b103e 0x46c08f81db0a22 0x11409c8b5a8277 0x269c3de889b008e)))) (q (q (q (w 0x11638085c9018a 0x11e08c8eef012d 0x20443e38a73125d 0x4644398867104a) (w 0x3162ac90a6812f 0x40e488083a30aae 0x17f487c85070ff2 0x11c1f083dd012e)) (q (w 0x7843808119019a 0x31401240478b3e 0x11c2f685c72202 0x1c0408c80cd0b3e) (w 0xf84777402583c2 0x7842fc8867012e 0x21141688096808f 0x31a062c1e10bfe))) (q (q (w 0x1434880881b0ab2 0x1c0408c80cd018a 0x31602385c703c2 0x31e5ac8d4b21ed) (w 0x177462b84991d0d 0xcbc28c41398cc2 0x328209ecb110c0a 0x26c009414185ba)) (q (w 0x270c02289508027 0x2bf2022c0d11362 0x21cc32b86592082 0x1f1c61c8c231046) (w 0x73451a87c30f8a 0x361435582f91d16 0x34403b81191e32 0x3c644ea414383c2)))))) (q (q (q (q (q (w 0x3c640684147935e 0x1a0434180128293 0xe408289108027 0x244403c89de829b) (w 0x270c0808a4480f3 0x1b220a8c48b0ad6 0x15bc52c4157881a 0x2aea0acca150e42)) (q (w 0x40bc880415b8e42 0x63433c8a710d26 0xf841ee8773012e 0x2914062870b07b6) (w 0x1c040668a3b05be 0x171c2e081e10232 0x3160688a4b008e 0x29cc538803317f9))) (q (q (w 0x1ac40d809714f2 0x38946fd813107c2 0x171c06282430496 0x24c401280cd008e) (w 0xdc452b87370222 0x26c416f84131496 0x1c0408c81e1028a 0x2222019c56f01a2)) (q (w 0x183c1ed85c11fca 0xb7c1218e25009a 0x4640f0870105f2 0x1da204bc66101a2) (w 0x21d40e486810242 0x2d32062c70b2056 0x1b6411080f30526 0x117c2dd8231024e)))) (q (q (q (w 0x18dc04b8a45018a 0x19842b3893100f6 0x28ec1b880450f1e 0x5144d880890826) (w 0x3a2c3a185430e42 0x34408c81e10e02 0x25e1158c08808b 0x1c84019856f0089)) (q (w 0x11a019c15b02b2 0x350449185c1004a 0x34408c8a130166 0x45058a0d1412) (w 0x1441128096804b 0x3a2c371804d0a72 0xf841ee802517c6 0x450590331c4a))) (q (q (w 0xcc5048a0d1422 0x56439089b105be 0x344380811903c2 0x157c50b403382b6) (w 0x295a022c0d1140e 0x43f2023c7210ade 0x28ba026c0330ade 0x1c8402680518ade)) (q (w 0xcfc78d821c809b 0x1f0443787510342 0x207c41180db0fa2 0xb7c7bd8ab11036) (w 0x2ef204bc1130b92 0x44c0998dfb198e 0x43bc2838476818b 0x3642ab8b150aa6))))) (q (q (q (q (w 0xd0c66d906681b3 0x5bc084836881e7 0x48613983750082 0xf6c1aa87df027d) (w 0x222c314841d0476 0x216442a8467104a 0x19c2a78007093e 0x1e9429485310a6e)) (q (w 0x183c309864701f2 0x51416f86210dfa 0x23439b85430112 0x49e076870f0016) (w 0x3b6419f858300bd 0x208c3e8886f0342 0xb7c7bd80971036 0x2e202fc1130b92))) (q (q (w 0xd5413e87e905d2 0x12a4256851f02f2 0x19d40048c550062 0x3c3414e8197046e) (w 0x2442de801d00ea 0x26046808900f6 0x1fa4055805506a9 0x125c24d809920ba)) (q (w 0x30407b810b093a 0xc6387808d10ea 0x1d434f829d00b1 0x1a0c0ba80af071a) (w 0x30ac118812f0a66 0x22412b8031095a 0x2410580ed011a 0xba2018c7370e1e)))) (q (q (q (w 0x3154045835504a2 0x13ec1788099016e 0x12a4340851b025e 0x156105870f011a) (w 0x19402a80d90061 0x2449880c500c6 0x291402f83db07ca 0x44c4c988e7024e)) (q (w 0xb7c209819b0b92 0x2c39b8543028a 0x28ec5258a2f0e1e 0x11c02680ed13f2) (w 0x56c0ac8721008a 0xa409b8ab08013 0x3a46e090b11262 0x239c5c087c110de))) (q (q (w 0x3dec079881f1046 0x28ec525873705be 0x197c707403193f2 0x3a400e807511ce) (w 0x1cdc044807b0122 0x4cc11f8120803b 0x239c10680710a2e 0x292c51781450826)) (q (w 0x188449889511476 0x38dc702848880ab 0x19c00387df093e 0x1e94298853700aa) (w 0x1884309864701f2 0xcc439b85430112 0x74205870f0016 0x2340768a2f12a2))))))) (q (q (q (q (q (q (w 0x384437810280ab 0x9ac096859f0fd6 0x45c772823b00c2 0x23416f8109021a) (w 0x8a02cc0710016 0xab41ba8023831a 0x50402085c30b8e 0xb7c28b80591326)) (q (w 0x6c43780288083 0xa7413282370fd6 0x2bc03a869f0442 0x42477290590476) (w 0x2c04682df0826 0x1ffc03a401b81da 0x1d343e282211046 0x1a4a014c2df02a6))) (q (q (w 0xac415682651706 0x1a7c13982210cbe 0xe3c1ba83a300ea 0x40a02cc2df0826) (w 0x208c06d886f14e2 0x1ac02c8b490aae 0x95c00d802900ca 0x1f402088e7070a)) (q (w 0x24c402a8a450e26 0x25442058031003a 0x292c51d89f90012 0x2c38780ed145e) (w 0x11c0268331011a 0x114390808905be 0x26d2004c15b02b2 0x2844509802501da)))) (q (q (q (w 0x56c00489e1140e 0x3c9a004c72102b2 0x311440d80cb0fa2 0x44c2e482df1ef6) (w 0x21c147401b81a2 0x1ebc1ca881d044a 0x143469c8ac915fa 0x19842b382df0a0e)) (q (w 0x38046028e5e803b 0x6c1f283df003a 0x264c014806500d6 0x23416f85c90226) (w 0x2c371814b0ace 0x6b200dc66101a2 0x3c409c86190d52 0x42c470084e30702))) (q (q (w 0x1f04451886f1b82 0x29cc5958a6b1702 0x207440f88211046 0x344371814b1036) (w 0x2e1434b401d8cc2 0x9cc11082b1055a 0xe3c1ba83a500ea 0x6c00e8b49083a)) (q (w 0x19842b3893100f6 0xb7c5258a3b13f2 0xcc400487210112 0x15bc0ad800b011a) (w 0x6e3908051009a 0x6c50380331369 0x23408e8068804b 0x1ec5a4838f004a))))) (q (q (q (q (w 0x3440f0805b003a 0x28344f08a071422 0x1c84004801b1412 0x2240ad814505be) (w 0x284200dc5690013 0x242b5801b0e42 0x6e4d98a248013 0x39200ec7211e41)) (q (w 0x4ec6ef40258b7a 0x1444757804b111a 0x2da47e2879c8063 0x17fc422886b1f7e) (w 0xb7c09d811b023e 0x8f406740338a22 0x10616f8aa10c6a 0x33402083e10045))) (q (q (w 0xe4c1d180330b1e 0x8e018851105be 0x228c43780af15ed 0x170441088230392) (w 0x29140118ae31692 0x144416f84130062 0xccc4a88a4b0e6e 0x94019c93103b6)) (q (w 0x20c76e833312a2 0x150c3908f3d21fa 0x2487d8d5d003a 0x9623289b10112) (w 0x204476905f0061 0x2544828909120e 0x2c9c2b98361009e 0x2cc32480190ac2)))) (q (q (q (w 0x119401280010e2e 0x664d880090916 0x34408887010065 0x28bc51d8a571386) (w 0x104c1b88d5d0e42 0x960a289b10112 0x28cc4e381491491 0xce06883d08063)) (q (w 0xbfc0f080231255 0x3c6408c8a29146a 0x246a011c2df0356 0x8c4dc89bd004e) (w 0x417c18d81ab0166 0x6401280010066 0x6600482df1362 0x3fc08a80a90245))) (q (q (w 0x224390890d1442 0xbc5224023811a 0x2544057810912f2 0x454053812501f6) (w 0x8c3908f3d01fe 0x534076870f21f6 0x224004841308ca 0x43ea011c019011a)) (q (w 0x27e4065402581a2 0x3b6c0868aa50306 0x42c40a981551a2a 0x20843e1886d1692) (w 0x2403b82df01ce 0x9404190fb004f 0x1f0c075800c805f 0x2c28880e71a8e)))))) (q (q (q (q (q (w 0x3b4518403380ee 0x14c60580331466 0x4742b086490e5e 0x8c01780010e12) (w 0x2424580190016 0x1c8c52c40198112 0x1c8478e4023938e 0x8e0118a3e805f)) (q (w 0x17f482085090055 0x134419b402b8826 0x105409488910b2a 0x3842019c38f074a) (w 0xcc83289f307b6 0xac0f188e70026 0x3abc7e28a450e16 0x2cac5b4886f1e02))) (q (q (w 0x79c412881114fe 0x227c44e88a1114e 0x38044a881b31152 0x3fc01a86610dc6) (w 0x292c51d89c31262 0x26a40118721121a 0xb7c01785431dba 0x104c3c782110916)) (q (w 0x43ec28880190e86 0xa4c44f40238012 0x454700822101de 0x1c844868a3b020a) (w 0x43ec2888023011a 0x64044800905be 0x3c0413f8afc8047 0x89453f867b0cfa)))) (q (q (q (w 0x161444f884d1112 0x380430782430dfe 0x23dc48386610dc6 0x84416f89051212) (w 0x37c338402b8a22 0x1b8c28885850442 0x240c483802b0cc2 0x8c0008573120a)) (q (w 0x9a011c0190012 0x945178a3b03c2 0x26f2013c0230e42 0x417c0d58143001e) (w 0x3e4d882df01a2 0x26e45148f1907a1 0x3e38b8001001e 0x35c3b18f4f0159))) (q (q (w 0x474051878b0042 0x3c046800b0e12 0x9c00086130c92 0x643a1802300ee) (w 0x122c16f84130112 0x15743d0400f8012 0x15b4482401988ca 0x55c0694021801e)) (q (w 0x176c0fa85b30022 0x643718e588023 0x642b6890c8033 0x3c004802f0042) (w 0x1c842ae8a208033 0x4600980108043 0x3b743d087190255 0x4e2f580210a86))))) (q (q (q (q (w 0x4200dc01b14b1 0x24c4473807b03fe 0x291416a80c712a2 0x270c080811901aa) (w 0x150c00d87211476 0x1dc1b880130042 0x122c2098019028a 0x3a008c00f0012)) (q (w 0x1fc01440138042 0x2ccc00680b10226 0x296452b8a2d0eee 0x2c04680890e42) (w 0xafc04d400d80ee 0x7b477281bd0006 0x44c4a8840b0bb6 0x1ec2d980290212))) (q (q (w 0x2964005808d0112 0x130439283668007 0x26ec07080170b36 0x24c41d3861505aa) (w 0x28ec4fc86610006 0x4c00687211496 0x44005801900ee 0xe007800905be)) (q (w 0xe001856b001d 0x2600187210269 0x10b43b784290179 0x2e405f84fb09fa) (w 0x174473800700ce 0xa7414b8595006e 0x1cdc4b1861d1e1a 0x214047803f0192)))) (q (q (q (w 0x28bc5088ad314ae 0x43fc87e872114b2 0x240448003004a 0x2e0128008800f) (w 0x23c01c80f501b9 0x43fc0378cfb0186 0x1e0018007011a 0x942a18edd1d46)) (q (w 0x3c47f4400d8012 0x97453588a309c6 0x2f04428885504be 0x32c17d852d0f6e) (w 0x54c858801f029e 0x3d4a007c1190cc2 0x21cc5518241067e 0x1f1c53983151382))) (q (q (w 0x5f40a5800f0f7a 0x1b8c33081cb0b92 0x3dc46a58ae4801f 0x3c01689508023) (w 0x150c76e89b11262 0x292c52c800313b6 0x4447381451422 0x244e18a3b0cc2)) (q (w 0x3a843588e32801f 0x3802008c5a10b92 0x34744518d3904c2 0x36c434886d0f3e) (w 0x42c400f814f0092 0x75c0a585a102a6 0x4f2009c6e30cc2 0x1efc3de8a7f14f2))))))))) (q (q (q (q (w 0x3c2d080110026 0x270c33086e30232 0x345178a4b1476 0x26c401285431dba) (w 0x3600380090006 0x2e00589b3000d 0x28407e83f51489 0x24c405a807d0b42)) (q (w 0x1bc08780a501ea 0x276c52c8a2f1476 0x1c006808d0016 0x92003c0890006) (w 0x122c00481451be2 0x2e2b48007800e 0x29e461188a30029 0x44743df87bd0f86))) (q (q (w 0x3678c80770dc6 0xb2c28a8d611829 0x1cc083843f11ce 0x141ff806d0cf2) (w 0x3456089510bb6 0x3b740a881190e16 0x1dfc52585eb1386 0x24c401e8a3b0cc2)) (q (w 0x28840058a110076 0xc4ed8a590aba 0x160048721000e 0x8ec17081d31bf5) (w 0x10c6588ae711ce 0x1dc002808d00de 0x1574510800b1422 0x276c52c803b1262)))) (q (q (q (w 0xc00480070e42 0xc0688dcc800b 0x38a003c01d000a 0x15845128163150e) (w 0x1e00380050002 0x2aca004c5730009 0x2e00287170006 0x400488f9028e)) (q (w 0x3600380050006 0x27c41b826301bd 0xe6c02b8bef123a 0x2447c800b08da) (w 0x3408e80ed13ba 0x27244ef800713a2 0x44ea89d713a6 0x12003c003000a))) (q (q (w 0x3182003c0070ad6 0x400180790062 0x93c05d4003800a 0x27403980a100fa) (w 0xe400187090126 0x38a001c007000a 0x1400380011cea 0x42b580028003)) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h42 h52 h56 h63 h64 h106 h108 h114 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z819,(R Z4101 u63 63),Z819,Z819⟩,Z1591,(R u108 Z2462 108)⟩,⟨⟨(R Z191 u84 84),Z3782,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u85 Z1069 85),Z1811,Z2849⟩,⟨⟨Z502,Z3930,Z502,Z502⟩,(R u121 Z1271 121),Z2011,(R u57 Z3015 57)⟩,⟨⟨Z688,Z4006,Z688,Z688⟩,(R u85 Z1481 85),(R u37 Z2284 37),Z3302⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4130,Z883,Z883⟩,Z1633,Z2594⟩,⟨⟨Z336,Z3828,Z336,Z336⟩,(R u85 Z1111 85),(R u37 Z1876 37),(R u57 Z2916 57)⟩,⟨⟨Z533,Z3948,Z533,Z533⟩,Z1325,Z2052,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64) u188 188)⟩,⟨⟨Z747,(R Z4042 u114 114),Z747,Z747⟩,Z1513,Z2345,Z3328⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨(R u20 Z944 20),Z4148,(R u20 Z944 20),(R u20 Z944 20)⟩,Z1657,Z2645⟩,⟨⟨Z406,Z3877,Z406,Z406⟩,(R u85 Z1168 85),(R u37 Z1907 37),(R u121 Z2932 121)⟩,⟨⟨Z561,Z3967,Z561,Z561⟩,Z1372,(R u106 Z2168 106),Z3155⟩,⟨⟨Z778,Z4060,Z778,Z778⟩,Z1538,Z2382,Z3434⟩⟩,⟨⟨⟨Z139,Z3746,Z139,Z139⟩,(R u20 Z1001 20),(R u106 Z1753 106),(R u56 Z2764 56)⟩,⟨⟨Z470,(R Z3910 u114 114),Z470,Z470⟩,(R u56 (R u20 Z1201 20) 56),(R u37 Z1960 37),(R u57 Z2950 57)⟩,⟨⟨Z612,Z3988,Z612,Z612⟩,Z1430,(R u108 (R u106 Z2252 106) 108),Z3239⟩,⟨⟨Z796,Z4079,Z796,Z796⟩,Z1558,Z2425,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z825,(R Z4106 u114 114),Z825,Z825⟩,Z1597,(R u108 Z2478 108)⟩,⟨⟨Z284,Z3787,Z284,Z284⟩,(R u21 Z1077 21),Z1817,(R Z2855 u120 120)⟩,⟨⟨Z512,Z3934,Z512,Z512⟩,Z1288,Z2022,(R u121 Z3029 121)⟩,⟨⟨Z705,Z4012,Z705,Z705⟩,(R u85 Z1490 85),(R u101 Z2304 101),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z898 20),Z4134,(R u20 Z898 20),(R u20 Z898 20)⟩,Z1638,(R Z2618 u52 52)⟩,⟨⟨(R Z349 u69 69),Z3832,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R u57 Z2920 57)⟩,⟨⟨Z544,(R Z3953 u114 114),Z544,Z544⟩,Z1337,Z2064,Z3096⟩,⟨⟨Z757,Z4047,Z757,Z757⟩,Z1517,Z2359,Z3337⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z954,(R Z4153 u63 63),Z954,Z954⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2696 u84 84) u114 114) u120 120)⟩,⟨⟨(R u65 Z434 65),Z3895,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1180,(R u37 Z1913 37),(R u121 Z2936 121)⟩,⟨⟨Z567,Z3972,Z567,Z567⟩,Z1384,Z2190,(R Z3180 u64 64)⟩,⟨⟨Z783,Z4065,Z783,Z783⟩,Z1542,Z2389,Z3446⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3759,(R u20 Z151 20),(R u20 Z151 20)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),Z1770,(R u56 Z2768 56)⟩,⟨⟨(R Z481 u42 42),Z3916,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1230 u84 84) u120 120),(R u37 Z1972 37),(R u121 Z2973 121)⟩,⟨⟨(R Z644 u5 5),Z3992,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1439,(R u108 (R u106 Z2260 106) 108),Z3258⟩,⟨⟨Z805,Z4085,Z805,Z805⟩,Z1570,Z2430,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4111,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1603,Z2511⟩,⟨⟨Z290,Z3816,Z290,Z290⟩,(R u85 Z1103 85),(R (R Z1842 u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z518,(R Z3939 u63 63),Z518,Z518⟩,(R Z1309 u28 28),(R u56 Z2028 56),(R u121 Z3039 121)⟩,⟨⟨Z719,(R Z4016 u63 63),Z719,Z719⟩,Z1501,(R u101 Z2322 101),Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,Z4139,Z908,Z908⟩,Z1644,Z2629⟩,⟨⟨Z382,Z3854,Z382,Z382⟩,(R u21 Z1144 21),(R u101 Z1894 101),(R u57 Z2924 57)⟩,⟨⟨Z550,Z3958,Z550,Z550⟩,Z1341,(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨⟨Z766,Z4051,Z766,Z766⟩,Z1521,(R u106 Z2367 106),Z3397⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,Z4159,Z980,Z980⟩,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z447 65),Z3899,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u56 Z1191 56),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3978,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1391,(R Z2194 u44 44),(R Z3184 u64 64)⟩,⟨⟨Z787,Z4070,Z787,Z787⟩,Z1546,(R Z2406 u63 63),Z3460⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3763,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u21 Z1050 21),Z1775,Z2799⟩,⟨⟨Z491,Z3920,Z491,Z491⟩,Z1235,(R u101 Z1988 101),(R u121 Z2979 121)⟩,⟨⟨Z650,Z3998,Z650,Z650⟩,(R Z1445 u84 84),(R u108 (R u106 Z2264 106) 108),Z3262⟩,⟨⟨Z809,Z4089,Z809,Z809⟩,Z1582,Z2444,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4125 u114 114),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1628 u28 28) u64 64),(R Z2562 u52 52)⟩,⟨⟨(R Z298 u69 69),Z3824,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u108 Z1852 108),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z522,Z3944,Z522,Z522⟩,Z1313,Z2033,(R (R (R (R Z3073 u44 44) u52 52) u64 64) u188 188)⟩,⟨⟨Z723,Z4037,Z723,Z723⟩,Z1507,Z2333,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z933 u84 84) u114 114),(R Z4143 u114 114),(R (R Z933 u84 84) u114 114),(R (R Z933 u84 84) u114 114)⟩,Z1653,Z2641⟩,⟨⟨Z402,Z3873,Z402,Z402⟩,(R u85 Z1158 85),(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨⟨Z556,Z3962,Z556,Z556⟩,(R Z1364 u28 28),(R u108 (R u106 Z2147 106) 108),(R u121 Z3137 121)⟩,⟨⟨Z773,Z4056,Z773,Z773⟩,Z1532,(R u106 Z2372 106),Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z985 u84 84),(R Z4166 u63 63),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1728,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z459,Z3905,Z459,Z459⟩,(R u56 Z1197 56),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R u108 Z598 108),Z3984,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1423,(R u108 Z2205 108),Z3207⟩,⟨⟨Z792,Z4074,Z792,Z792⟩,Z1551,Z2416,Z3488⟩⟩,⟨⟨⟨Z172,Z3775,Z172,Z172⟩,(R u85 Z1062 85),Z1797,Z2806⟩,⟨⟨Z497,Z3925,Z497,Z497⟩,(R u57 Z1248 57),(R u101 Z1998 101),(R u57 Z3002 57)⟩,⟨⟨(R Z670 u69 69),(R Z4002 u114 114),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1456 21),(R u108 Z2274 108),Z3294⟩,⟨⟨Z814,Z4097,Z814,Z814⟩,Z1586,(R (R Z2458 u44 44) u64 64),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z820,(R Z4102 u63 63),Z820,Z820⟩,Z1592,(R u108 Z2473 108)⟩,⟨⟨(R Z192 u84 84),Z3783,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u85 Z1073 85),Z1812,Z2850⟩,⟨⟨(R u106 Z503 106),Z3931,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1274 121),Z2016,(R u121 Z3026 121)⟩,⟨⟨Z690,Z4007,Z690,Z690⟩,(R u85 Z1482 85),(R u37 Z2285 37),Z3303⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z894 20),Z4131,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1634,Z2613⟩,⟨⟨Z343,Z3829,Z343,Z343⟩,(R u85 Z1112 85),(R u37 Z1879 37),(R u57 Z2917 57)⟩,⟨⟨Z539,Z3949,Z539,Z539⟩,Z1326,Z2055,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64) u188 188)⟩,⟨⟨Z753,Z4043,Z753,Z753⟩,Z1514,Z2349,Z3331⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z945 20),Z4149,(R u20 Z945 20),(R u20 Z945 20)⟩,Z1658,Z2646⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1169 85),(R u37 Z1908 37),(R u121 Z2933 121)⟩,⟨⟨Z562,Z3968,Z562,Z562⟩,Z1373,Z2170,Z3158⟩,⟨⟨Z780,Z4062,Z780,Z780⟩,Z1539,Z2383,Z3436⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,(R (R u20 Z1010 20) u28 28),(R u106 Z1756 106),(R u56 Z2765 56)⟩,⟨⟨Z471,Z3911,Z471,Z471⟩,(R u56 Z1202 56),(R u37 Z1961 37),(R u57 Z2951 57)⟩,⟨⟨Z618,Z3989,Z618,Z618⟩,Z1432,(R u108 (R u106 Z2253 106) 108),Z3241⟩,⟨⟨Z797,Z4080,Z797,Z797⟩,Z1559,Z2427,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z826,Z4107,Z826,Z826⟩,Z1598,Z2485⟩,⟨⟨Z285,Z3789,Z285,Z285⟩,(R u21 Z1078 21),Z1818,(R Z2856 u120 120)⟩,⟨⟨Z515,Z3935,Z515,Z515⟩,Z1294,(R u56 Z2023 56),(R u121 Z3036 121)⟩,⟨⟨Z707,Z4013,Z707,Z707⟩,(R u85 Z1493 85),(R u101 Z2311 101),(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z899 20),Z4135,(R u20 Z899 20),(R u20 Z899 20)⟩,Z1641,(R Z2619 u52 52)⟩,⟨⟨(R Z352 u69 69),Z3833,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1890 101),(R u57 Z2921 57)⟩,⟨⟨Z545,Z3954,Z545,Z545⟩,Z1338,(R u57 Z2076 57),(R u108 Z3097 108)⟩,⟨⟨Z760,Z4048,Z760,Z760⟩,Z1518,(R u106 Z2361 106),Z3339⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z956,Z4156,Z956,Z956⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2699 u84 84) u114 114) u120 120)⟩,⟨⟨(R u65 Z440 65),Z3896,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,(R u101 Z1932 101),(R u121 Z2937 121)⟩,⟨⟨Z576,(R Z3973 u114 114),Z576,Z576⟩,Z1388,(R Z2191 u44 44),(R Z3181 u64 64)⟩,⟨⟨Z784,Z4066,Z784,Z784⟩,Z1543,Z2391,Z3447⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3760,(R u20 Z155 20),(R u20 Z155 20)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),Z1771,Z2770⟩,⟨⟨(R Z484 u42 42),(R Z3917 u63 63),(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1231 u84 84) u120 120),(R u101 Z1985 101),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z645,Z3993,Z645,Z645⟩,(R Z1441 u84 84),(R u108 (R u106 Z2261 106) 108),Z3259⟩,⟨⟨Z806,Z4086,Z806,Z806⟩,(R Z1577 u63 63),Z2435,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4112,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1606,(R Z2537 u114 114)⟩,⟨⟨Z291,Z3820,Z291,Z291⟩,(R u85 Z1104 85),(R (R Z1843 u44 44) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z519,Z3940,Z519,Z519⟩,(R Z1310 u28 28),Z2029,(R u121 Z3040 121)⟩,⟨⟨Z720,Z4034,Z720,Z720⟩,Z1503,Z2325,Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z4140 u63 63),Z926,Z926⟩,Z1647,Z2630⟩,⟨⟨Z395,Z3861,Z395,Z395⟩,(R u21 Z1145 21),(R u101 Z1895 101),(R u57 Z2925 57)⟩,⟨⟨Z551,Z3959,Z551,Z551⟩,Z1358,(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57)⟩,⟨⟨Z770,Z4052,Z770,Z770⟩,Z1527,(R u106 Z2368 106),Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z981,(R Z4160 u63 63),Z981,Z981⟩,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z449 65),Z3901,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u56 Z1192 56),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3979,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1392,(R Z2195 u44 44),Z3200⟩,⟨⟨Z788,(R Z4071 u114 114),Z788,Z788⟩,Z1547,Z2411,Z3465⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,(R u21 (R Z1059 u5 5) 21),Z1782,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u106 Z492 106),Z3921,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1239 57),(R u101 Z1995 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z654,Z3999,Z654,Z654⟩,(R Z1446 u84 84),(R u108 (R u106 Z2265 106) 108),Z3263⟩,⟨⟨Z811,Z4090,Z811,Z811⟩,Z1583,Z2450,Z3521⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R u85 (R u65 Z868 65) 85),Z4126,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1629 u28 28) u64 64),(R Z2563 u52 52)⟩,⟨⟨Z331,Z3825,Z331,Z331⟩,(R u85 Z1108 85),(R u108 Z1855 108),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,(R Z1314 u28 28),Z2044,(R (R (R (R Z3074 u28 28) u52 52) u64 64) u188 188)⟩,⟨⟨Z724,Z4038,Z724,Z724⟩,Z1510,Z2339,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R Z4145 u114 114),Z936,Z936⟩,Z1654,Z2642⟩,⟨⟨Z403,Z3874,Z403,Z403⟩,(R u85 Z1159 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2929 57)⟩,⟨⟨Z557,Z3964,Z557,Z557⟩,(R Z1365 u28 28),(R u108 (R u106 Z2154 106) 108),(R u121 Z3138 121)⟩,⟨⟨Z774,(R Z4057 u114 114),Z774,Z774⟩,Z1533,(R u106 Z2373 106),Z3424⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z990 20),(R Z4167 u63 63),(R u20 Z990 20),(R u20 Z990 20)⟩,(R Z1734 u42 42),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z460,Z3906,Z460,Z460⟩,(R u56 Z1198 56),Z1957,(R u121 Z2945 121)⟩,⟨⟨Z599,Z3985,Z599,Z599⟩,Z1424,Z2222,Z3208⟩,⟨⟨Z793,Z4076,Z793,Z793⟩,Z1553,Z2418,Z3500⟩⟩,⟨⟨⟨Z174,Z3776,Z174,Z174⟩,(R u85 Z1064 85),Z1799,(R u56 Z2812 56)⟩,⟨⟨(R u106 Z498 106),Z3926,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u57 Z1251 57),(R u101 Z1999 101),(R u57 Z3003 57)⟩,⟨⟨Z671,Z4003,Z671,Z671⟩,(R u21 Z1461 21),Z2276,Z3296⟩,⟨⟨Z815,Z4098,Z815,Z815⟩,Z1587,(R Z2459 u64 64),Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z822,Z4104,Z822,Z822⟩,Z1595,(R u108 Z2474 108)⟩,⟨⟨(R Z193 u84 84),Z3784,(R Z193 u84 84),(R Z193 u84 84)⟩,(R u85 (R Z1075 u69 69) 85),Z1813,Z2851⟩,⟨⟨(R u106 Z504 106),(R Z3932 u114 114),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u121 Z1277 121),(R u56 Z2017 56),(R u121 Z3027 121)⟩,⟨⟨Z694,Z4008,Z694,Z694⟩,(R u85 Z1487 85),(R u37 Z2291 37),Z3306⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z896 20),(R Z4132 u63 63),(R u20 Z896 20),(R u20 Z896 20)⟩,Z1636,(R Z2615 u52 52)⟩,⟨⟨Z344,Z3830,Z344,Z344⟩,Z1129,(R u37 Z1885 37),(R u57 Z2918 57)⟩,⟨⟨Z541,Z3951,Z541,Z541⟩,Z1335,(R Z2058 u120 120),Z3085⟩,⟨⟨Z754,Z4044,Z754,Z754⟩,Z1515,(R Z2351 u42 42),Z3333⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z946 20),Z4151,(R u20 Z946 20),(R u20 Z946 20)⟩,(R u37 (R u1 Z1666 1) 37),Z2681⟩,⟨⟨(R u1 Z411 1),Z3879,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1170 85),(R u37 Z1910 37),(R u121 Z2934 121)⟩,⟨⟨Z565,Z3969,Z565,Z565⟩,Z1375,Z2181,Z3178⟩,⟨⟨Z781,Z4063,Z781,Z781⟩,Z1540,Z2386,Z3437⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3756,(R u20 Z149 20),(R u20 Z149 20)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z1761 u114 114),(R u56 Z2766 56)⟩,⟨⟨Z473,Z3913,Z473,Z473⟩,Z1216,(R u37 Z1969 37),(R u57 Z2953 57)⟩,⟨⟨Z622,Z3990,Z622,Z622⟩,Z1433,(R u108 Z2255 108),Z3242⟩,⟨⟨Z801,Z4083,Z801,Z801⟩,Z1561,Z2428,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z829,Z4108,Z829,Z829⟩,Z1599,Z2488⟩,⟨⟨Z287,Z3791,Z287,Z287⟩,(R u21 Z1080 21),Z1825,(R u56 Z2863 56)⟩,⟨⟨Z516,Z3937,Z516,Z516⟩,Z1296,(R u56 Z2025 56),(R u121 Z3037 121)⟩,⟨⟨Z717,Z4014,Z717,Z717⟩,Z1496,(R u101 Z2317 101),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z901,Z4136,Z901,Z901⟩,Z1642,Z2626⟩,⟨⟨Z378,Z3835,Z378,Z378⟩,(R u21 Z1140 21),(R u101 Z1891 101),(R u57 Z2922 57)⟩,⟨⟨Z546,Z3955,Z546,Z546⟩,Z1339,(R u57 Z2080 57),(R u108 Z3098 108)⟩,⟨⟨Z761,(R Z4049 u63 63),Z761,Z761⟩,Z1519,(R u106 Z2362 106),Z3341⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z962,Z4157,Z962,Z962⟩,(R u101 (R u65 Z1692 65) 101),Z2700⟩,⟨⟨(R u65 Z441 65),Z3897,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u20 Z1187 20),(R u101 Z1934 101),(R u121 Z2938 121)⟩,⟨⟨(R Z587 u44 44),Z3974,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1389,(R Z2192 u44 44),(R Z3182 u64 64)⟩,⟨⟨Z785,Z4067,Z785,Z785⟩,Z1544,Z2395,Z3452⟩⟩,⟨⟨⟨Z156,Z3761,Z156,Z156⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),Z1773,Z2771⟩,⟨⟨Z486,Z3918,Z486,Z486⟩,(R (R Z1233 u84 84) u120 120),(R u101 Z1986 101),(R u121 Z2976 121)⟩,⟨⟨Z647,Z3994,Z647,Z647⟩,(R Z1442 u84 84),(R u108 (R u106 Z2262 106) 108),Z3260⟩,⟨⟨Z807,(R Z4087 u114 114),Z807,Z807⟩,(R Z1579 u63 63),Z2437,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3608,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4113 u63 63),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1609,Z2551⟩,⟨⟨Z293,Z3821,Z293,Z293⟩,(R u85 Z1105 85),(R (R Z1844 u44 44) u52 52),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z520,Z3941,Z520,Z520⟩,(R Z1311 u28 28),(R u56 Z2030 56),(R u121 Z3041 121)⟩,⟨⟨Z721,Z4035,Z721,Z721⟩,Z1504,Z2329,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z931 u84 84) u114 114),(R Z4141 u114 114),(R (R Z931 u84 84) u114 114),(R (R Z931 u84 84) u114 114)⟩,Z1648,Z2636⟩,⟨⟨Z400,Z3866,Z400,Z400⟩,(R u85 Z1156 85),(R u101 Z1896 101),(R u57 Z2926 57)⟩,⟨⟨Z554,(R Z3960 u63 63),Z554,Z554⟩,(R Z1362 u28 28),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨Z771,Z4053,Z771,Z771⟩,Z1529,Z2370,Z3401⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z982,(R Z4161 u63 63),Z982,Z982⟩,Z1712,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z450 65),Z3902,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u20 Z1193 20),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z3980 u63 63),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1393,(R u108 Z2197 108),Z3205⟩,⟨⟨Z789,Z4072,Z789,Z789⟩,Z1548,Z2412,Z3470⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3765,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1060 85),Z1785,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u106 Z495 106),Z3923,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u57 Z1242 57),(R u101 Z1996 101),Z2999⟩,⟨⟨(R Z666 u69 69),Z4000,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1449 21),(R u108 Z2266 108),Z3291⟩,⟨⟨Z812,Z4092,Z812,Z812⟩,Z1584,(R (R Z2456 u44 44) u64 64),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4127,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1631 u28 28) u64 64),(R Z2565 u52 52)⟩,⟨⟨Z334,Z3826,Z334,Z334⟩,(R u85 Z1109 85),(R u108 Z1858 108),(R u57 Z2914 57)⟩,⟨⟨Z531,Z3946,Z531,Z531⟩,Z1315,Z2046,(R (R (R (R Z3075 u28 28) u44 44) u64 64) u188 188)⟩,⟨⟨Z736,Z4040,Z736,Z736⟩,Z1511,Z2343,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z941 20),(R Z4146 u114 114),(R u20 Z941 20),(R u20 Z941 20)⟩,Z1655,Z2643⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,(R u85 Z1166 85),Z1905,(R u121 Z2930 121)⟩,⟨⟨Z558,Z3965,Z558,Z558⟩,(R Z1366 u28 28),(R u108 (R u106 Z2156 106) 108),(R u121 Z3143 121)⟩,⟨⟨Z775,Z4058,Z775,Z775⟩,Z1536,(R u106 Z2374 106),Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u20 Z992 20),(R Z1737 u42 42),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z462,Z3908,Z462,Z462⟩,(R u20 Z1199 20),Z1958,(R u57 Z2947 57)⟩,⟨⟨(R u108 Z601 108),Z3986,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1426,(R u108 (R u106 Z2250 106) 108),Z3209⟩,⟨⟨Z794,Z4077,Z794,Z794⟩,Z1554,Z2420,Z3501⟩⟩,⟨⟨⟨Z178,Z3778,Z178,Z178⟩,(R u85 Z1066 85),Z1801,(R u56 Z2813 56)⟩,⟨⟨Z499,Z3927,Z499,Z499⟩,(R u121 Z1265 121),(R u101 Z2000 101),(R u57 Z3013 57)⟩,⟨⟨Z677,Z4004,Z677,Z677⟩,(R u85 Z1475 85),(R u37 Z2278 37),Z3297⟩,⟨⟨Z817,Z4099,Z817,Z817⟩,Z1588,(R (R Z2460 u44 44) u64 64),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,Z4105,Z823,Z823⟩,Z1596,Z2475⟩,⟨⟨(R Z269 u5 5),Z3786,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1076,Z1815,Z2852⟩,⟨⟨(R u106 Z505 106),Z3933,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1282,(R u56 Z2019 56),(R u121 Z3028 121)⟩,⟨⟨Z697,Z4011,Z697,Z697⟩,(R u85 Z1488 85),Z2299,Z3309⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z897 20),(R Z4133 u114 114),(R u20 Z897 20),(R u20 Z897 20)⟩,Z1637,(R Z2616 u52 52)⟩,⟨⟨Z346,Z3831,Z346,Z346⟩,(R u21 Z1130 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57)⟩,⟨⟨Z543,Z3952,Z543,Z543⟩,Z1336,(R Z2060 u120 120),(R u108 Z3095 108)⟩,⟨⟨Z755,Z4045,Z755,Z755⟩,Z1516,(R Z2354 u42 42),Z3335⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z953,Z4152,Z953,Z953⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨⟨Z429,Z3881,Z429,Z429⟩,(R u85 Z1171 85),(R u37 Z1911 37),(R u121 Z2935 121)⟩,⟨⟨Z566,Z3971,Z566,Z566⟩,Z1378,Z2188,(R Z3179 u64 64)⟩,⟨⟨Z782,(R Z4064 u63 63),Z782,Z782⟩,Z1541,Z2387,Z3439⟩⟩,⟨⟨⟨Z150,Z3758,Z150,Z150⟩,(R (R u20 Z1012 20) u52 52),Z1765,(R u56 Z2767 56)⟩,⟨⟨Z476,Z3915,Z476,Z476⟩,Z1222,(R u37 Z1970 37),(R u57 Z2955 57)⟩,⟨⟨(R Z642 u5 5),Z3991,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1436,(R u108 Z2259 108),Z3245⟩,⟨⟨Z804,Z4084,Z804,Z804⟩,Z1565,Z2429,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z830,Z4109,Z830,Z830⟩,Z1600,(R u57 Z2490 57)⟩,⟨⟨Z288,Z3792,Z288,Z288⟩,Z1102,(R (R Z1839 u44 44) u52 52),(R u56 Z2875 56)⟩,⟨⟨Z517,Z3938,Z517,Z517⟩,Z1305,Z2026,(R u121 Z3038 121)⟩,⟨⟨Z718,(R Z4015 u63 63),Z718,Z718⟩,Z1500,(R u101 Z2320 101),(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z903,Z4138,Z903,Z903⟩,Z1643,Z2627⟩,⟨⟨Z379,Z3840,Z379,Z379⟩,(R u21 Z1142 21),(R u101 Z1892 101),(R u57 Z2923 57)⟩,⟨⟨Z548,Z3956,Z548,Z548⟩,Z1340,(R u121 (R u106 Z2093 106) 121),Z3100⟩,⟨⟨Z765,Z4050,Z765,Z765⟩,Z1520,Z2365,Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,Z4158,Z979,Z979⟩,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z443 65),Z3898,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u56 (R u20 Z1189 20) 56),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3976,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1390,(R Z2193 u44 44),Z3183⟩,⟨⟨Z786,Z4069,Z786,Z786⟩,Z1545,Z2400,Z3458⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3762,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1044 21),Z1774,Z2778⟩,⟨⟨Z488,Z3919,Z488,Z488⟩,(R (R Z1234 u84 84) u120 120),(R u101 Z1987 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z648,Z3997,Z648,Z648⟩,(R Z1444 u84 84),(R u108 (R u106 Z2263 106) 108),Z3261⟩,⟨⟨Z808,(R Z4088 u114 114),Z808,Z808⟩,Z1580,Z2439,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3610,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4124,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1627 u28 28),Z2560⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),(R u108 Z1846 108),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z521,Z3942,Z521,Z521⟩,(R Z1312 u28 28),(R u56 Z2031 56),Z3052⟩,⟨⟨Z722,Z4036,Z722,Z722⟩,Z1506,Z2332,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z932 u84 84) u114 114),(R Z4142 u114 114),(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,Z1650,Z2639⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,(R u85 Z1157 85),(R u101 Z1898 101),(R u57 Z2927 57)⟩,⟨⟨Z555,Z3961,Z555,Z555⟩,(R Z1363 u28 28),(R u108 (R u106 Z2145 106) 108),(R u121 Z3132 121)⟩,⟨⟨Z772,Z4055,Z772,Z772⟩,Z1530,Z2371,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z983 u84 84),Z4165,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1724,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z455,Z3903,Z455,Z455⟩,(R u56 (R u20 Z1195 20) 56),(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨(R u108 Z595 108),Z3983,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1421,(R u108 Z2201 108),Z3206⟩,⟨⟨Z790,Z4073,Z790,Z790⟩,Z1550,Z2414,Z3473⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3773,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1061 85),Z1788,(R Z2803 u120 120)⟩,⟨⟨Z496,Z3924,Z496,Z496⟩,(R u57 Z1245 57),(R u101 Z1997 101),(R u57 Z3001 57)⟩,⟨⟨(R Z669 u69 69),(R Z4001 u114 114),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1452 21),(R u108 Z2269 108),Z3293⟩,⟨⟨Z813,Z4093,Z813,Z813⟩,Z1585,(R Z2457 u44 44),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4128,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z1632 u28 28) u64 64),(R Z2567 u52 52)⟩,⟨⟨Z335,Z3827,Z335,Z335⟩,(R u85 Z1110 85),Z1867,(R u57 Z2915 57)⟩,⟨⟨Z532,Z3947,Z532,Z532⟩,Z1319,Z2050,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u188 188)⟩,⟨⟨Z740,Z4041,Z740,Z740⟩,Z1512,Z2344,Z3327⟩⟩,⟨⟨⟨Z87,Z3660,Z87,Z87⟩,⟨(R u20 Z943 20),(R (R Z4147 u63 63) u114 114),(R u20 Z943 20),(R u20 Z943 20)⟩,Z1656,Z2644⟩,⟨⟨Z405,Z3876,Z405,Z405⟩,(R u85 Z1167 85),(R u37 Z1906 37),(R u121 Z2931 121)⟩,⟨⟨Z560,Z3966,Z560,Z560⟩,Z1368,(R u108 (R u106 Z2158 106) 108),(R u121 Z3144 121)⟩,⟨⟨Z777,Z4059,Z777,Z777⟩,Z1537,Z2379,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u20 Z995 20),(R u106 Z1749 106),Z2753⟩,⟨⟨Z465,Z3909,Z465,Z465⟩,(R u56 (R u20 Z1200 20) 56),(R u37 Z1959 37),(R u57 Z2948 57)⟩,⟨⟨(R u108 Z611 108),Z3987,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1427,(R u108 (R u106 Z2251 106) 108),Z3210⟩,⟨⟨Z795,(R Z4078 u63 63),Z795,Z795⟩,Z1556,Z2424,Z3505⟩⟩,⟨⟨⟨Z180,Z3780,Z180,Z180⟩,(R u85 Z1068 85),Z1808,(R Z2832 u63 63)⟩,⟨⟨(R u106 Z501 106),Z3928,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1268 121),Z2009,(R u57 Z3014 57)⟩,⟨⟨Z684,Z4005,Z684,Z684⟩,(R u85 Z1478 85),(R u37 Z2281 37),Z3300⟩,⟨⟨Z818,Z4100,Z818,Z818⟩,Z1589,(R (R Z2461 u44 44) u64 64),Z3564⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
