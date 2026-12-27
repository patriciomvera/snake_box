import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2735402 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4362477615) (lf 123710025162959) (lf 98966650126366)) (node (lf 96217938927759) (lf 35738356211743) (lf 202317522370640) (lf 12214689846)) (node (lf 10330573015638421438472) (lf 8486430125394151096454) (lf 3424553) (lf 15033262176)) (node (lf 88521223381137) (lf 14832804037) (lf 3449251) (lf 88521223381137))) (node (node (lf 11074084997) (lf 169328347742228) (lf 53332690051105) (lf 12215148598)) (node (lf 29138736029715) (lf 105015642808479) (lf 2039929) (lf 13422362691)) (node (lf 1286173) (lf 1695939) (lf 3440961) (lf 16643981419)) (node (lf 6778298373) (lf 66526426882121) (lf 98965710602256) (lf 6778298373))) (node (node (lf 13355901063) (lf 136902151184567) (lf 1892455) (lf 15436374118)) (node (lf 117110136348821) (lf 141300197728433) (lf 141304359002337) (lf 16912449603)) (node (lf 8191210140627843104918) (lf 7449747535) (lf 3342667) (lf 8191210140627843104918)) (node (lf 162730942431240) (lf 68725987057741) (lf 100065759117336) (lf 162730942431240))) (node (node (lf 84122371432581) (lf 68723839311901) (lf 1958123) (lf 12080414772)) (node (lf 118207768879239) (lf 117111478853765) (lf 3350935) (lf 15436775526)) (node (lf 35736342732817) (lf 53331750395977) (lf 3391845) (lf 35736342732817)) (node (lf 11611185293) (lf 139103053717709) (lf 10940022812) (lf 11611185293)))) (node (node (node (lf 1597573) (lf 401453) (lf 123710025097375) (lf 109961766567966)) (node (lf 82209907429036952849055752) (lf 106115691405495) (lf 2072825) (lf 17047142454)) (node (lf 828750302635278484) (lf 12101460473106039095304) (lf 3162411) (lf 17047486560)) (node (lf 123705863938193) (lf 5839052823) (lf 3187075) (lf 123705863938193))) (node (node (lf 13221666949) (lf 1499191) (lf 12986944728738332016672) (lf 1597603)) (node (lf 86321931657363) (lf 7084410014100092207262) (lf 68726792364093) (lf 14362001475)) (node (lf 6936696433977169445004) (lf 1925339) (lf 3178821) (lf 2081003)) (node (lf 3691372583) (lf 53332287234073) (lf 109960827043856) (lf 3691372583))) (node (node (lf 1677795335) (lf 1116998273120764056) (lf 130857454854342) (lf 16912449571)) (node (lf 17044108140563) (lf 9445602264933327044768) (lf 141304358772929) (lf 117661166649416)) (node (lf 18144022470681) (lf 14966989007) (lf 3391835) (lf 18144022470681)) (node (lf 1417379) (lf 123709890978005) (lf 109961363914776) (lf 1417379))) (node (node (lf 900799099506311300) (lf 139101174472891) (lf 8389500973) (lf 136351522422836)) (node (lf 118209782145171) (lf 47834058006599) (lf 3490065) (lf 16913170556)) (node (lf 53328528744465) (lf 53331750363153) (lf 3539301) (lf 53328528744465)) (node (lf 7449468967) (lf 9298167940976811344076) (lf 10469531676) (lf 7449468967)))) (node (node (node (lf 1335443) (lf 4362477585) (lf 140202699612319) (lf 10604019742)) (node (lf 7674638256168252850316) (lf 106115691372703) (lf 2072757) (lf 117660629778496)) (node (lf 87421711769747) (lf 1044949476249747652) (lf 3391797) (lf 16643981412)) (node (lf 123708011454617) (lf 122060220711062) (lf 3441021) (lf 123708011454617))) (node (node (lf 9597689991) (lf 104465954168998) (lf 1153045214564941984) (lf 1736867)) (node (lf 86321931657349) (lf 1441187619047702560) (lf 1711436585126035516) (lf 819267)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 3457353) (lf 8117414155484147122316)) (node (lf 127005875298439) (lf 1558297154291458074) (lf 136349106503696) (lf 127005875298439))) (node (node (lf 40133852209157) (lf 1548349) (lf 136904835915977) (lf 100067638165556)) (node (lf 47830836387863) (lf 581699) (lf 1157564759124410592) (lf 13422649416)) (node (lf 35736342749209) (lf 16040714439) (lf 3375457) (lf 35736342749209)) (node (lf 1925295) (lf 121510733455517) (lf 10201366552) (lf 1925295))) (node (node (lf 95117487743109) (lf 139101174472877) (lf 1957999) (lf 12214362166)) (node (lf 118209782145159) (lf 118211393167559) (lf 3408153) (lf 126458199326806)) (node (lf 88521357631633) (lf 114912858284177) (lf 3408241) (lf 88521357631633)) (node (lf 11879702671) (lf 53332690034775) (lf 117658213859356) (lf 11879702671)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 8265145767599913156766) (lf 138549069316126)) (node (lf 10134659219) (lf 140200686117023) (lf 991287) (lf 15772155968)) (node (lf 120407060603027) (lf 1695949) (lf 3522871) (lf 15772467302)) (node (lf 319523) (lf 122060220711062) (lf 83572547584016) (lf 319523))) (node (node (lf 10134610055) (lf 106115288719541) (lf 195720318328900) (lf 15033720928)) (node (lf 117108257235077) (lf 141300197744829) (lf 140754602934462) (lf 1925187)) (node (lf 122606352326807) (lf 15906513101) (lf 3195211) (lf 122606352326807)) (node (lf 3288637449) (lf 122060556427418) (lf 86871619387416) (lf 3288637449))) (node (node (lf 4899151881) (lf 35738221977645) (lf 1925227) (lf 109963242962996)) (node (lf 118207768879251) (lf 11953832472922519257092) (lf 3227907) (lf 17047289928)) (node (lf 53330676293663) (lf 1712209) (lf 3490145) (lf 53330676293663)) (node (lf 3288703013) (lf 123709890928797) (lf 136349643374616) (lf 3288703013))) (node (node (lf 112711552868493) (lf 1564735) (lf 140203773255855) (lf 117659958689846)) (node (lf 10330320810210796666888) (lf 127007083520135) (lf 3211559) (lf 138552827412566)) (node (lf 106113677910169) (lf 123709085556881) (lf 3539313) (lf 106113677910169)) (node (lf 16040452263) (lf 53332689936415) (lf 136349911810076) (lf 16040452263))))) (node (node (node (node (lf 1106053) (lf 401455) (lf 140202833862871) (lf 105563719991326)) (node (lf 113810124972175) (lf 35738356146207) (lf 202317522370608) (lf 15772074038)) (node (lf 84122774184073) (lf 1646665) (lf 3457321) (lf 15772418144)) (node (lf 106113677893785) (lf 120960574849172) (lf 3473785) (lf 106113677893785))) (node (node (lf 13221568645) (lf 1387141674136010772) (lf 53332555800657) (lf 12885426211)) (node (lf 29139004497941) (lf 140200551833775) (lf 25233924184) (lf 13423370312)) (node (lf 33537050976269) (lf 1794255) (lf 3473729) (lf 16644923512)) (node (lf 55528894275589) (lf 48934106505241) (lf 105562780467216) (lf 55528894275589))) (node (node (lf 13356032135) (lf 136901614297241) (lf 131407277777095) (lf 1925283)) (node (lf 6641530511650192507012) (lf 7121298999747529801888) (lf 141304359002305) (lf 2080835)) (node (lf 8191210140627843104910) (lf 6375989319) (lf 3359063) (lf 8191210140627843104910)) (node (lf 483375) (lf 68725987057693) (lf 105563317338136) (lf 483375))) (node (node (lf 110510650499205) (lf 68723570810925) (lf 1941613) (lf 126455917625396)) (node (lf 118209782161559) (lf 117111747289221) (lf 3416479) (lf 1736811)) (node (lf 53328528777233) (lf 5436448841) (lf 3424613) (lf 53328528777233)) (node (lf 15906218125) (lf 121510330736797) (lf 98966515908636) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 4362477585) (lf 140202833862815) (lf 14228373534)) (node (lf 97316511015053) (lf 106115691405471) (lf 2040021) (lf 13087801408)) (node (lf 828746454143238280) (lf 12101460473106039078920) (lf 3244331) (lf 15435874404)) (node (lf 123708011454621) (lf 12617996333166656798742) (lf 3219847) (lf 123708011454621))) (node (node (lf 7231862348606289805445) (lf 1396149973036613654) (lf 12986944727638820388896) (lf 13422362659)) (node (lf 117108257235091) (lf 1581121) (lf 208915598770268) (lf 14362894422)) (node (lf 8117288054694580748428) (lf 1053962173398220994) (lf 3227973) (lf 138555109113976)) (node (lf 3691307015) (lf 66526963769369) (lf 14228258832) (lf 3691307015))) (node (node (lf 40133852209159) (lf 12685107355) (lf 130857454854310) (lf 16912769148)) (node (lf 47830433718291) (lf 9445602263833815416992) (lf 141304224751809) (lf 123158724870216)) (node (lf 35736342749213) (lf 16040730831) (lf 3178845) (lf 35736342749213)) (node (lf 1532077) (lf 139103322218715) (lf 14228324376) (lf 1532077))) (node (node (lf 900803498022609030) (lf 103916399665309) (lf 68726792429645) (lf 138550545711156)) (node (lf 100615985488007) (lf 56630687899719) (lf 3522833) (lf 2080980)) (node (lf 53330676293657) (lf 5436416017) (lf 3211631) (lf 53330676293657)) (node (lf 7449600047) (lf 9298167940976811278492) (lf 13087506460) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 106114751783057) (lf 140202699579599) (lf 126454441230366)) (node (lf 7674638256168252850312) (lf 140200686117047) (lf 1745077) (lf 123158187999296)) (node (lf 102815008792731) (lf 936859236700815496) (lf 3424565) (lf 16912449636)) (node (lf 123708011454609) (lf 14899929238) (lf 3473789) (lf 123708011454609))) (node (node (lf 10134560903) (lf 104465954168982) (lf 1153045214564843680) (lf 14362001443)) (node (lf 99516339658901) (lf 1441187619047604256) (lf 1153060608667254972) (lf 1597540)) (node (lf 8117414157133615890572) (lf 6241755205) (lf 3490121) (lf 8117414157133615890572)) (node (lf 819750800901554310) (lf 14967087323) (lf 138548129792016) (lf 819750800901554310))) (node (node (lf 1677860873) (lf 35738222026805) (lf 16644907238) (lf 105565196386356)) (node (lf 30238247673863) (lf 1614019) (lf 1157564759124410560) (lf 15772221512)) (node (lf 53328528793625) (lf 16040845519) (lf 3408225) (lf 53328528793625)) (node (lf 1532067) (lf 139103053766813) (lf 126454038577176) (lf 1532067))) (node (node (lf 112709673787525) (lf 139101174472861) (lf 13503516619794991923246) (lf 13087719478)) (node (lf 6715326495144419672198) (lf 127007486189767) (lf 3424537) (lf 14362173526)) (node (lf 106113677910173) (lf 123709085573265) (lf 3441009) (lf 106113677910173)) (node (lf 16040468655) (lf 53332690034719) (lf 123155772080156) (lf 16040468655)))) (node (node (node (lf 4630683653) (lf 33538661720085) (lf 9371954918371161129118) (lf 17046945822)) (node (lf 10403111059) (lf 105015911309471) (lf 843863) (lf 136352327729216)) (node (lf 837756402579759250) (lf 1679555) (lf 3326271) (lf 136354877866086)) (node (lf 1351843) (lf 53332287348809) (lf 85771570872336) (lf 1351843))) (node (node (lf 11208351879) (lf 101717107974297) (lf 195720318328868) (lf 819235)) (node (lf 117110136316053) (lf 141300197744825) (lf 1153061708313116862) (lf 1925315)) (node (lf 122606218076311) (lf 13758931085) (lf 3244363) (lf 122606218076311)) (node (lf 162730942447652) (lf 1810525) (lf 10200834072) (lf 162730942447652))) (node (node (lf 84122371432583) (lf 35738221977629) (lf 893035) (lf 14228553780)) (node (lf 100615985504407) (lf 11953940561512599404548) (lf 3252619) (lf 14363033686)) (node (lf 18143888220177) (lf 53331750412361) (lf 3514795) (lf 18143888220177)) (node (lf 4094042157) (lf 139103322218701) (lf 138548666662936) (lf 4094042157))) (node (node (lf 95118293049477) (lf 35738356244535) (lf 1076488969238724782) (lf 123157516910646)) (node (lf 10330573015638421454868) (lf 127008023109831) (lf 3227943) (lf 17047404630)) (node (lf 106113677910161) (lf 123709085524113) (lf 3252619) (lf 106113677910161)) (node (lf 16040583343) (lf 123710025195735) (lf 138548935098396) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 4362477615) (lf 123710025162911) (lf 10603749406)) (node (lf 927837191354310790) (lf 11732417495893935570974) (lf 202317522141232) (lf 136351656640566)) (node (lf 6789122479188201341064) (lf 12101460473106039095364) (lf 3506473) (lf 136354475212896)) (node (lf 123705863938201) (lf 1761367) (lf 3506553) (lf 123705863938201))) (node (node (lf 11074117765) (lf 103916265447589) (lf 12986944728738600517712) (lf 12886237248)) (node (lf 29138736029701) (lf 140200551833759) (lf 140754200363192) (lf 1736771)) (node (lf 103914654638235) (lf 1925327) (lf 3522881) (lf 16913358972)) (node (lf 94569074278532) (lf 66526426882073) (lf 9664225296) (lf 94569074278532))) (node (node (lf 7305658333200028598407) (lf 136902151184537) (lf 131407277777063) (lf 16643981347)) (node (lf 7822230220957683957892) (lf 9445602264933595545760) (lf 141304358969569) (lf 2080963)) (node (lf 8191210140627843072142) (lf 7449731143) (lf 3408215) (lf 8191210140627843072142)) (node (lf 10994736881380318609442) (lf 12839366271999406604316) (lf 10201096216) (lf 10994736881380318609442))) (node (node (lf 110511187370117) (lf 68723570810909) (lf 8389501029) (lf 12080472116)) (node (lf 100615985488019) (lf 918844288368394372) (lf 3547567) (lf 1925332)) (node (lf 53330676293661) (lf 6510223437) (lf 3457381) (lf 53330676293661)) (node (lf 3288719399) (lf 139103053717661) (lf 100066027552796) (lf 3288719399)))) (node (node (node (lf 1335431) (lf 532529) (lf 140202699612375) (lf 117658348077086)) (node (lf 6493974569610265067656) (lf 140200686117051) (lf 2039989) (lf 109964048269376)) (node (lf 828750302635278472) (lf 114912455614661) (lf 3309867) (lf 876644)) (node (lf 106113677861009) (lf 122609976533143) (lf 3391869) (lf 106113677861009))) (node (node (lf 2617434119) (lf 105015777091735) (lf 1153045214564942032) (lf 13423108168)) (node (lf 99516339626131) (lf 35738356260897) (lf 208915598770236) (lf 15033172035)) (node (lf 8117414157133615939732) (lf 1679437) (lf 3227975) (lf 17047683192)) (node (lf 88859811120685952352403462) (lf 66526426767385) (lf 117657408552976) (lf 88859811120685952352403462))) (node (node (lf 4899020807) (lf 12819325083) (lf 127558852591782) (lf 2080803)) (node (lf 17044108140551) (lf 1597507) (lf 141304224555201) (lf 13422592072)) (node (lf 53328528793629) (lf 14027448463) (lf 3277149) (lf 53328528793629)) (node (lf 1433763) (lf 123709890977949) (lf 117657945423896) (lf 1433763))) (node (node (lf 900803498022609028) (lf 106115557138589) (lf 68726792429613) (lf 17047126068)) (node (lf 118208171532423) (lf 47833655336967) (lf 3178773) (lf 123159664394326)) (node (lf 53330676293649) (lf 6510223377) (lf 3285391) (lf 53330676293649)) (node (lf 7449468943) (lf 9298154428528259072156) (lf 109961632350236) (lf 7449468943)))) (node (node (node (lf 873787397950718084) (lf 106114751766673) (lf 140202699579551) (lf 15771877406)) (node (lf 7674638256168252833928) (lf 106115691307167) (lf 991335) (lf 12885721152)) (node (lf 120407194837147) (lf 1044949476249731208) (lf 3473717) (lf 2080868)) (node (lf 7084274890716363292816) (lf 14430027926) (lf 3539325) (lf 7084274890716363292816))) (node (node (lf 11208302727) (lf 101167352037526) (lf 1153045214430625952) (lf 14362632278)) (node (lf 117108525703317) (lf 1441187618913386528) (lf 140754603065566) (lf 15435874371)) (node (lf 1302559) (lf 14027432133) (lf 3539273) (lf 1302559)) (node (lf 1035923583015338118) (lf 14832853147) (lf 17046831120) (lf 1035923583015338118))) (node (node (lf 40133852274697) (lf 68723839311931) (lf 15638249672) (lf 12080144436)) (node (lf 47830433718279) (lf 1630403) (lf 1157563659344150720) (lf 136352864600136)) (node (lf 35736342749201) (lf 16040714383) (lf 3440993) (lf 35736342749201)) (node (lf 1925307) (lf 123709890928845) (lf 10201423896) (lf 1925307))) (node (node (lf 95118293082253) (lf 103915996946589) (lf 140203773452495) (lf 109963377180726)) (node (lf 1253401) (lf 127008023060679) (lf 3473689) (lf 15772336214)) (node (lf 123705863954589) (lf 123709085556937) (lf 3457393) (lf 123705863954589)) (node (lf 12819226791) (lf 53332690001999) (lf 10469802012) (lf 12819226791)))) (node (node (node (lf 9463472261) (lf 169328817643556) (lf 1843297) (lf 12080930868)) (node (lf 84672462880915) (lf 140200551866551) (lf 843831) (lf 138551351017536)) (node (lf 981886983952629915) (lf 1794253) (lf 3350935) (lf 138553901154406)) (node (lf 1368227) (lf 66526963769431) (lf 86871082516496) (lf 1368227))) (node (node (lf 13355835527) (lf 136901614297269) (lf 195719848296484) (lf 1335396)) (node (lf 99516339626117) (lf 141300197744801) (lf 140203706269886) (lf 16643981379)) (node (lf 105014032031887) (lf 15906480269) (lf 3260747) (lf 105014032031887)) (node (lf 162730271342600) (lf 68725987057755) (lf 10939990040) (lf 162730271342600))) (node (node (lf 110510650499207) (lf 68723839311925) (lf 909419) (lf 117659824472116)) (node (lf 118208171548823) (lf 117111747322053) (lf 3293443) (lf 15034122336)) (node (lf 35736342732825) (lf 5436465225) (lf 3539297) (lf 35736342732825)) (node (lf 12685025453) (lf 123709890863261) (lf 17046896664) (lf 12685025453))) (node (node (lf 112710479093893) (lf 35738356244511) (lf 1144045712696787118) (lf 12214632502)) (node (lf 10330573011789929414664) (lf 127008023044231) (lf 3326247) (lf 15033204832)) (node (lf 123705863954577) (lf 1008921229322191048) (lf 3408249) (lf 123705863954577)) (node (lf 16040452239) (lf 140202833862875) (lf 17046929436) (lf 16040452239))))) (node (node (node (node (lf 1335429) (lf 4362477613) (lf 140202833862863) (lf 13087522846)) (node (lf 82209907429036952849072136) (lf 11732417495893667069982) (lf 202317387923504) (lf 138550679928886)) (node (lf 720660063086346376) (lf 12101460469257547055112) (lf 3522857) (lf 138553498501216)) (node (lf 106113677893777) (lf 52232641372183) (lf 3539321) (lf 106113677893777))) (node (node (lf 13221601413) (lf 846777897163456660) (lf 12986944728738600517664) (lf 1335363)) (node (lf 10182836931262867980292) (lf 140200551768223) (lf 2072701) (lf 1736899)) (node (lf 121508719730843) (lf 1794243) (lf 3547567) (lf 2080875)) (node (lf 1368103) (lf 66526963769417) (lf 13087408144) (lf 1368103))) (node (node (lf 1122313) (lf 1116994424628740248) (lf 131407143297191) (lf 16644333688)) (node (lf 1237015) (lf 9445602264933595480224) (lf 141304358969537) (lf 14228717640)) (node (lf 1318945) (lf 14027448519) (lf 3473751) (lf 1318945)) (node (lf 1433773) (lf 12839492372788972978204) (lf 13087473688) (lf 1433773))) (node (node (lf 110511187435657) (lf 106115557187741) (lf 8389501005) (lf 15772057652)) (node (lf 118208171532435) (lf 1630279) (lf 3383707) (lf 16644735096)) (node (lf 35736342700049) (lf 6510223433) (lf 3506533) (lf 35736342700049)) (node (lf 7449485359) (lf 139103053652125) (lf 105563585773596) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 401425) (lf 122610245099679) (lf 123155906297886)) (node (lf 7674566190327676371080) (lf 106115691372719) (lf 2072789) (lf 14228652096)) (node (lf 828750302635262088) (lf 110514274869385) (lf 3326251) (lf 1925220)) (node (lf 123705863905425) (lf 14899929286) (lf 3416479) (lf 123705863905425))) (node (node (lf 4765048839) (lf 855785096552431766) (lf 1013431976714698912) (lf 1736739)) (node (lf 117108525670547) (lf 1441187619047702576) (lf 208915598639164) (lf 15033983072)) (node (lf 8117414157133615939724) (lf 5436448837) (lf 3424585) (lf 17047715964)) (node (lf 127005875364007) (lf 6376104027) (lf 123154966773776) (lf 127005875364007))) (node (node (lf 1677795333) (lf 104466222637210) (lf 130857387475110) (lf 2080931)) (node (lf 30238650343447) (lf 565315) (lf 141303956119745) (lf 126457259802696)) (node (lf 18144022437905) (lf 14966972615) (lf 3318163) (lf 18144022437905)) (node (lf 1532079) (lf 139103053766869) (lf 123155503644696) (lf 1532079))) (node (node (lf 86321394720901) (lf 106115557073053) (lf 130307833036972) (lf 105565330604086)) (node (lf 118209782210711) (lf 98531217785703672605851654) (lf 3375385) (lf 14362116182)) (node (lf 88521357631641) (lf 123709085573321) (lf 3342703) (lf 88521357631641)) (node (lf 11879702695) (lf 1826911) (lf 14228357148) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 97318457409680) (lf 140202699514015) (lf 136350046027806)) (node (lf 1812111379) (lf 140200686117039) (lf 991319) (lf 12885778496)) (node (lf 102814874558611) (lf 12175328519692063703106) (lf 3522869) (lf 15435915366)) (node (lf 303139) (lf 122060220711062) (lf 3383707) (lf 303139))) (node (node (lf 13355786375) (lf 104465886920854) (lf 59930162274341) (lf 15033172003)) (node (lf 99516071190661) (lf 106115691421873) (lf 140754603065534) (lf 15436636262)) (node (lf 88521357615255) (lf 14832771277) (lf 3162443) (lf 88521357615255)) (node (lf 3288653833) (lf 14967070875) (lf 85772107743256) (lf 3288653833))) (node (node (lf 4899086345) (lf 68723570860085) (lf 16644907208) (lf 13087703092)) (node (lf 100615582834835) (lf 1613893) (lf 3195139) (lf 138551887888456)) (node (lf 53328528793617) (lf 8781650092566125265038) (lf 3473761) (lf 53328528793617)) (node (lf 1053944579064430754) (lf 139103322218709) (lf 15771828248) (lf 1053944579064430754))) (node (node (lf 112710479126669) (lf 9298023808194401697964) (lf 140203773452463) (lf 14228570166)) (node (lf 18143619751945) (lf 118210990497927) (lf 3522841) (lf 136353804124246)) (node (lf 88521357598865) (lf 114912724066449) (lf 3482023) (lf 88521357598865)) (node (lf 11745419407) (lf 53332690001951) (lf 126454307012636) (lf 11745419407)))) (node (node (node (lf 10000343173) (lf 169328817643540) (lf 53332690051153) (lf 12214255651)) (node (lf 1220629) (lf 140200551866527) (lf 712759) (lf 17047224384)) (node (lf 981886983952621714) (lf 1925325) (lf 3408193) (lf 17047535718)) (node (lf 6778429477) (lf 53332287348761) (lf 10939924496) (lf 6778429477))) (node (node (lf 11208417415) (lf 106115288719513) (lf 1603340847750348836) (lf 15435874339)) (node (lf 117108525670533) (lf 141300197728441) (lf 141304359002361) (lf 16644595832)) (node (lf 7010483411371519295630) (lf 5436465223) (lf 3293515) (lf 7010483411371519295630)) (node (lf 162730942447624) (lf 68725718605853) (lf 98966247473176) (lf 162730942447624))) (node (node (lf 110511187370119) (lf 68723839311917) (lf 1941739) (lf 123157382692916)) (node (lf 100615582834823) (lf 112713432342661) (lf 3326211) (lf 1736804)) (node (lf 53328528777241) (lf 6510223439) (lf 3375461) (lf 53328528777241)) (node (lf 12684992677) (lf 139103322218653) (lf 86871887822876) (lf 12684992677))) (node (node (lf 87420906365063) (lf 35738356211759) (lf 7315529777) (lf 126456051843126)) (node (lf 10330573015638421454856) (lf 7896134315035445444742) (lf 3408169) (lf 126458870415456)) (node (lf 123708011454623) (lf 941365585509941392) (lf 3424633) (lf 123708011454623)) (node (lf 1450033) (lf 123710025195679) (lf 10940039198) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1552398c3a70d8d 0x4a2279c4f30b02 0x75a0efc1df03c2 0x10d2146c28d052e) (w 0x163c2b047338992 0x139c2a1838a8ac3 0x13be07f84e789de 0xe3a39ac3f7073e)) (q (w 0x165c2a147378826 0x1cee2c7858c8e73 0x92c08f473d8aa6 0xe4a39fc12b0266) (w 0x2b4094474181ba 0xbc41c847438222 0x28c10f47458802 0xa2c14a81d68e8f))) (q (q (w 0x1d262c7851e852b 0x12fe26384bf0d39 0x12fc39784cb0d3d 0x132e2cb8550897f) (w 0x102c2a8c4c90861 0x1604289459782fe 0x1d2e20a83928a27 0x1d3632e86010cda)) (q (w 0x1cac39684c30d35 0xa9411744bf897e 0x1d4615282328e9f 0x1562265c4cb0a85) (w 0x1d2428845438ab6 0x1d4e17a83948ab3 0xe5e20182f7072d 0x2ee2f180bb0bdd)))) (q (q (q (w 0x1b9a3aac2dd0705 0x1d662448757891e 0x12443adc48f0cb5 0x14342a7853e8ebb) (w 0x523afc1c5062e 0x1384287476185ee 0x9e4159450f838a 0x1d0620a87408ec7)) (q (w 0x1d9605980b50cb5 0x163c28840bb8176 0x191c35f80148ecf 0xf8c05783828d7f) (w 0xa740eb476985ba 0x1d8616a87608ed7 0x1db637681910d21 0x1dbe0c281830d25))) (q (q (w 0x14842bfc5810afd 0x143628681c48ee3 0x5208cc1190771 0x1882303c5ff0c0e) (w 0x16423b9c19d046a 0x12bc10f85138a26 0x1dd605183c304ca 0x1b1a289c513095d)) (q (w 0x119425847778916 0x122c36d47798786 0x1df61f187548ef7 0x147c3bfc20d0569) (w 0x1baa3c0c58d09c6 0x16323c1c68f098e 0x163c27f47498e92 0x84415a47858a22))))) (q (q (q (q (w 0x1e26058810e8f0f 0x14823c5c4650959 0x1742290c5010b02 0x144c10e478d833e) (w 0x16e2289c2650786 0x1604297478f82b2 0xc243c9c5550f23 0x160428047958852)) (q (w 0x163425745018ae6 0x1cf4257458d89c6 0x10f23ccc42b0f2f 0x138426f443d833e) (w 0x13860cf81ba89bf 0x10aa3cdc3670851 0x122c2e5473d8e7a 0x15662ac82b08f3b))) (q (q (w 0x109a3cfc3670855 0x1d2425647a18f2e 0x1cd23a4c25d056a 0x156c299473581a2) (w 0x13de27284f68a67 0x122c37547a38202 0x1e9e1b684288f4b 0x136626d84d90001)) (q (w 0x1b3226dc1130281 0x139428347a988ca 0x146627285188a0f 0x1643d5c3670611) (w 0x4be089812e8f5b 0x10aa272c4e50a2d 0xd9c18245178f26 0x142e28581c48f27)))) (q (q (q (w 0xc5a3d7c2790979 0x9ac0eb453b8a76 0x15dc2ba426b84ea 0xee23d8c5570aeb) (w 0x13c23d9c411022a 0x4043dac5110b1e 0x1ee62b084fe8f6f 0x13d4298c5770a61)) (q (w 0xd9c1b685a88f77 0x1ef611e82328b53 0x140a3dfc1110281 0x12da281c4f50aee) (w 0x54c39a47c18526 0x1f0e04f80fa8e6b 0x4023e2c2a50979 0x67c0de47c7814a))) (q (q (w 0x1f2e088812c8f93 0x87a3e6c0750121 0x10a2271c4e30a22 0x3fa265c38b0996) (w 0x1643e445118f76 0x2bc088809c8f77 0x1e8e3d1855c8f9f 0x12243e8c48b0dd1)) (q (w 0x15662ac821c8fa7 0x1f56132814d0f41 0x11a623482630959 0x9da3ebc1f70119) (w 0x9942f347d98496 0x1f76245868e8fb7 0xe4a3efc0db0ea1 0x122c32d47e181c6)))))) (q (q (q (q (q (w 0x6ca3f2c48d0fc7 0x101421741b3833a 0x1fa61a3842e8fcf 0x1fae130815d0569) (w 0x6fa3f6c1f70109 0x85414647ef80b2 0xc223f8c2c50596 0x1d409947f386d6)) (q (w 0x85e0ee82168feb 0xe3a3fbc401071d 0x3a41ca47f987f6 0x1ff607486be8ff7) (w 0x1ffe14984030971 0x2006133826f03ad 0x8d2401c40b0971 0x15ca402c0410086))) (q (q (w 0x7d40da48078b02 0x202e01a810c9013 0x8d411988051011 0x2002404c0e3072a) (w 0x203616482cb051e 0xf6c407c3750869 0x158e2c085629023 0x1dca2c0c4050865)) (q (w 0x2026404877381c6 0x204e1fd83cd0861 0x6740f780df0369 0x1e2240ac2310466) (w 0x11c425a478980ca 0x12dc2228230902f 0x15dc2b244458526 0x43400f81088acb)))) (q (q (q (w 0x14be403852e8aef 0x8c20f7c1ef0591 0xa240eb4807835e 0x93e089824e9033) (w 0x177240dc2930461 0x13243ff481d8526 0x16fc24985ca8fff 0x7ce0f984b6903f)) (q (w 0x219cc3390869 0x100c1c844df89be 0xa3c0f782309043 0x208e0d8823483df) (w 0x1daa412c0810289 0x7e4118476b8546 0x8cc0fa8234904f 0x14be29783089053))) (q (q (w 0x168a415c4030725 0x11c425e482d841e 0x14962938524905f 0x8ca1b5c36b090d) (w 0x20c1ab48318526 0x20ce10785aa86af 0x20d601a803b0119 0x1dca41bc3a30da9)) (q (w 0x206c32747738452 0x9a40eb4839833a 0x7ce0f9826984e2 0x7bc16282170591) (w 0x110c25a41ef8526 0x9c63b882b2842f 0x9601281e10349 0x920d2c03b0fd9))))) (q (q (q (q (w 0x118423d40258336 0x78616a83008337 0xb9217fc2d505fd 0x6740da42e585a6) (w 0xc06230847c836b 0x20c222fc45f08dd 0x8ec3ef446f8472 0x6b60cc81ac88f7)) (q (w 0xbba16dc2cf05b5 0xb3c16c42ef85a2 0x11ce22e847285b3 0x1f5223ec3a90f59) (w 0xb040f947ad8786 0xb06114880883e7 0x226ec4dd0001 0x14240e2400189ae))) (q (q (w 0x135e29b8316838b 0xc5a284c539062d 0x14fc18b45378a7a 0xc5e2a083168a73) (w 0xec62c785490761 0x13aa274c55b09d1 0x16240e244eb8a4e 0x135e2c484d6838b)) (q (w 0x1422000c58b0001 0x15ec27d45098b16 0x149e2bd852a89f7 0x14da295c57b0a59) (w 0x153c26e452d8ada 0x14de2a7853889bb 0x13f228dc51d0a35 0x1aec00a44fd8a3a)))) (q (q (q (w 0xc8619080148a3b 0x52169c2d30029 0xb5400a42cd859a 0xc6e18d801485ab) (w 0x52193c3270029 0x1a8c00a45398d66 0x14fe35380148a7b 0x522a0c68b0029)) (q (w 0x1aac00a45498d8a 0x156e33980148a9f 0x522b6c6b70029 0x1abc00a457b8b8e) (w 0x162e32b80148b13 0x522c7c5a70029 0x4c19540158bd6 0x169e314832a8027))) (q (q (w 0xcaa004c0090655 0x190c2d3400f801e 0x1476321851c8657 0x14e2166c6270599) (w 0x18b429e45398c7a 0x14fe318853e8a7b 0x15222a0c6250a81 0x18d42a745498c9e)) (q (w 0x156e310855a8a9f 0x15ea2b6c6410ad9 0x18e42c4457b8b7a 0x162e30e858a8b13) (w 0x522c7c59f0b1d 0xadc0f940158bc2 0xade0cf822083e7 0x1d9c2cfc19f0439))))))) (q (q (q (q (q (q (w 0x3c00986be8b4f 0x10ea2e3c7230012 0x35c16945eb8ac2 0x139410e462181be) (w 0x67c23284ad0b2a 0x190e3b882b08c53 0xdae108846506d5 0x195e12e82610bc5)) (q (w 0x704339c501090d 0x12e2345c05306da 0x1a2a351c4150532 0xa5c164468b841e) (w 0x7ce13481f30d4f 0xb1410982151031 0x7cc16242698596 0x1aae128862883e7))) (q (q (w 0x5ac357c3a90f3d 0x147c39d878a8d67 0x4ca35bc20d056a 0xc2a35dc227004a) (w 0x145c18546c586ce 0x85410981d68a2f 0xd7c1b283168f17 0x6de0db822a8f3f)) (q (w 0x120a115c3f3084d 0x6ea3eac45b08ba 0x15e20ccc199032e 0xa4411941bb89ee) (w 0x70c14347df81de 0x10342e341c3850a 0xa1e03f8144850b 0x10e421d81a105b1)))) (q (q (q (w 0x202617887368fdb 0xc2c0e08437090d 0x152240cc05906ce 0x20ee3948009001e) (w 0x8ca41ec4c30971 0xd94215483f8472 0x116c22e84809083 0x65c21d863a9087)) (q (w 0x211602c80fe832f 0x1d2a423c0ef0c05 0xbd42fb474b81de 0x6dc07f48498bda) (w 0x1b042328438836f 0x1342425c2cf0d62 0x213616582c30526 0x51c07f81b90bd5))) (q (q (w 0x8e4237884d018e 0x1b7c33b86eb08ca 0x13dc2be841d0dd2 0x7fc1d584a30b0e) (w 0x1de42f741b98922 0x94413686e90dbe 0x128c2be873b0372 0x1a3c24c84910756)) (q (w 0x14a43f641b9841a 0xd9425583bd09ae 0x119440c848706be 0x161c28386e90dbe) (w 0x212c2c285330e76 0x1f54248857d0ac2 0x128c2c185750372 0x9c17241b98756))))) (q (q (q (q (w 0x124c0dc40278676 0x6e424986e68373 0x39c07686be8373 0x9b607887fc8473) (w 0xe3a00dc01b087d 0xa9425c433b85ea 0x11ae23584aa86cb 0x11be30184150d3d)) (q (w 0x161a3bcc5650b05 0x105430c47ed89ee 0xcbe19782d88ffb 0x6a3fec7fd0e5d) (w 0x1fb4251401b8342 0x206624986e88343 0x12b2426c0590611 0xac20edc46d03b6))) (q (q (w 0x8da236c25504fa 0x135425c484f835e 0x214e299858490a3 0x128a42ac173023d) (w 0x182a3b8c2b50ee2 0x4c16a485781de 0x804103850c90b3 0x24007854e8403)) (q (w 0xe5242dc6f50026 0xe4242ec2f701e2 0x4c41d485f85ce 0x1054305483b8e52) (w 0x105430448618dd6 0x3bc3a848638db2 0x2196298847c8ea3 0x121a433c50301fd)))) (q (q (q (w 0xeec213486988ca 0x21b61a3837c90d7 0x21be23084b50e51 0x10a2438c0c710bd) (w 0xe52279c10109e6 0xbdc42c487385fa 0x1cec255485985e2 0xe4617a839090eb)) (q (w 0x113422481f90365 0x12d40fd819a8367 0xcc18944498972 0x21e61bb831290ef) (w 0x4ca0dcc48d0371 0xaa425e487b80ee 0xeac1d486d490fb 0x24c00e809090ff))) (q (q (w 0x22061fc84288127 0x782441c40d071d 0x47a221c44306a2 0x150c2c248858136) (w 0x5a41b48428910f 0x222e1b784329113 0x434062800b00d1 0x7ca005c5770212)) (q (w 0x38c08441f38526 0xf0c13287a0911b 0x22464438428911f 0x12da0f9c4c303e5) (w 0x18408748938986 0x225e0718394912b 0x7821b6c36d090d 0x21d42a94899869e)))))) (q (q (q (q (q (w 0x424019810e90eb 0x1cf639e84b09137 0x227605880610209 0xe2a0fdc1fb104d) (w 0xfc0da482785d6 0x22862328874913f 0x5ee0bd878b0585 0x4aa451c4c70971)) (q (w 0x18a209cc1390276 0x133c218413b84ba 0x229e05180fa914b 0x1a92454c4f71089) (w 0xb443c948ab8916 0x55c3d34793859e 0x2fc17083828f4f 0x1e4e3c986a0915b))) (q (q (w 0x22ac33884990d79 0x22be24786c08ce3 0x12ea3f4c4010fd1 0x2416648b1880e) (w 0xb4418348b38026 0xb3c21e48b5859e 0x1e4e3c986ac916f 0x22d4429c8530945)) (q (w 0xdcc21948b580b2 0x15a627285689173 0x22ee1c9834f0729 0x87245ec4ff0381) (w 0x1cda21ec43d0ad2 0x122c35e48bf85f6 0x91426784a49183 0x231645586bc9187)))) (q (q (q (w 0x1061c780410725 0xe52463c3530601 0x3b41cc48c9807e 0x2336464844c9197) (w 0x151a467c4030081 0xce4259454790ca 0x1ae400788b28673 0x22ce204842e90cb)) (q (w 0x1712468c3fb0771 0xd2c25d48b5916a 0x19418948d38692 0xf740ba842e91ab) (w 0xb3605582cc91af 0x6ca46cc20d0909 0x6ce22882f5119a 0x109a166c0b90599))) (q (q (w 0x214c18348cd87ee 0x1ab41fb860490a7 0x1af20bbc18f02ee 0x1ad2302c8ab092e) (w 0xe9c24a86a10ea6 0x22dc2b0857d0946 0x8ec12186550d7a 0xb0246dc67101c6)) (q (w 0x38c1d386a10ea6 0x181435488db0ce2 0xf8c2f448dd8d62 0x51c3608865111e) (w 0xe0c084848f0766 0x124c32a88dd11b6 0xe4c1ca834f07de 0x1814354867101c6))))) (q (q (q (q (w 0x2014166434f8d62 0x19c40718395069e 0x1ac430286a911b6 0x1816149822e869f) (w 0x1a94460834f0d49 0x1b06071882a869f 0x19c424b86a90d86 0x1af41a786ad100b)) (q (w 0xa4085434f9156 0xdc44b40298046 0x223e24b86a890cb 0xc3c16688db0215) (w 0x38c1ca885d0d62 0xe9c35486a50d42 0x19c440286ad073a 0xc7420d46ad869e))) (q (q (w 0x1ab635688c4900b 0x1d4c299882b0f25 0x1aa436186b50ace 0x1ab424b84951096) (w 0x128a35ac4a71182 0x1de425146c38afa 0x6340344779916e 0x42c0848865061e)) (q (w 0x1ad445740298052 0x19543bc86bc861f 0x1ac4356823b0486 0x38c44746b58ce2) (w 0x16923bcc671061e 0xe2c183817700ae 0x157c2b387390a66 0x12340878655116e)))) (q (q (q (w 0x1a8435a87790d7a 0xb3401182e10d62 0x38c06f86210d52 0x189c168830f018e) (w 0x1ab41a78671059e 0x13ec0d641778d4a 0xb3e1528236859b 0x14fa187c1771169)) (q (w 0x1b9400780090026 0x93e14f824e869f 0x13ee1ee80770255 0x1e3a1abc37106ad) (w 0x1324351437182d6 0x3c009857a8abf 0x23422b3c5d70012 0xdd400745a58796))) (q (q (w 0x524453462786de 0xda40ab84288d47 0x7f41aa819a8d53 0x71c0e7827683fb) (w 0x1ac6232843a8d5b 0x1ad602c82eb0e69 0x11940cc87b9032d 0x1d4a0ccc63b041a)) (q (w 0x125431f473981c6 0x1de602981008c7f 0x18ba3c7c8650219 0x8343b84793891e) (w 0x6660cc86228f73 0x65a311c48b0c5d 0x4020cbc63b08ca 0xd4417f415b82b6)))))))) (q (q (q (q (q (q (q (w 0x11c424042ff8896 0x65e2b081968c5f 0x117a31dc1531199 0x19220f1c33d03c6) (w 0xd2421a433d8f26 0x1e4e14988928c93 0x212e24b86230c89 0x187a447c0d90ea5)) (q (w 0x212c31980e30932 0xce2449c6230c8a 0x224c3a9433987b6 0xeac1d385bb0c56) (w 0x188c322884b0c66 0x9e01383828b77 0x65c2be462b8266 0x188c322833d0946))) (q (q (w 0x65c2dd863e832f 0xe3a0cbc6230c8a 0x1ffc32645bb8806 0x212c31984990c3e) (w 0x188c32281970c6e 0x17120cbc33d0332 0x62427d417782ee 0xcf61d488888333)) (q (w 0x1b2014c23f0051 0x11aa035c06b0006 0x38c014406d8662 0x11ae423866e8053) (w 0x78e25981e30265 0x12d20d1c1a30441 0x17ac2a944fb8982 0x22522e2c4650d5e)))) (q (q (q (w 0x126434440b7816e 0x125c24c86788c3f 0x18ce23b84bc8c47 0x18de342849f0ded) (w 0x58c2ef463f8c46 0x55c2cd46458b3a 0x1b22322c645029a 0x10c2326c39d074e)) (q (w 0x7a424246498c92 0xa64401484783ca 0x212e17a87f89007 0x109a444c4c106c9) (w 0x2198c4290662 0x65c26f4001832e 0x13660cb84d889bf 0x143226ec19709b9))) (q (q (w 0x65c287450d832e 0x142e0cb850a8a1f 0x1d7a0e2c1970389 0x65c100475f832e) (w 0x8061d98418832f 0x1afa449c35b0ebd 0x153244ac0a90162 0xecc20d452d8a5a)) (q (w 0x229e26e850c8a9b 0x1622455c3670909 0x1c0c0098009001e 0x22d60748392915f) (w 0x1c7a45bc3ad0dcd 0x28c2f748c1892a 0x23360c88434918b 0xf12414c23b1051))))) (q (q (q (q (w 0x2321e2c4d70a96 0x135e030878b00e2 0x222a5c76b0979 0x2e41c148d190de) (w 0x7c18948db85c2 0x1b9246ec2e10706 0xd9c21248df8916 0x238e24c868291c3)) (q (w 0x14a2472c19f0e1d 0x6419781e9038a 0x70421f84870906 0x141c2b0857509c2) (w 0x95c2c3857d0b06 0x119431484a304c6 0x123c3724019833e 0x14a60cf81c0865f))) (q (q (w 0xbba473c4930ccd 0x232a177c53b0a56 0x124c372452b85fa 0x43404c810e9197) (w 0x1c6624a871891d3 0x3fa437c40310dd 0x38428e48eb829e 0x1472476c8e9021a)) (q (w 0x2e447648ef8156 0x227c11948ed821e 0x1e1410e489f8462 0x199a3c2c19f0382) (w 0xfc40548f19196 0x223611f888c9017 0x23ce06c80ab0215 0x41c05880a905a9)))) (q (q (q (w 0x9c425148f58302 0x23be05c88ee84e3 0x23de23084030979 0x70247cc16b0565) (w 0x1f8415448fb80b2 0x7540e8840311ee 0x10c46448fd8e82 0x15be287856e8087)) (q (w 0x702464c21b0569 0x1aba290c2b50a42 0x67c35847a38f46 0x23fe23087c08d63) (w 0x1f3a0edc1db114d 0xccc21547cf81ca 0x10ba480c3610616 0x6ac26c490386f6))) (q (q (w 0x83415749058a16 0x237c24b8722920f 0x242447b86f49213 0x127c34148f784f2) (w 0x132443788ff0dea 0x1ca447b87029217 0xabc12e88f091ef 0x242c34c852511ee)) (q (w 0xcbc39284a30b0e 0x1ca438188df0e46 0x1ca44858699041a 0x4ec47342af8e06) (w 0x21bc38784c90d32 0x175c1d286e50dea 0x1c8c19787250e52 0x11843d748e791be)))))) (q (q (q (q (q (w 0xaba3d7c3ef0e52 0x12aa157c70311ce 0x135425b48e7875e 0x1ca423082ab11e3) (w 0x9e446f82af083a 0x3dc11048f7865e 0x124c33388e50382 0x1b942c384e50a0e)) (q (w 0x175c15783ab0946 0x1e7a07bc8df0e46 0x23962138429077a 0x8a40e1851b01ee) (w 0x16142a186b908b2 0xabc2eb83ab0946 0xcbc39288df0e46 0x4d420c40f791ee))) (q (q (w 0x127c34180f7097a 0xca41928461070a 0x9e4157841d0e52 0x199c00c870e81ef) (w 0x54c21483670926 0x12f420a80198c2a 0x1c9437280f70dea 0x11642308279065e)) (q (w 0x128c2c285430e52 0x1c8c15785d70756 0x23fc47140f791be 0x1c8c39487250986) (w 0x35426f41c391be 0x6437240cb8196 0x118414984bd082a 0x70c2c2854308b2)))) (q (q (q (w 0x161c29288f90d32 0x1c8c15783ab0946 0x1bd407b85d711be 0x1c8c47187291212) (w 0x3de3d7801991be 0x1a6425e829311c5 0x641f780f711f2 0x161c292872908c2)) (q (w 0xabc2eb83ab0946 0x12b200cc8df0e46 0x10663af80f784ae 0xcc41de835f08fe) (w 0x199c0a984270852 0x1b9420a84930c2a 0x11642308293097a 0x150c2be873b0d72))) (q (q (w 0x175c1d584a30b0a 0x70c1048203055e 0x1c8c00c820d0d32 0x1ca448486f511be) (w 0x70e46f872311c6 0x18540a980cf036d 0x9e414982990d06 0x1a640e183ef097a)) (q (w 0x146427b8019041a 0xabc1d584a30b0e 0x237c39184610e52 0x8c1c140198bae) (w 0x1c9409d870e836f 0x232c3338699065e 0x21bc26488fc8387 0x1ca448486f50032))))) (q (q (q (q (w 0x190c25142af8e06 0x116605c810a865f 0xe9c36987530e31 0x237c24c87228a33) (w 0xa4c148841a8a37 0xc9411f87e1045e 0x64157841d0652 0x175e47780188523)) (q (w 0xa40a3886b0705 0xe5402185d70212 0x64157823f0522 0xa428d86828053) (w 0x70c25185850a86 0x1bd437288df0e46 0x1c8c15785191212 0xa648486f511be))) (q (q (w 0x6401480e311c5 0x237c39189090dea 0xfbc23084bc8053 0xe4c37a41c38052) (w 0xa4601483ef1212 0x74415481c30e51 0x4a41f541d183aa 0x23b4011801d0706)) (q (w 0x130c15e86e50bae 0x23440e182b90576 0x22140e8851d0e52 0x37407180e101b2) (w 0x1bd401483ef0522 0xc9418f81d51212 0xabc20e80190652 0x7620588888033)))) (q (q (q (w 0x6d2011c4c10971 0xa940a2803b03ee 0x70e0ba8029859e 0x17942fe82cf0bbd) (w 0x70e20581c283a3 0x6f40e081e50359 0x7de02981c083ab 0x176a09fc113027d)) (q (w 0x183a148c5bf0922 0x8d2154c67b08f6 0x8fc30242af8476 0xaee10687d48573) (w 0x20c215ec2cd0a15 0x6740eb42cd847e 0x8cc11a8289051e 0x13e40ea431f8032))) (q (q (w 0xcfc1a2848083ab 0x11603f8044864b 0x1daa194c23f0211 0xcfe00c82930c4a) (w 0x82610482030a15 0x142a10ec2570439 0x6b2230c27d0506 0xba4175831709fa)) (q (w 0xee01d81b4835b 0xd560a283550979 0x8c227cc2931079 0xa4c25c44fd833a) (w 0xbb402683068a33 0xc1e11f881a809b 0xa32154c2a90b9d 0x640eb428d8032))))))) (q (q (q (q (q (q (w 0xa5600c829483af 0x2002135c01904d5 0x64406451b8032 0x175e00c876a8a3b) (w 0x9a2004c0190011 0x643f842698032 0x185600c878a8c0b 0x4a007c019001d)) (q (w 0x640f940138032 0x190e00c885883e7 0x189a0bdc01902f5 0x642a546278032) (w 0x6600c84d68a97 0x120424381e708e5 0x197c154870889af 0x199e004858a8553))) (q (q (w 0x17942ef847b0bf9 0x1a0e10684868bcb 0xb2234cc3070ab5 0x3c33342c983fe) (w 0x67434c46678026 0x1a660088007001a 0x94e12982590a19 0x18ca286c1670b35)) (q (w 0x119421f459b854e 0x1ae60aa8598887f 0x75a0f9c69903e5 0x15ea14dc2a10536) (w 0x1b4e2db80ad017a 0xa26147828903ad 0xa3e14d84db03ad 0x1afa372c3590851)))) (q (q (q (w 0x113237ac0eb01ca 0x1ec424242ff85fe 0x1c0e1f7882e889b 0x75a387c1fd0285) (w 0x10442e3424f849e 0x2cc13582268e33 0x1c8e238844a8167 0x1c961e683dd0025)) (q (w 0x120a394c2991145 0x12f23b5c4870682 0x11d427d447988f2 0xff420385c68f17) (w 0x1c6620b87188f5f 0x62407f80550b41 0x7f425e47d5828e 0xa7c26d41fd828a))) (q (q (w 0xa861508236853f 0x171a26dc14f0b61 0x146c16547f187fa 0xf6c2e342cb8306) (w 0x9fc45348018796 0x204436a427b84f6 0x1ec4214427f8e0a 0xd4c25c47b18902)) (q (w 0x5a43bc480d896e 0x20be0fc819a8ef3 0x14f2418c7b501f9 0x20f60098009001e) (w 0x3fa42cc15d0be5 0x6bc150486b8092 0x81610282528543 0x10c2129c4750f89))))) (q (q (q (q (w 0x132440147f18fe2 0x18ee1cf863a9007 0x7ca127c26b049d 0x1c00c41f38452) (w 0xbbe16882ee8033 0x7ca0d6c2ed0359 0x63400c41f3847e 0x6b616881ac8033)) (q (w 0xa3a168c5250ec5 0xd5a14dc29b104a 0x11ca1abc41708ea 0x4540a044738ade) (w 0x1fc632487f08adf 0x1fc440084071115 0x1c1426086d504fe 0x5940b585b684ff))) (q (q (w 0x105c15384788fe3 0x11e61b788b2854f 0xada3f6c7ed01f5 0x139c07d48018ece) (w 0x1136226842889cf 0xbe4075805d0089 0xa4c40640458362 0x1641b384f280bb)) (q (w 0x6860d0810085f3 0x125c3ac44f380b2 0x1bc05f8132904b 0x2216041814490df) (w 0x22261e583db069d 0x1f1a451c3790869 0xf7c2f748a789ee 0xcd417248b387ae)))) (q (q (q (w 0x2346057858a9197 0xad23e5c0af0f95 0x76612c822303b2 0x20da111c34b089d) (w 0xbb42774837874a 0x40ea404b8096 0x128c1b388908003 0x13be06a886a83ab)) (q (w 0x1802025c0d50095 0x23240e040d582a6 0x128c454858690d7 0x1494283886a9123) (w 0x10a4454855c90d7 0x232623887c49153 0x1ace25188870d65 0xf3e1e783e10ccd))) (q (q (w 0x1baa1f0c09f0705 0x138c27848df891e 0x16c402a86d491c7 0x1446288830891db) (w 0x1722477c3a10d95 0x1cca47bc3a50742 0xdbc21647338322 0x30e04c80c291fb)) (q (w 0x22f2098c8550261 0x1e2a42ac20f00a6 0xf40a2478b880e 0x22f61ce88ee807b) (w 0xc52477c537032d 0x14b41e348ff80ce 0x14b602780ca878f 0xe0a484c04f0f8d)))))) (q (q (q (q (q (w 0x221c251490b816a 0x29405084de910f 0x243e0a882b2921b 0x240a488c0eb046d) (w 0x83c0fb49038312 0x244e0a8877e83ef 0x1b52488c1b11221 0x19a248ac7050736)) (q (w 0x38c2ea49178916 0x67c33281b9107e 0x1ffc380870d0876 0x116c251857d0ac2) (w 0x1a0437987270526 0x160c2ba82ba8877 0xaee21d86970946 0x1b8a21dc3671085))) (q (q (w 0xaec390445b8916 0x100c19d42bb88b6 0xeac1d687010da2 0x1b441d387008d2f) (w 0x175407187391056 0x116c39045d58d2e 0x1a0438b82bb0baa 0x116215dc7270de6)) (q (w 0x1254390445980ca 0x229215dc2bb08b6 0x6a4482445b8316 0x175607182368353) (w 0x46a340c4650905 0x4dc04d824b024a 0x169409b8392824b 0x10c43ac84970db6)))) (q (q (q (w 0x78209bc48f0796 0x72c22f424b8082 0x26c092811b0966 0xf2c218831d0726) (w 0xdfa2d2c5a5026e 0xc7419185a50312 0x16961e5842d0862 0x123c34bc4970db5)) (q (w 0x1a5a2d2c7590b4a 0xee421881250726 0x4961e5848f0eb2 0x125c04d83930db5) (w 0xb4425c47018236 0x84424386eb0af2 0x72c380818b0d1e 0x494259846308be))) (q (q (w 0x123c2d587590772 0xd6409b85a506f6 0xc74218842d028e 0x21c418441258796) (w 0x161427b853301fe 0x33426f41378b0e 0x1672168c3170192 0x168a184c16702a2)) (q (w 0x53e1848603029e 0xa26144884f03ad 0x146222fc3fb0249 0x123c318446387fa) (w 0x1b6c3ff86ea8967 0xe3a2d1c825091e 0x7940e045a585e2 0x7960cf80590f92))))) (q (q (q (q (w 0x222a2d2c4010b49 0x14c47547018802 0x1c5e247834e8e1b 0x3160628069021d) (w 0x10cc1a584fb0dd5 0x36406280090802 0x644266800b01c2 0x2e1e583df07b6)) (q (w 0x13ec14b834b0335 0x1b9a062c4cd0972 0x133421980c51182 0x2e00582450322) (w 0x2e00584011111 0x2c444878b0dd5 0x20cc3c286de8017 0x196c19c805704a2))) (q (q (w 0x1924363834f0b56 0x13340c8843107f6 0x100445c800b018b 0x64426683d71112) (w 0xa5e1bc87168017 0xfec14b848f0189 0x2c46684310c92 0x22e2005c191099a)) (q (w 0x124400540c58802 0x190c2dd883a8017 0x2044380832b0012 0x13340c8845f0016) (w 0xa5e00180f28017 0xce625e834b06f9 0x1d1a1a5c3d10f65 0x5c07d434f84ca)))) (q (q (q (w 0x97c290401781fe 0x8a103c16b040e 0x19c32c40238806 0x3a404e43cb8b42) (w 0xf6e2b1843887af 0xf6e1ed85910959 0xb34374813b0d1d 0x1b7c246865b0912)) (q (w 0x4ec36f43df8dd6 0x1e0c222868e8873 0x1bac24486e90276 0x90c36f848d0cb6) (w 0x1ba409d8782888b 0x111424486df094a 0x1116121848d0cb6 0x12ba22fc3690f29))) (q (q (w 0x10e437444918786 0x10e434744af8d1e 0x1f040fd81b48873 0x111412186eb0f06) (w 0x90e1ef868f01be 0x90c34783070dd5 0x122409d86e88487 0x90c246865b0dbe)) (q (w 0xc1e24486e88487 0x1e1a1efc1870bdd 0x123c36e444582ce 0x104c2068666899b) (w 0x14861e6832a89f7 0x18f2227c19d089d 0x122432585638276 0x18c22c8c48d0b16))))))))) (q (q (q (q (q (q (q (q (w 0x1c0632386498916 0x442a085910c8d 0x192a2c8c00d000e 0x1d042ff47178966) (w 0x17542ad82810a92 0xf74290428184f2 0x1d1e249861c8a43 0x15d43c3c36711b1)) (q (w 0x12642ad478b8b06 0x18e420187e10f67 0x1c29e878b1023 0x20423c5c011001a) (w 0x15243c584a3074e 0x14f40ce844b08e2 0x1904008800d000e 0x67400682fe8897))) (q (q (w 0x1c32085410896 0x1d1a17fc011001a 0x44003853f04ba 0x125c31a444b801a) (w 0xe9c0ac832e8c6b 0x100c3f0887c8e8f 0x192c22587470c72 0x15243a08607091e)) (q (w 0x14fc2a081d3039a 0xa040068011000e 0x1c0088541033a 0x1c29e8635001a) (w 0x18e2140c011001a 0x15d42a485bb0f0e 0x1c00884a30b06 0x193a3a0c471001a)))) (q (q (q (w 0xe9c31c838f0806 0x1c29e85410e82 0xa0400684430022 0x12b2140c63505fe) (w 0x1a042b8873b0896 0x4429c8465041a 0x442a0800d000e 0x11c438b800d000e)) (q (w 0x110e17a844e85ff 0x112e1c183bb0961 0xa0417f84430c69 0x16f42c884950c82) (w 0x1f8444c83948503 0x10dc22542ff81c6 0x123c325443785ae 0x1034209832a8897))) (q (q (w 0x12b6245853e889f 0xcaa2c8c34703c1 0x10cc1e483d506de 0xf5440747178862) (w 0x101c1fe832b0e83 0x193a38bc4c90e2e 0xa042de849d0d32 0x1e1e24986308d33)) (q (w 0x100c219478b8c3a 0x6e430e480f8992 0x112c15582810ac6 0x54c448444b8c62) (w 0x15ec12086070d7e 0x175427e80c701de 0x340038011046e 0x13f62258625033a))))) (q (q (q (q (w 0x4400386350d7d 0x20e43124563801a 0x9042b145d58896 0x112c31284fd0baa) (w 0x158e11f877289fb 0x156c27e833f0c9d 0x3400380110392 0x994314433f8896)) (q (w 0x1c0424c833e8897 0x13f62568646867f 0x13f209bc059026d 0x1c008833f074e) (w 0xf8c485433f801a 0xc04132844f0bc2 0x162c29c83530c52 0x190424984430676))) (q (q (w 0x16f434c854f0a7e 0x192435f83ab073a 0x73400680070022 0xc06325833f0c5a) (w 0x110c19d844f118d 0x153c29f864105ba 0x441d5839d0d32 0x13f40e6800d000e)) (q (w 0x3400380110602 0xc06259833f0c5a 0x17ac10d843707b5 0x14fc251857d0e76) (w 0x192c18084650f16 0x4400386bf0966 0xcfe31e809f001a 0x1e2c1a9c8010d85)))) (q (q (q (w 0x1c35f833f0c7a 0xc06180800d0022 0xc0219fc7ed0945 0xf641c143018c92) (w 0x16440bf8580886f 0x110e1c9838f01e6 0x128a227c3ad0945 0xf2421844b38afe)) (q (w 0x14e623283da89fb 0x1afa2bfc3ad09e5 0x440038649092e 0xf241954581801a) (w 0xd1c111459187aa 0xdec3154223833a 0x17841ec8189085e 0x87c2c7809f0146))) (q (q (w 0x161c29284e5088a 0xc0431c84030946 0x9dc32486bf0502 0x150412e81d30392) (w 0x153c318848f0c96 0x343c3858b0b02 0x15b20e4c011000e 0xeb4316833b092a)) (q (w 0x18e420182810392 0x1afc2c0854f0602 0x3400880070c92 0x74e14984ba8393) (w 0x16940bf819b01e6 0x3400887170676 0x13242018393039a 0x110c1a881d2839b)))))) (q (q (q (q (q (w 0x74e264840303c2 0x181c0c586a30029 0xbec2c885970862 0x128c2c384f703a6) (w 0x3d40e6853d075a 0x31c1c787870b16 0x153c31884030726 0x1c32486bf0b02)) (q (w 0x724264800d0022 0x16420e6c3010c72 0x203c32084310446 0x7342de86990322) (w 0x100c31881c90992 0x16042a783010c72 0x193c0068011000e 0x7261bd87e6801b))) (q (q (w 0x1b920e6c0ef0535 0x74e1c7831307de 0x78600682d50729 0x1eca10fc4670955) (w 0x3416a839501c6 0x74a111c4ad0d7e 0x13dc2a180ff008e 0x7842c38585018e)) (q (w 0x20f416a82d30946 0x1054303815303aa 0x88c2bd83ab07de 0x100c45784ad0d7e) (w 0xc6c19083270a92 0x3416a838f001a 0x74c24b885a83a7 0x34193831b0642)))) (q (q (q (w 0x1020e9c4ad0d7e 0xfec02041e18802 0x9de0c885508447 0x153a092c4c10249) (w 0x153a14dc0d701be 0x74a169c06100b6 0x189c00983018012 0x1e04258432186ea)) (q (w 0x702200c26102ba 0xf0421541c190ce 0x17aa1b0c3610887 0xd34046444588ca) (w 0x146a046c187012a 0x103c1c944678426 0x12ae12e8558881f 0x1bea16cc52705b1))) (q (q (w 0x21cc46044ad892e 0x16443387c88977 0xf4404680088a7b 0xf44004408d87c6) (w 0xbec3fb454187c6 0x26404d81288a9f 0x47e1da811e8aa3 0x4ca0d4c2570351)) (q (w 0xad2095c12b0fb2 0x1e3a1dac26102c2 0xfec1c94559847e 0x16061d488448adb) (w 0x10ba21bc0b5086d 0x3641ca458f87b2 0x190c17880088b23 0x16f619d865885e3))))) (q (q (q (q (w 0xecc1a483370ccd 0x38406c858a8693 0x1786247866a8bab 0xf2432d46258cb6) (w 0x18b607783928c4f 0x1092318c7e30cd1 0x234c21946358f2e 0x60c35382ca8c7b)) (q (w 0x190e08a86668597 0x9a628e846704d1 0x147a233c4510949 0x195c1da851d8b1a) (w 0x236c2ea458d8bc6 0x92e12588828c8f 0x10aa324c0ef0731 0x212c333442b910e))) (q (q (w 0x125c32e464b86de 0x1a8e1a4833b0c9f 0xcdc1a4886d071d 0x189c33343498d46) (w 0x193c19b83490a9e 0x189e45086608693 0xd24351c4950cc5 0x1a9e38784bc8693)) (q (w 0x18c22c6c2110b19 0xd1c39b43498692 0x122c24a86688d7f 0x21bc32b46c38cb6) (w 0x57419f46e584a2 0x2fc2df85e3075a 0x1b92380c09f0172 0xb5c1ed86570312)))) (q (q (q (w 0x26c19387010706 0xdfc1c98223018e 0xcec232865906fa 0x187427d86610772) (w 0x1b9618e83230692 0x193a172c2e50705 0x198c3ae866b0dca 0x1942372c65b0d86)) (q (w 0x125424c86630e72 0x1c5e073858a8e1f 0x201202fc05f0625 0x5c40e647378632) (w 0x10cc1a48430839b 0x3b414c82868ee7 0x5a430085a1082a 0x8d2143c14702a6))) (q (q (w 0xedc178423581d2 0x191c2c88393013a 0x2761c182dd0c3a 0x194424584990cd1) (w 0x191e32c885d0b23 0x40e2ea8103036d 0x19420dbc0b9036d 0x20ac07187818932)) (q (w 0xe9c21547878cda 0x1964334836902ae 0x180424583bb0b42 0x374081806100ca) (w 0x163432940dd8baa 0xb04178823f07c6 0x1e043f087fb0766 0x19ac055809d0776))))))) (q (q (q (q (q (q (w 0x1d6c03287530b16 0x187432c86470796 0x56432b87a0813b 0x19ac16683e30ca6) (w 0xecc1e7841b0cce 0x1f843fd82fb07de 0x4d41dd878105fe 0x2741d38303083a)) (q (w 0xe5417388528207 0x2ac081838305ae 0x2741d380470b16 0xde01b83948207) (w 0xe4c17383ef0f29 0x16841b48157072a 0xe9c01b810300c2 0x197a04ec047013a))) (q (q (w 0xe143a6809d0f0e 0x1e1c334409d922e 0x27406e865f0916 0x100c2648772813b) (w 0x40e1f9875e81bb 0x1e6a17fc0e30b21 0x168447a85e3029a 0xbf432c83a70d52)) (q (w 0x187424a866305ea 0xe541c2874d013a 0xe4c1f7882b0cbe 0x2762c2854305fe) (w 0x128c1d3870f0cb1 0xbfc415865f013a 0x234204ec9170cda 0x3b438b42fd817e)))) (q (q (q (w 0xee404d832681db 0xe4a17fc2f105c2 0x20c3214327818e 0x2421d9c1450282) (w 0x4a4099813d0692 0xa5430a807504de 0x18042f183b30516 0x5ac0a9815f0ca6)) (q (w 0x4ba09ec61d028e 0x4be10986150a36 0x4cc13781cd0f01 0x19b4318861d082a) (w 0x37433641cd85fa 0x19b414381cc81bb 0x37432f81530c02 0x73604e85bf028e))) (q (q (w 0x1dc03780ed0279 0x54c3008415039a 0x37432f828705fa 0x19b404e85bf028e) (w 0x5a42d0815f0bc6 0x16fc0a380dd0cbe 0xf0c2f0413d813a 0x1442109c5e3039b)) (q (w 0x16fc32c83ad00aa 0x1562d0835905ce 0x1541ba864b0891 0x31c21683470326) (w 0x100c264838f0ee6 0x18c4336809d1056 0xb7417f4055827a 0x191c1c782fd0706))))) (q (q (q (q (w 0xa1e30e83030726 0x11c424084b30ae5 0xa4c1b38465097a 0x19b433084990ca2) (w 0x18c404e85bf0756 0xa1c32c80550cbe 0xa221a3c48f0cd6 0x1cfc133826f01d2)) (q (w 0x99e0c380770266 0x99c2d088870679 0x198c2df83ab0c3a 0x105427d840d092a) (w 0x19b402a865f07de 0x13ca133c631013a 0xeac09e8267013e 0x197c318809d0b7e))) (q (q (w 0xbf41c1426780aa 0x9be32c864705ba 0x13ec13782670f01 0x15432f8213068e) (w 0x1561dd866d0c62 0x19aa109c3ab122d 0x9bc3ad85e30786 0x100c32f84fb0776)) (q (w 0x75433442678cda 0x194c0b583ef0916 0x100c32f821300aa 0x99c04e85bf0cda) (w 0x99e1b381368427 0xde424084d5102d 0x18bc25a428986b2 0xcf632f84d506ce)))) (q (q (q (w 0xcf41a3c189085d 0x11941b585a10512 0xeb425185830aea 0x2742df866d04de) (w 0x84c2458669094e 0x15432985e10776 0xcec351426f8cc2 0x30c38082898cb2)) (q (w 0x11941ed82d70706 0xf0c32f882b018e 0x27433685e30cae 0xeec109848b0cd2) (w 0x198402a86530bc2 0xd6c440426f84de 0xc9c3ea842e867b 0x113c2c384f7075a))) (q (q (w 0x2742df86e50cb2 0xeec2458669050e 0x19b410980550ca6 0xc9c133865e864f) (w 0x19b41a5860102a2 0xa1c32c844f075a 0x154329809d0b7e 0xeec109848b0cd2)) (q (w 0x5ac133844e864f 0xeb432f80550ca6 0x122c33482870cb2 0x2742df83bb0426) (w 0x1fa406387d48797 0x199c1e5882b071e 0xeb4137866d064e 0x1964227858709ee)))))) (q (q (q (q (q (w 0x19a404e85bf050e 0xa1e1dd82130916 0xa1c2f181cd0cbd 0xf6c23f87ea839b) (w 0xb5c2928533060a 0x128c1c185870b0a 0x19ac2c586570e02 0xee409286610136)) (q (w 0x178c1dd848b0cd2 0x194c04e85bf050e 0x20ac063804100aa 0x84c0e6838f05ce) (w 0x153c35141258cda 0x122c33481250cce 0xcfa092c1cd04de 0x49432c82ff07c2))) (q (q (w 0x18741dd848b0cd2 0xa1c2f1815d04de 0x154329809d0b7e 0x31c1098041071e) (w 0x1060e6866d1056 0x19a402083ad0511 0x2742df82130916 0x37c06b853e8083)) (q (w 0x73645b85ca824b 0x5c430a828b027d 0x120c0d38722827f 0x28c2f84213837e) (w 0x9f40e2426f8b9a 0x16442941c58506 0xeb43644287875a 0xa2e41b86f711ee)))) (q (q (q (w 0x208a17fc1510bbd 0x2f40e9430581be 0x83441640ad815a 0x8fc14982c2864f) (w 0xf3e12e83da8797 0x1c42105c20b0769 0x2e40e943b58276 0x4ec37743e18156)) (q (w 0x56e051815a87e7 0x11fe30584930c01 0x109c21483bd1125 0xf542e343318662) (w 0x44c0a144b38792 0x176261805c89e7 0xa6a27dc8bd1229 0x1014316429b81c6))) (q (q (w 0xbf606082fc880b 0x62145c0f50515 0x64440740198396 0x7260be81c88a37) (w 0x15621aac41706a9 0x12ec256453f81be 0x4be0c3812e895b 0x22a217cc3a905f1)) (q (w 0x7c404244bb8752 0x8c2047c095011e 0x225c2ad41f18bae 0x66c2a5455985aa) (w 0x1b820cdc1cb039e 0xccc10f41cf891e 0x152e24785fa843f 0x22b227ec3ff09f9))))) (q (q (q (q (w 0xf341dc457387b2 0x2064335458b822a 0x45608a86a68b1b 0x3ee07d852d0201) (w 0xc5c221c79f0885 0x14b647283f507e2 0x27432e4591873e 0xe742df85d58cb6)) (q (w 0x1854049462d8756 0xecc04180ed09e6 0x168420a82990cce 0x18041a483e307a2) (w 0x51c0a9813d02d2 0x19b404e85bf0c3a 0x105406a842681db 0x3b42f140d587de))) (q (q (w 0x3b604e85bf02be 0x3b404e86af0b7d 0x18b406a828900aa 0x19b404e85bf00aa) (w 0x178402a86270c62 0x1094381848480ab 0x160c2ba85850a86 0xe0c16b828681db)) (q (w 0xe3c17e865905ce 0x100c1ec88cf0676 0x16f209ec09d0b7e 0x18b443a86b301aa) (w 0x10042f1813d0cbe 0x193c04e80410b7e 0x189433184650cb6 0x197a020c6310cda)))) (q (q (q (w 0xcec02a866d0806 0x18c4331865b0c9e 0x19b204ec0410ca6 0x1804296865f1006) (w 0x195433280d10196 0x158400d85850a86 0x13dc07f84650afa 0x1641d6844f0b0e)) (q (w 0x18c404e86590afe 0x6e31280410ca6 0x154336882b0cbd 0x3fc063801b0cba) (w 0xeb402c858709ee 0x18c404e8659089e 0x6e32d80410ca6 0x193c02a80dd0cbd))) (q (q (w 0x16fc32d801b028e 0x6e02086530c62 0x6c2ea84970c61 0xe0a00dc6610d86) (w 0x7ec44f404185c6 0xc6419183e880ab 0xd6c1748794813b 0xe6422384bc8197)) (q (w 0x376068838a81ab 0x4f6264826903dd 0x163a0fdc3d9068d 0x1122144c40b02ea) (w 0xcac17842e38646 0x4a4089817a85fb 0x88c0f0800e8227 0x54c1fb84ba83c3)))))))) (q (q (q (q (q (q (q (w 0x85414a84f28447 0x104c14242958c2a 0xcae05581d2850b 0x1a44071882b0d3d) (w 0x170c1d386930742 0xf540204347875a 0xd6e07088728693 0xd1e1a384990cdd)) (q (w 0x182c2f783f70f59 0x2fc05781d28717 0xece20a87288743 0x1d821f4c3ff0b15) (w 0x10c208cc40d0232 0x74a1ffc18b07b2 0x17e44782f500be 0x9da200c40d0725))) (q (q (w 0xf543aa44478792 0x74c44782c0889f 0xc5622983148583 0xd2446e801f05ea) (w 0x7e170837507aa 0xd2607880e903a5 0x8ba242c8c50035 0xbc2117c0350066)) (q (w 0x13ce07487fb0ada 0x172a249c4930035 0x90c2e5452d8756 0x1046208856e8b17) (w 0x74a2b7c3fd0971 0x7da2d0c86f0f96 0x17aa2dec20f0ce6 0xb840e945bf833e)))) (q (q (q (w 0x1756245867685c3 0x143a233c4cf08cd 0x122c2c5450f84be 0x122c36f45e18baa) (w 0x119a300c13b0bc7 0x18043ee44678482 0x62c09e87a48c2b 0x175400686150482)) (q (w 0x4ec2f3413d8fca 0x18a434a46158bea 0x14a40c982c88c3b 0x1b1c2d5829300b2) (w 0x200427f81f70dd6 0x133c12086df033e 0x122c242843908ce 0x178409e848d0036))) (q (q (w 0x201a09ec7d30baa 0x122c25741f78546 0x904244823d0036 0x1edc15b42c98baa) (w 0x6e60dc801a88cf 0x1be2111c0d10445 0x12be36d8485891e 0x226c06b806103a5)) (q (w 0xb122f0c109021e 0x16ac128826507be 0x1e0c34582930c52 0x11942c5868f0dd6) (w 0x178c0cf848b0276 0x122c18385d50592 0x122c36e42c58fca 0x4f6162813d0593))))) (q (q (q (q (w 0x22162c11f0251 0x4ca183c3dd079a 0xe6c06543df84d6 0x162e10686808197) (w 0x1c5207cc8e301f1 0x15a421f45d58c52 0x242a080408ad3 0x18961de86348083)) (q (w 0x74a20cc4690831 0x85c2dd462781c2 0x230c3ce42178806 0x127c09e462d8592) (w 0x1b6c10b87a48c5f 0xb24267848b0c5e 0x11d445842178c5a 0x18b631486fc899f))) (q (q (w 0x6a313c6270725 0x1f44318c48d0c02 0x85e10b87dd0912 0x8a433882630351) (w 0x4f411481b28353 0x189c06c83928c6b 0x7fc2d4848681b3 0x17b40c182cb0c0a)) (q (w 0x17ac12882650ae2 0x1b343d4819f0c52 0x7fc16545a9801a 0x9942b885ef090e) (w 0x67c23286290bd6 0x6cc2d483670dbe 0x6c09e800d0452 0x1e9424584c7091a)))) (q (q (q (w 0x12243e88217048a 0x1e943c186048367 0x121c28085288597 0xb2c2d5883300ae) (w 0x1f74122862904a2 0x119410b8367001a 0x60c1c542cb8fa6 0x131c3d2417982f2)) (q (w 0x9143bb8451094a 0xb2c1cd8178848b 0x122c00d86db0dbe 0x9140d98217091a) (w 0x5e63ce87dd0fa6 0xd5a098c1310265 0x18c40bc41b385e6 0x85e0cf84aa82f3))) (q (q (w 0x1742122c13b0c21 0x5e43e842cb8276 0xd6c0e941798912 0x1c9416a42f38156) (w 0x3c18042d5860e 0xf7439283cd001f 0x3e009800e8603 0x3a1abc1891145)) (q (w 0x6241ab8813018a 0x6261d486c6818b 0xd5e1e983e7001d 0x1443e387b50345) (w 0xe2e02c84668347 0x14f20d1c0a50345 0xada069c0d30356 0x18bc36d41ab9062)))))) (q (q (q (q (q (w 0x6aa1cdc6350916 0x1b7a1d4c0a5009e 0xd3c28a85650d62 0x1f940bc84890fa2) (w 0xf3620187a4869f 0xe4a1a7c48b069d 0x81c13d43d38ffa 0x67c10b80d30142)) (q (w 0x8a433880590716 0x1b1c36f816b0346 0x5e409e81890dc6 0x1f74245839b0fca) (w 0x1640d540d38fa6 0x14f405081a88347 0x169c06781530346 0xe6c36341a989e2))) (q (q (w 0xea40d485808357 0x182a067c0cf02a6 0x6ac37180cf0766 0x4f43f287a50bc6) (w 0xe6c24581890fa6 0x116a067c0d302f2 0x1e92069c301079a 0x17ba069c0d3117e)) (q (w 0xb2406981798916 0x16ac2ba836a81a7 0xac429186c70dbe 0x9e40a3868f04ba) (w 0xc0425c8431018a 0x1e942628403117e 0x34c0bc839b0fca 0xb2424584890fa2)))) (q (q (q (w 0x2152062c34f019e 0x3143bd40cf9002 0x3a062c13d093e 0x10c41bc80d387fa) (w 0xfb209ec193086a 0xc642168433030a 0x57428641798646 0x6a606286e08313)) (q (w 0x6ae0b880db1139 0x1df2103c33711b5 0x39c3df4217816a 0x39e0b98299082a) (w 0x3f213dc4171109 0x6a028c051014a 0x103412542b18f7a 0x3041ef424b8646))) (q (q (w 0xd3e26086ea8183 0x10c21b5c40b0dd5 0x5f409088b3069e 0xd8c185417d86d6) (w 0x1afc28d421f843e 0x9d613a801a869f 0x6a11ec23d0035 0x1d0c00d4227844e)) (q (w 0x2f605e801a86d7 0x92211dc23b0035 0x86412342498432 0x896112801a848f) (w 0x6a135c26b0035 0x1aec00d438b88f6 0xea610c86ac8737 0x6a05bc0b70035))))) (q (q (q (q (w 0xabc00d43b39052 0xf36369801a855f 0x6a127c24f0035 0x2cc00d43df8bca) (w 0x30e10c80c28167 0x6a095c2190255 0x30400d40ad815a 0x3060d486e68037)) (q (w 0x8661e883e3001d 0x18f21f3c6b10ddd 0xfb620382930992 0x3c1ea813d03dd) (w 0x8fc26483ed08c6 0x1db437686db0df6 0x1e742ec413d8556 0xfb63ab872a83df))) (q (q (w 0x1adc38844518fa6 0x7bc34d815d04c2 0x1ada130c4510bf2 0xf6448185b102ce) (w 0x116e34d844f0f5e 0x98422d825d0925 0x114438881ef0d36 0xc342dd863683df)) (q (w 0x171c1c1842d08c6 0x132422787af0966 0x9841c088fc84c3 0xc36264844f0f5e) (w 0xd4423a84530621 0x9841b7830d096a 0x7bc22787af0992 0xdbc19041ef8916)))) (q (q (q (w 0x7bc21c87e484c3 0x67c067430d88a2 0x21e2758086819f 0x7ac1a0806d0ebd) (w 0x1b6232858b0d06 0x7ae13587f5049d 0xc3618681ef0dcd 0x8460b382110e91)) (q (w 0x171c03f81110635 0x45413d81450282 0x1fe00682a50dea 0x10cc130884b05c5) (w 0x123c39542e38806 0x97424986e68623 0xd0612a850e8643 0x17e17a88d500bd))) (q (q (w 0x2be45680af0635 0x123c397844b0e29 0x1da42fe87ff0926 0x1ffc2fe431b8ffe) (w 0xd4642e81d30ae6 0x124c13287ff0ba9 0x1ffc397435186a2 0x9821a8c5a306a2)) (q (w 0x13ca1c0c8dd0ff2 0xc6e1a880110636 0xbd424588c10e59 0xd4645a87fb0806) (w 0x217400fc01f03a5 0x134a21cc48b06a2 0x10c2228c42d0336 0xdec0cd819509a6))))))) (q (q (q (q (q (q (w 0xfec1dc811b08a2 0x15cc46d848f0012 0x169420280070916 0x46e21c83510636) (w 0x65614085590af5 0xd4442e811b03a5 0x46c425800e8237 0x1c6a08dc5a50872)) (q (w 0x212c33f848b0932 0x153c38f419b8236 0x126433f431b9012 0x3a1bdc11b06a3) (w 0x1c6a0cdc31b0336 0x74a18dc48b06f6 0x2641bdc3130066 0xc6c3a982f50702))) (q (q (w 0x66c1ba82dd089e 0xc6e43b83948337 0x26400f438185ee 0xb741c0848b089e) (w 0x1254396401f86ea 0x122c0cd801f1056 0x1a6c401872c803f 0x17642d884650422)) (q (w 0xe52108c7110e56 0x784079856d05fa 0x46e00f811b0b4a 0x2643a2856d0025) (w 0x125410842fd803e 0x724249848f0916 0x46e0cd82fd0236 0x236c00f81e103a5)))) (q (q (q (w 0xe0a08dc11b0156 0x7c08d81e105c2 0xe4c04d83b88237 0x169408d801307f6) (w 0x1694007401f803e 0x7e00f83d50792 0x186437c84050d0d 0xdbc0bc411b8e0e)) (q (w 0x66e162813282f3 0x100c28d833704ed 0x7863c4829a8393 0x23a108c77b0ded) (w 0x1cfc191831d06fa 0xc05881ab00de 0xfaa058c181000a 0x132421941ab866e))) (q (q (w 0x13bc48642c58f5e 0xf8c43d40fb81f6 0x1bc05e813285c3 0xc7624786da85fb) (w 0xa5a191c4990eb1 0x209c37b4005800a 0xa3425c42978daa 0x1b1c25081cc851b)) (q (w 0x176c12e877e839b 0x4ec24943378b86 0x20742e185d10b96 0xcc419e810286df) (w 0xcc6271851e8207 0x83c3bc81bb06d9 0xdf624986dc86db 0x19021c0c4930b55))))) (q (q (q (q (w 0x223c38f43938d32 0x840e943b98a92 0x1242010c89b021e 0xd34042410f8e76) (w 0x71c10a8019012a 0x19da00cc061031a 0x30412181c7893a 0xf0c25840c18942)) (q (w 0x122c060424384ca 0xd3635887148183 0x38406084ad0e59 0x1a1424a867e87d7) (w 0x38406080430572 0xfac07a83930ab2 0x23cc07a83930ab2 0x156c2b185588087))) (q (q (w 0xe4c1ad80428727 0x127438d404391e6 0x10c06084990727 0x31437843eb86b6) (w 0xfee114849d0c7e 0x10e62e9838b0c25 0x23c2228c38b08fd 0x7e61f1801b03f2)) (q (w 0x4e620b85410271 0x11460ac8451103d 0x9d403a85510335 0x202c0da419b8396) (w 0x72e11d83b3055e 0x37c06b80b70c0d 0x5840a5859d0396 0x207c11d838b028e)))) (q (q (q (w 0x38c24d860c84eb 0x72e1c584390396 0x5431084370249 0xe0200ac0d701be) (w 0x5611d8015016e 0x72c0aa82ab0502 0x49640f814704ea 0x205411887d7113d)) (q (w 0x1bc0cd80610bae 0x17cc2d785890eca 0xa0406f80d7024a 0x55411d838b0556) (w 0x114440f82750396 0x2ec0824125828e 0xecc15781b5006a 0x207c11d8275024a))) (q (q (w 0x20401d4035828e 0x74420582a5028a 0x51c11481890bbe 0xee01a815d02a2) (w 0x182a040c01b0c15 0x1d404080bb87b2 0x11fa040c5d70546 0xec01a81510386)) (q (w 0x1dc0fc86dc8077 0xac413d88af099a 0x183c15282cf0822 0xec2f986390b5e) (w 0x5ac0b381470556 0xee01a815d02a2 0x1b9c092c4950dc1 0x9ac03d813307b2)))))) (q (q (q (q (q (w 0x2f400382a7049e 0x1ac0154007828e 0x2f446b8379066a 0x18c2d5406b80fa) (w 0x9842c782df0056 0x1f4099822500d6 0x8f40038009060e 0x3940e98115017a)) (q (w 0xec1be840b01d6 0xd407a816702d6 0x1f12003c2a5028e 0x102c152800700aa) (w 0x11fc01a816b06fa 0x17ba003c03502a2 0xd40ae80070926 0x26464858a800f))) (q (q (w 0x5742fc84970be1 0x1732015c007018a 0xee2ec8035892e 0xae00380c50056) (w 0xeec02ac59b03d5 0x84a031c4650962 0x16542c985070aea 0x1b5422b805900c6)) (q (w 0xc84388830d08ca 0x3410684970b62 0x102c05680c50556 0x6a031c2a51222) (w 0x15200dc3d90b36 0x102c37485b307b2 0x24440568063001a 0x1b6a02ac01d054a)))) (q (q (q (w 0x1542d6806f0036 0x74c015881f02ce 0x244407780e5001a 0x51c06d840b054a) (w 0x125c306401b800e 0x1c06281510c2e 0x1c062803b0036 0x7dc01080b28077)) (q (w 0x3401d823b0eca 0x89a010c007028e 0xa8c2eb826b03be 0x101c25e403b845a) (w 0x156096872508ea 0x6640a786b90b71 0x12f41fe84070026 0xec02a826b08ee))) (q (q (w 0x4404c80d70136 0x1c0a382ab0042 0x52c2dc40118036 0xbfc2db401382ba) (w 0x55400a40138026 0x4400981470296 0x2dc2ce40158036 0x51c1ef860702c2)) (q (w 0x3400a40218026 0x8ec18280d70042 0x1c11480110026 0x11d425e40118036) (w 0x8617e8307002b 0x86010863304d5 0x15ec148859906de 0xaac0a881550502))))) (q (q (q (q (w 0x3a42018007028e 0x44071801301e2 0x175c010403b8036 0x181c18480bd0336) (w 0x4c01d85b90bfe 0x38c20180e901e2 0x1c0a3801b0022 0x183c0a885ce8023)) (q (w 0x38c077801b86e2 0xee24b86ec8043 0x84062816b0e0a 0x163202ac0070022) (w 0x15d424781390012 0x16642c185cb00de 0xaa41ce816d0946 0x17442e6857b079a))) (q (q (w 0x244407280550bb2 0x8a400d8135054a 0x440108007018a 0xa7408f40098242) (w 0x94100812910a2 0x124c059839b013a 0x1d743b281f704d6 0xe2c11d800d01ae)) (q (w 0x3140a382ab0012 0x260088021000e 0x960b281590bbd 0x94154814b0be5) (w 0x4411480f50716 0x21642e740558012 0x2402a80638fe2 0x20ac01540098022)))) (q (q (q (w 0xc1a008c0630012 0x74c03d813306aa 0xa3c13580ad0222 0xb3c205819d0282) (w 0xae15289110542 0x75c17e81170c0d 0x2ec096813300ea 0x6c40d780ad04d6)) (q (w 0x20411b40558bfe 0xac2ff830900aa 0x1c0a881470012 0x172a015c011103e) (w 0x9ec0f5856707c6 0x173c1e6816d0b32 0x6c0a384110242 0x2f417086dc80ab))) (q (q (w 0x1d4457836b0b12 0x59c0b585af04f6 0x674127826b00aa 0x244415082cf0822) (w 0x44015801b054a 0x1e0038009028e 0x4611d87650211 0x124c2f7814b0c15)) (q (w 0x24003838b0022 0x1e24986eb028e 0x1b62004c17d0b55 0x1bac1d68709003e) (w 0xc3c35040118756 0x15624f83fa8057 0xb52020c0bf0081 0x104c19d40638a42)))))))))) (q (q (q (q (w 0x1ee062844880d7 0x12a040c3a703a9 0x61c134404b8746 0x26e1d6884c8133) (w 0x6204ec45d08e5 0x5c42d040198006 0x1be037808c815b 0x32a046c1730529)) (q (w 0x5c408940b387ea 0x2ee1de822a816f 0x14a410e802d03b5 0x1640cf87bb03ca) (w 0x2f60af857e805b 0xf4a05fc16b0ee1 0x48c04440cb826a 0x1114395408982c6))) (q (q (w 0x78a072c6e707ca 0x394434872b097e 0xadc04f80890bf2 0x9443b384e90af2) (w 0x1e1427f85050a0e 0xda402b820f0a52 0xbac06e4089833e 0x37636a86f70516)) (q (w 0x1b542d888ed0fe5 0x254018809081cb 0x43406f81d28063 0x8bc0e9409591d2) (w 0xd7429d4095812a 0x13418584d906c6 0x27c050838305ae 0x136028805901fa)))) (q (q (q (w 0x15dc29f80a903a5 0x38c11f8183111a 0x37e23285be8153 0xd1c34640eb8ba2) (w 0x1504404870881e3 0x126433d4109915a 0x4241ca83490223 0xe9437683ad0d96)) (q (w 0x22b2084c3ab0dba 0x1d8408441138a82 0x202408986390ed2 0xeb436583a50dda) (w 0xf4408c41098dba 0x45640481131106 0x202408a8109115d 0xeb436e86ed0d96))) (q (q (w 0x22ba084c639074a 0x45e31c81151012 0x15f208cc5390df9 0x45c01d411f81be) (w 0x4242e780b50efa 0x20341ab81e28077 0xec36e411784e6 0x9743b7862a8077)) (w 0xe0c16b811904a2 0x1c1c05a83e30926 0x8cc6dd091e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6003845802398177097205290543136772),(2,819742003801809029),(3,100609676443681),(4,9335065927772095619088),(5,1139534415212847257),(6,163),(7,14631420108),(8,1144032510972993561),(9,711654513232584737),(10,1148544913472348350),(11,10330573015638421454853),(12,58337054081508224680427653),(13,1008893188150665249),(14,1148557008301383839),(15,123709488275657),(16,8265109719557211693089),(17,1148557008301646014),(18,711654509541597217),(19,990909029432852621),(20,77077507502606249610174614),(21,109959283671107),(22,34714098604284611795312095269119495392206809874436),(24,7674638256168252833927),(26,117657945710616),(27,118207567437959),(29,77077286047087476651851865),(30,67102725648525156399890567),(32,981901830580838533),(33,532378599313879956115267026998),(34,8523301086194899755143),(37,3468379739159299039239),(38,29963905969095179846387249097854218254111467577366),(40,84628054328772926644600837),(42,1753143),(46,1148557007093506231),(47,8523364150336397279385),(49,8302030241950000717958),(53,1148544913002586313),(54,517290344743196244867967938508713745661996),(55,547233879785268492816664821893),(61,1153061709051314382),(63,347129224992730474656288945580729219186808),(64,544988887534608416),(67,130869171668525777130995720),(68,5030433758789686854457950934048785),(70,549703714644382320567417708686),(71,515045321926098099812703469702),(73,7674638256168252850309),(74,57430765657760713921413252),(76,77378373727311666691154065),(77,12101609091893742321689),(78,4095636594410358423596),(84,968380035038945433),(86,66498779238544156535169158),(87,544758000149532182776164556934),(88,37222846507322080862869729226383229061),(89,3579060206902842753032),(91,32071479521656860587651390155357560972),(93,106390084249004992301891615),(94,4464548955135687204884),(95,36573585108045337551306777),(96,2039961),(97,5756068781163868618805),(98,2040039),(101,1135025314268889212),(103,454892701100441617),(105,1148541615004565708),(106,77077544396111991228653718),(108,122060220342404),(110,6937198167393267421107041014636569),(111,229256563826741),(114,812163626551371781149423091737),(115,9408807857625299656851),(117,1878084615886250008),(118,933483865652376807640752848944),(120,900825486711267392),(123,1711436585125765173),(124,18135842793220184280825864),(125,1012719580189832895337616113689),(129,32154429962150614613394446988229873694625247789087),(132,77077285848909300160471065),(135,1878069770600284189),(136,123157517115488),(137,959379983817744517),(138,77077101642727926034350237),(139,633902378470036933847698088084),(140,8265064692907190198368),(141,9297717512285737893918),(143,207266331271221),(146,15436775545),(149,5111711971772292256281481385705525),(151,544751954487240799467821211788),(152,4462669912998103529001676059066508),(155,933473892936661651640815976473),(157,68726255263797),(158,7896075758891352981590),(159,477898356109135971996419629198),(173,84628054238687739957616648),(187,548888),(188,633901470742785171235058294937),(189,477902286077402023408285507729),(202,64986847011609844342243352),(203,1819512527936503857),(208,4464508400198784024584),(209,30528623901018271076499476),(210,113260906135695),(212,16711843942),(213,9298167940976811319452),(214,2150158273491089243907087965470759),(217,9408879922918737567889),(218,126455515504774),(219,990909026278645893),(220,6509985817),(221,3023129),(224,26598139081100098409775112),(226,14352044306644888551455),(227,14228570215),(228,9408852905719288570009),(230,954873082366861401),(231,16980426854),(233,9798992004),(236,96725429056282854917668884),(240,497707513132654136691491266646),(247,77077322994643010936012920),(248,9408668240540165521570),(249,9408978994412750373017),(253,8302034749398522765457),(254,77077507502610097900871830),(258,14905446628856040955953),(259,7859254340435821404293),(260,217710416314417),(261,1441220604597608465),(264,14362280022),(267,959379434061930649),(268,121510330744989),(271,114860054490500462163861512),(273,3579060207452598558745),(282,968375087236694163),(284,9150553421901131186296),(285,101717107744820),(289,14020088505352818434077),(290,711637464963784734),(291,1116994424628510773),(292,1116998273120534581),(293,1148544363515273416),(297,9408879931165477626015),(304,123709689569481),(307,933473892936702188435508822041),(310,9150553435095270719608),(311,7895909108658213396501),(312,4464508418343209140256),(315,9408852909568585900185),(319,77078356169914583492591688),(322,9408956492909435781240),(323,544975691784421401),(324,9408852904619977990301),(325,1117010368754556953),(326,9445881505703014006946),(331,6937198167393267421107041015103510),(333,824242854582845526),(335,77077212197062438848536726),(348,9408708772936409096342),(349,7181353014),(350,262474118076966323544475885574),(352,64987179224166896399073412),(354,631424381738331741262315782264),(356,16711942240),(357,684615867199561752),(358,1148524020133732502),(359,1148518521434792086),(360,2150158270771006118226982751887364),(361,7895895594564756512854),(364,1787970838340345860),(365,1459221259950268420),(368,64382863906313925882445969),(369,9445881507353758081184),(370,8117526771316441645188),(375,262474119257666047147497807878),(376,8043748802220925706402),(377,8523364153081954738308),(380,3579091728798947942420),(384,123709890871453),(392,136353737048184),(394,9150621002836932591752),(395,15053020595190753755202),(397,7933036810931808010375),(398,16980295766),(399,869295895434592406),(401,2072631),(402,202317387915335),(403,12886081585),(404,7121267459154894831764),(405,959350843269759108),(407,4464508418343209238560),(408,176475643224084),(411,96723363592958178486386712),(412,77077286141691661699842238),(413,127008492937417),(414,106389051190797869844267039),(415,4464508400198784040980),(416,15089999660526313381934),(420,118209782145156),(421,1148538315798208669),(422,195730116419637),(423,9408852905719422787737),(424,126456051998822),(425,544991086155046932),(426,9408771827179080376470),(429,127008022667399),(432,106390084249003342296588320),(434,1153061707239055519),(438,3984933617465307594769),(445,62871559102898836817985668),(456,1040453574143320214),(457,136354877866039),(459,9408852905719019782279),(464,117108525670534),(468,1135012671898640437),(472,1878052727834763290),(474,1116961435118215221),(476,76774722550788294435700838),(482,262472305979671133941301526556),(483,307041169708493860410606764060),(485,77076142290422408846508185),(487,4612172462717045055541),(491,968374535534575763),(493,563009333827764284),(496,117108257235078),(499,1603399123477381173),(500,123709756268701),(501,532378599313879956115267051652),(502,16644014200),(505,963839045505916981),(511,9445746397715535241373),(512,140202431144086),(514,123709488029855),(519,120410952949910),(520,77077101530108795473338518),(524,63140865368411048762361011645593329710),(533,4464548965585007542304),(539,1013427027301343385),(541,202317320953929),(542,454900949786730532),(543,1603350193599184932),(545,67797767502728244840721968554456924192),(547,77077323035185307281006745),(549,68726255165469),(550,33249039131139350810984480),(551,1013427027905683604),(556,7859218300090709098629),(559,240188780625080475346769420296),(560,14610298723676822274079),(564,208915598319661),(565,7932964725840985636894),(566,11806479192865621934111),(567,1004420927289032734),(572,8302025738900263403679),(574,1477234008990990361),(578,117662039375958),(585,1744948),(598,139648044163193),(599,14362312790),(605,29319919473868719394070550),(613,240188780625143531241661005846),(614,16980377696),(615,9445881510652964102334),(619,13578452015094321250382),(620,1787965337157812228),(621,9150233644879191466009),(622,1823994134176776196),(623,1842008532686258180),(624,1333121018596032550),(626,3547445),(627,232759326963731751916120752148),(635,3547417),(636,1148557008100139191),(637,1117015866312695895),(638,9445746396066267529375),(641,2433305),(643,3547433),(644,14499618272979467206722),(645,1783483730447679532),(648,217901628124159125295114403848),(649,563003283292323869),(651,240188176162202194881257144328),(652,1153061707239137463),(653,9408852905719489896601),(654,176480005619772),(658,3547457),(659,3252549),(661,1040453574142976135),(662,954846692007223385),(663,13614093487150222327816),(664,3481929),(665,3514697),(667,14942340130748496445506),(669,14610298737421724516418),(671,7932969247039242313863),(673,3514721),(675,1544788003401547801),(677,117108458356764),(678,9371954918371362455710),(687,1148541614467588255),(688,3416421),(692,1391681011112771620),(694,123709756727446),(695,1153061707440677054),(698,3481969),(699,828750302635278469),(703,544975689233932308),(704,10330613570575525945366),(712,8276094665860381450281792682852377),(715,1148541614803132575),(719,169331569164341),(721,139103321989303),(723,229254952878133),(734,486432742637248529),(738,309515538777373059711404081177),(739,1117012568181407864),(752,6789226065828122886289),(757,229255422976036),(768,136897586798645),(778,864776898751143964),(782,864759852227330101),(783,17047142521),(785,14362787961),(786,37782510954695860020707388),(788,68726255222837),(789,66498779292603295183642772),(790,1008875042450669621),(797,12986944727638752878617),(799,16644751542),(802,711654512695975969),(804,999917328065290399),(806,963880279541031001),(832,1657393389731881008),(837,486442088486084625),(843,14363033721),(852,106389051217824415410806801),(853,103912238260277),(855,12986944727637813362713),(856,195721459179573),(858,3800466176181677580313),(863,140202162659535),(864,1148541614467506329),(866,12101501009900731924488),(902,10330573015088665640977),(908,9408956492908697215096),(920,954873080286290009),(921,9408852908468268966041),(922,3579060201952221798408),(923,1144037465621373086),(924,1040449724912951449),(925,3416445),(926,309517654397557393561750044704),(928,9445746392767196111008),(930,1013428127551529110),(931,36573585040491343275065375),(933,140202162446495),(935,9408668240539762811030),(936,1148536114828992671),(937,127008023060630),(939,16980574328),(940,2072696),(942,2072628),(943,262470492037476332793191841836),(944,7933005284632488460420),(945,1441256888481480736),(947,3416373),(948,959379434061930643),(949,202317387915312),(952,4464508418343074922528),(954,563003283292266521),(958,959379434061930644),(959,175926223011872),(962,454896551270416392),(964,7416419867934143488133),(966,83566440783896),(968,3449161),(969,1148557009173881015),(970,240188780625112002195978715144),(972,37782510945687010961489952),(975,15053020599039849799746),(977,240188176162170647140991401992),(978,2081017),(979,12986944728738331615249),(980,109959552278600),(981,12101501009900731940872),(983,9408956494009484279928),(984,33249444973023070375247904),(988,544983937786019872),(989,10920927395334150471705),(992,1153061708312879287),(993,10330847766002486419478),(994,1148548761762848927),(996,1333121018595950600),(998,62870636653085369849487502),(999,959367336615452819),(1001,2039932),(1005,7084252354570109820981),(1006,16711680064),(1007,968380035106267295),(1008,122060220588185),(1010,2039860),(1013,11806479192864883712025),(1015,1333105625097617433),(1021,118210789040275),(1022,1135029716073283614),(1023,1148541614467588279),(1024,229254952820756),(1025,140202833617055),(1028,140202162643145),(1037,1148524020201087142),(1040,1148541614467629206),(1042,2072663),(1045,140202833797270),(1047,131407076245671),(1050,6494006103054195196039),(1056,12986944727638820364320),(1059,202315508604967),(1060,7932996253789706584092),(1067,968390480399360030),(1070,118210990366855),(1071,122060220317767),(1072,122609976639518),(1073,1004420927825969182),(1074,968374535467376775),(1076,1657393389127729200),(1077,130868618288730361081012232),(1084,7564070402610823307400),(1085,66498484090639526938181777),(1087,1117002665260949529),(1088,106389051190798420002734111),(1089,140202431144134),(1095,1040449724912705683),(1098,9150292209824074612856),(1107,130869466838948955157495813),(1109,1657385142522028080),(1110,990909029500035205),(1111,1008926177124515936),(1117,14430101654),(1118,1008916275814670423),(1119,140203236450511),(1122,954848886466486293),(1125,114912388489348),(1133,990909029500002437),(1135,2081021),(1136,12986944728738600517705),(1139,1711436585126060123),(1142,9150485859658302169097),(1143,262470492037476332793661702193),(1148,11806353092076257017881),(1149,1333105625097601049),(1151,8560226109437798195345),(1152,871608923153180822524267855880),(1153,8302034753246343700625),(1155,175926223028284),(1156,10330573027183763333125),(1158,15089733919008555704326),(1159,11806208975237974056985),(1160,1040435979809448071),(1161,1441187618913247257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735402,get4 s2735402 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735402 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x442090c4950dfd 0x22fc457840101c6 0x22f437681190242 0xee08485cf0076) (w 0x1f0440d8809105d 0x42606284c70482 0xee01d82c90e09 0x133438382650c59)) (q (w 0x1b74249803b0be6 0xbdc01983948077 0xc43283ea8233 0xec3844121847e) (w 0xce01980368247 0x8d411981f50369 0x7a4270403781d2 0x62094c2030d02))) (q (q (w 0x864056401980e2 0xb2424b870480e3 0x4d629382da825b 0x19da06bc0d70599) (w 0x4e634783230b46 0x620a0c8cb0705 0xdfc2b7828d0532 0x146c0e480d9001e)) (q (w 0x66201800d069e 0x366267856f001d 0x7241a7824b001d 0x13f4204800e828b) (w 0x10c41e482608297 0x101c069414f8866 0xa2069c741029e 0x10ec3684029882a)))) (q (q (q (w 0x4b609686ec82ab 0x3a0b0c41506c9 0x22020b1c3550822 0x54c2ed416586be) (w 0x12541a8416d8c32 0xfe41e088ee82e3 0x10ac3b8827d075e 0x5641b387470102)) (q (w 0x6261fb87a682fb 0x6661388205065d 0x66e3c9882f0571 0x8da014c0ef0051) (w 0x67615280d581aa 0x60443d41af8c12 0x6360c681f28303 0x1f1413c88f90b71))) (q (q (w 0x6c04041b1897a 0x11c40d883ef082a 0x6c610688ab0cee 0xe4433a80ef035d) (w 0x32e07780ca835f 0x13740ec84610331 0x13c29284e509b2 0x6842c380c9019a)) (q (w 0x13e0a984a3067e 0x13240c882e30031 0x38c3b182328033 0x7f2064c23b000e) (w 0x9e4305886101aa 0x1ee4483814702b2 0x128c2c385250dba 0x20439c86c68333))))) (q (q (q (q (w 0x9e415680d507de 0x35607181990dba 0x56430588610339 0x38c09280d504e2) (w 0x136206ac20d0dba 0x1184050886b0092 0x242429288f9009e 0x128c2c384f702d6)) (q (w 0x6ba027c0bf04b2 0x182c43081b101de 0x3542e58125009e 0x1b7433b86a50dc6) (w 0x15d42c38525041a 0x172a027c4a30b06 0x149402780c90372 0x1b7433b84a30b0e))) (q (q (w 0x1ce4092404f841a 0x13c05fc52d0e62 0x1b7a027c6dd0cee 0x61c08b40c99002) (w 0x324261809f118a 0x1e9c2d5818d0b96 0x128c2be85850a86 0x1d7427c83ef0526)) (q (w 0x38c39c819a8193 0x2184064852d0e62 0xb3202ec4f900ba 0x217c23e40c981c6) (w 0x3562e586dd0d8e 0x136426f84430a75 0x3fc19f80490142 0x5942c384f71212)))) (q (q (q (w 0x128c2c285430176 0x4961e08840822f 0x59405d82d1022d 0x4942c384f71212) (w 0x45e25185850a86 0x35401482f50c91 0x182c43080ef02e6 0x45e0a9811681ab)) (q (w 0x1b8c3ba85ef01aa 0x14cc02e86e90d4a 0x3242e584a30b0a 0x3242e581b90dba) (w 0x13c34780bf0dba 0x182a027c6770dba 0x741068279121e 0x182a00ec1390046))) (q (q (w 0x9743bf81510ea2 0x1ba415584a10492 0x13c36085cb003a 0x18c48140238cee) (w 0xe5c3a285ab1042 0x1fbc0df86c700a6 0x1762018237034e 0x25c48183bb0761)) (q (w 0x13b438680a70b56 0x215c2f786e3038a 0x119403686c711ce 0x3fc19f86df00b2) (w 0x9e402e80c7002e 0x1dfc159825f04aa 0x1fac2f78023000e 0x100c35286e3041a)))))) (q (q (q (q (q (w 0x15f439d850709ee 0x7437485830aea 0x161c29286c10b96 0x1e33b804f0946) (w 0x19dc00387ff0d1d 0x1b0433b4007809e 0xcec3704017809e 0x1c00b81cd092a)) (q (w 0x1e24c804f0806 0x4a423283250831 0x762bb8094802f 0x1892011c0fb0b21) (w 0xaf40d6825707e2 0xbb41758367108e 0x1e0038696809f 0xb4202ec4c90a31))) (q (q (w 0x13dc2c0833d06c2 0x150c0a980bb0b0e 0x161c02c88a70b0a 0x1264343406382a6) (w 0x25e24a871c80db 0x29e1d383ab0b91 0x16e205fc3ab0245 0x97426a817d02c2)) (q (w 0x8a415d84a1094e 0xe9c2e18177070a 0x1da417840d58b9e 0x202408981150ec2) (w 0x47c2514125801a 0x126433a867d074e 0xcec247806d023f 0x446088800702e2)))) (q (q (q (w 0x596003848f00d9 0x5ac0a9846b0731 0xd9c23e813705ce 0x99a09bc5850a66) (w 0x32c36b85db02da 0x1f8405384a3091e 0x25a065c0070222 0x5ae003833b091e)) (q (w 0x5f602c886b0afd 0x5f4010874f0035 0x141c10687ef034e 0x13e42c382490d26) (w 0x1b2c38385cf0946 0x12840b580cb0076 0x1722010c1110fc2 0x4dc30440cb81aa))) (q (q (w 0x13540b080cb022e 0xe1411482bb0942 0xac2518021094e 0x32e08887e1014e) (w 0x29c25180eb0af9 0x1ac430840d58fc2 0x3ae23e82e70c92 0x18242f681730051)) (q (w 0xbc000402981d6 0x284308819f0f76 0x1924063805101fa 0x16423e82e70732) (w 0x161c28384f70452 0xbe22085850a66 0xafc1f1807d0261 0xd2c14f83a103a6))))) (q (q (q (q (w 0x1d440b987cf02c6 0x17b40b080ef0a56 0x45c014802f0c12 0x32c14980d50eea) (w 0x841c282290576 0x14cc2be85610056 0x1f8405384a30b0a 0x174a014c0070222)) (q (w 0x45c2ef402f892a 0xbc05f87750bd2 0xcec3a5838f024a 0xaec00387e10052) (w 0x841c281110452 0x8435886fc8053 0xec251857d0ac2 0x125442440218052))) (q (q (w 0x8424980068053 0xbe24786d68043 0x1dc415982830681 0xcf418b8537032e) (w 0x161c29280bb08da 0x128c2c2854306c2 0x126406f867c80a3 0x1f6251857d02ca)) (q (w 0x19f400c813b01e1 0x1c010801f0b82 0x6624c816500fa 0xf6426486150bf5) (w 0x28c1ac83830866 0x3f404d8147013e 0x161427b853301fe 0xb5c251848f0b0e)))) (q (q (q (w 0x6414383ad00b2 0xe3c173882b018e 0x1c24980070042 0x6424c86748033) (w 0x660108007003e 0x5241ac81fb0bf5 0x1c3407f809b0b66 0x161c2c284f70a66)) (q (w 0x46c1d680590946 0x170a03ec41d0bb6 0x843f087ff0596 0x29e00384930032) (w 0x124c00980a30bcd 0x10cc21784c907b2 0x3f404d814706b2 0x161427b853301fe))) (q (q (w 0xeb402c84a30b0e 0x31c1c2807d014e 0x123c1c782e71056 0x6420287e10452) (w 0x1b32009c021000e 0x7c24786d70c52 0x123c00986d704ba 0x124c0038021003e)) (q (w 0x6400987ff0d1a 0x4e0038021003e 0x20200cc0b50301 0x1a72010c01307de) (w 0x1ff203ec159091e 0x1c010807d091e 0x37c34a407d8026 0x914237409b82b2))))))) (q (q (q (q (q (q (w 0xfbc03e80810136 0x128c2be8013082a 0x1f60038493074e 0x6412885a70e25) (w 0x5342d985fb0432 0xfbc24787fd0d52 0x66209840d001e 0x6404dc48f0bb5)) (q (w 0x15f400980070042 0xe9c25185850a86 0xc0c054811e8033 0x17d203ec01900fa) (w 0xf0c47040a781be 0x15f403e80a68177 0x16142a180190176 0x4c1f783a70946))) (q (q (w 0x94404f82e080fb 0x17440cf86290442 0x16e42db86a90b32 0x840a380bb00fa) (w 0x10541f780070032 0x4c209840d001e 0x16142a1858709ca 0x5b200cc3a70946)) (q (w 0x3d40038081091e 0xef400b86108043 0x18c1b3847d084a 0x15d40aa80190042) (w 0x141c39d85330a86 0x161c2be85850b06 0x10541f784a30056 0x104c206800f065a)))) (q (q (q (w 0x124c1d383030026 0x6c2e14017800e 0x6e06f86fc8033 0x15f424780218e0e) (w 0xec00384930946 0x5e0098403002e 0x1b343d482d7079d 0x2d410b83830d1a)) (q (w 0x103400783e3002e 0x18e00380130826 0x2bc42e84990b81 0xf8c03185c90efa) (w 0x104c206800f000e 0x18e00680170026 0xe5417b84950d9d 0x2e40e9835b01c2))) (q (q (w 0x1f600b80070156 0xb7436687a907b5 0x3c003838305ae 0x5c0098413081a) (w 0x1b439c8096814f 0x1c00b802f091e 0x1a3409d86cc80db 0x10f204bc06d002e)) (q (w 0x147415a40ab833e 0x29c0d588ff064e 0xe5401483c300fa 0x1284229817101c6) (w 0x1b425380170806 0x3c04b821705ba 0x1c0098413081a 0x17c10381d28053))))) (q (q (q (q (w 0x17e16e835b111e 0x17c03680290c39 0x104c206800f012e 0x1f6a014c0070026) (w 0x25c10b802904ba 0x4c209840d001e 0x147a014c06d000e 0x18c19b85b7021e)) (q (w 0x26c2e1825d091e 0x19d2014c0070052 0x18e00b84990192 0x17c31484950e15) (w 0x4c209840d001e 0x12542fb407d800e 0x85c02f807d04ca 0x104c206800f00c6))) (q (q (w 0xa403680070026 0x144c08985b68053 0x17043a9878d0692 0x26c24a84990ba6) (w 0xa42e480130826 0x180a014c007002e 0x9601285e7029a 0x17e43181590d19)) (q (w 0x9402f82170031 0x41c039832a8033 0xc4c17b838d011e 0x85c322806706ee) (w 0x1054003806305ba 0x4c209840d001e 0xdec1ca4025828e 0xddc09287690082)))) (q (q (q (w 0x53416e85990b6e 0x942dc85c902ae 0x100c00380290032 0x104c206800f082a) (w 0x1c24980170026 0x218c08b802e8033 0x2fc00b86d10d42 0x4c00384030032)) (q (w 0x11c3a98314804b 0x27c19f81a1018e 0x10a41dd83590706 0x128c2c28543084e) (w 0x100c05f83ef0942 0x3c01282dd0032 0x1c0098413081a 0x2bc1bb831a804b))) (q (q (w 0xb741f181250efa 0x54c43185df0b3a 0x3c20a815f02d2 0xa60068413081a) (w 0x6401480250371 0x5e0098007002e 0xec251801b0af9 0x5c003848f0e0e)) (q (w 0x1c24980130806 0xed200bc6eb0027 0x6e18880198c02 0x643e940258dce) (w 0x1afc03d4019804a 0xbe2628403085a 0xee1b98379001d 0x1152017c02f0f49)))))) (q (q (q (q (q (w 0x31412084a50212 0x1b8437581c7098e 0x643ee80c50916 0x117a031c75700bf) (w 0x19e36a85b111da 0x8e40e9803d0731 0x105414c80e702e6 0x12040f38102807b)) (q (w 0x157423480f710d2 0x13d427b873b0aea 0x1b6232836709e2 0x16f412880ad0b61) (w 0x1c44232819f0c52 0x402001c03d0006 0xfe427b8317121a 0x14443ca8535019a))) (q (q (w 0x54c1b3805908fa 0x16040368710807b 0x1af43908399018e 0xb4388406d82a6) (w 0x141c272873b005b 0x15742a980a50142 0xfbc21482f90976 0x54c01e82e700da)) (q (w 0x1c841b380030c2e 0x1df201ec6e70d7a 0x13c401480c70f86 0x37c1c783950b8e) (w 0x49440481150e22 0x1cac373803d0daa 0x21e42d84029801a 0x67c0e985bd0232)))) (q (q (q (w 0x1c443b482dd08ca 0x22b409281150b8e 0xa443f84231012 0xf0400c869b0776) (w 0x1b9c1e185f9077a 0x18c396800d0e56 0xa602f87050bb2 0xf619185a30d09)) (q (w 0x10b400280c30281 0x7c41587ff0b2e 0x132420183bb0dce 0x1601480190d36) (w 0x10c2031c6290e21 0x100c26480050316 0x6434d83bb0e5a 0xeec01740058052))) (q (q (w 0xee2002c029000a 0x85c46d833b050a 0x94438d862b06b6 0x1c443428629093a) (w 0x2a405a81830776 0xfb41e185f90dce 0x6434d80050e0a 0xbcc0a2872c8053)) (q (w 0x14373801f0172 0xbe01480190d36 0x1c442cf819f0ad1 0xbc1c182d700db) (w 0x1cac1dd82650dce 0x6434d80050016 0x944036402f8052 0x7c21b862b05ae))))) (q (q (q (q (w 0x1cac0c883bb016a 0xa401785f90016 0x1b9c00280190d36 0x1e62002c0050182) (w 0x2e36a887f06ce 0x6612b82630a15 0x1b5443f80590f45 0x1c4422583108053)) (q (w 0x4d4104402f8bf2 0x1e442e288fb043e 0x95c10d85070e76 0x2942ae85530aaa) (w 0xa435785170f32 0xd9c02c887f0e42 0x864097406d8daa 0x3409f808b0106))) (q (q (w 0x1cec016858080e7 0x154c27b850709ca 0x1abc05280a10aba 0x1af439080050052) (w 0x49c16140058daa 0x3bc0a1808d048e 0xf8c10c81630106 0x16c414c84150006)) (q (w 0x51c0a981690c2e 0x1cb4247872b000a 0x1c142ec86d506ce 0x3ca001c00d005e) (w 0x1da416e83770636 0x44c007841504da 0x4544048395071e 0x1a2c2d8872d024a)))) (q (q (q (w 0x67c247872b08ca 0x176401780030e22 0x1a6c373800d0e0a 0x3e2001c6e70036) (w 0x1c42002c2650146 0x524002401b8d56 0xffc30b80c70bf2 0x100c264855f1056)) (q (w 0x16401e872b0e5a 0x1b9c00185d90daa 0x340bd40058d36 0xb600680988053) (w 0x232017c00d016d 0x343b0407b801a 0x3600681f080fb 0xc002801f0dcd))) (q (q (w 0xe3ab872b076a 0x1cac2fc844b0e21 0xe4c34240058eae 0x1a6c00180050152) (w 0x6c315408d804a 0x1cac39688bf0432 0x60c046848f016a 0x1b9c34d8003000a)) (q (w 0x86c0de401b804a 0x171c10b86e6811f 0x14396806b1106 0x23400d82f50006) (w 0x1c2400f86ea8007 0xe02f80028037 0xfb202fc1cf0e39 0xc31f406b80c6)))))))) (q (q (q (q (q (q (q (w 0xa4c48880ac811b 0x1a2c10d836c812f 0x88c30b80970b62 0x1b5439686f706ce) (w 0xeec2ec80030516 0x9942fc84a904a2 0xba41ae852e8133 0x1640ff83c50ed6)) (q (w 0x3640c582c7065a 0x17e404c87050992 0x1ac12882650952 0x1c8435e808d0526) (w 0xa2c36a869b0dee 0x1c6c1f685d90006 0x86c47d40998e5a 0x16427b850701fa))) (q (q (w 0x120c23884b68137 0x185c068809b0af2 0x12a416381ff1006 0x234149806b04a2) (w 0x1c142fc84c90316 0x1bdc04c83bd077e 0xc14586d50d36 0x1b9c39683ed0bb2)) (q (w 0x3fc28180008133 0x862000c0590096 0x561498097002a 0x542d8816900d9) (w 0x1bdc38283f70c2e 0xfbc2ec80030e5a 0x17413285f904a2 0x1cb438d83ef00c6)))) (q (q (q (w 0x3f4027808e802b 0x16423e8389043e 0x141c39d87910aea 0x154c2aa855709ee) (w 0x1c141b384250aba 0xa2c36a86f70e42 0x98c11485d90006 0x68c388404b80c6)) (q (w 0x13e36a80030516 0x86c17084db0001 0x13c04f80a50142 0x62c401861701a2) (w 0x17e402584c901b2 0x54031825104ca 0xa2c36a86f70d7a 0x8a438d85d90006))) (q (q (w 0x234373872d0526 0x604c83ed0d36 0x2e1e1815f0015 0x20c03d83390125) (w 0xa4c03f80410632 0x8a00ac34b02e6 0x14d429884f70aae 0x542d880e502d2)) (q (w 0x110414587210d7a 0x185c1f786d505d6 0xc37b870507ee 0x2e132800a8047) (w 0xbac1458547052d 0x12e37b87050daa 0x13e2d8816900cd 0x1dc0e98835059d))))) (q (q (q (q (w 0x105c38c80730082 0xd2c0258015018e 0x61c220872d0f9e 0x1bdc1758705009e) (w 0x1764001828b0daa 0x5435a8616802b 0x1c1400585f90046 0x1cb42ec80030dee)) (q (w 0x17434d400b8daa 0x1cb41f680010016 0x1c4200ac08d0d36 0x3742a285610d62) (w 0x541f7840b0c2e 0xc1f685d90016 0x1a6c396808d0002 0xd7c3d840018dce))) (q (q (w 0x6ec26b400b868a 0x142418b856b01f6 0x1af41e08421083e 0x1c44232839f0e42) (w 0xc37b83f507e2 0x1e7c27b80fa802b 0x57c121873d0b2a 0xe7c39086bd04ca)) (q (w 0x1c2011c0030dee 0x16c4025c1b3008a 0x67c314868b04a2 0x185c00a80230bf2) (w 0x1cb42ec83f107ee 0x43888465011a 0x1bdc38d88250e56 0x11405640158006)))) (q (q (q (w 0x18a434582510b62 0x119404685d9033e 0x17e41dd80010e22 0x1c6c412872b0786) (w 0x702011c0030dee 0xbbc3af80490406 0x24343cf400b8016 0x1cd426584e70092)) (q (w 0x185c06881530016 0x1af41de83c10046 0x17641cf83030e42 0x95c0cf801508ca) (w 0x4388862904c6 0xc37b88250e56 0x18ec02586168017 0x1a2c2fc85530b62))) (q (q (w 0x944005844b0bd6 0x1c44232819f0c52 0x1cac000872d0bb2 0x1bdc046871b104a) (w 0x16c2005c6e70006 0x64c388809f019e 0x42ec80d303de 0x1cb400587050992)) (q (w 0x1bda000c6e70d36 0x600080030936 0x2005c2610511 0x63ac872b076a) (w 0x1c4200ac2eb0f29 0x18fa011c5b10112 0xc34d8001047e 0x17e40c18022808b)))))) (q (q (q (q (q (w 0x1a6c03583ed04ca 0xba011c6d50002 0xa7c01c808b112a 0xa64161802900f6) (w 0xfdc30b80230306 0x1141f780030dee 0x1cb41f682650bf2 0x434d806b04a2)) (q (w 0xa600180548047 0x35c0c180db0039 0x7b4043401d8526 0x54226855d013a) (w 0x185c0ab81890166 0x107427d8057003a 0x5636a83670dee 0xc7c01f88950bc1))) (q (q (w 0x542d88215001a 0xa434283cb03fe 0x94400180450046 0x60c13182570e5a) (w 0x1ac1f682650bf2 0x252006c0010d36 0x8fc06b82930f12 0x60c39680290d0a)) (q (w 0x41f682650bf2 0x94006806b0d36 0x5626480d2801b 0x10c421a83350f5d) (w 0x8e1bc8732803b 0xa610787850e21 0x10da011c3d50045 0x762fc83d9003a)))) (q (q (q (w 0x9942d880570051 0x34382803d0e56 0x111c01d40298daa 0x64401182c50f5e) (w 0x8c014801c8047 0x1c1426480010322 0x7639686e7001a 0x7600e80250d35)) (q (w 0x1d43e680310109 0x4cc09583a903ba 0x961da869a8047 0x34c13b81790601) (w 0x1cca014c1850992 0xa43d7837507ba 0x6141f6827f004a 0x400e8303000a))) (q (q (w 0x6396800d0e0a 0x2001c0030421 0x126c0d440058916 0x600280010006) (w 0xe2f5821b0961 0xf1a002c3a70245 0x240405183af0686 0xac2bf80810d5e)) (q (w 0x11f402c85430606 0x425185850a66 0xd3446f872e801b 0x14251857d0ac2) (w 0x28c05e401d8002 0x188c00040258002 0x13412982188053 0x1c1f783f1070e))))) (q (q (q (q (w 0x5542c384f70056 0x1eac18185830aea 0x128c2c2853300b2 0x24441d0402b8002) (w 0xac47083bb0706 0x1be40b68029054a 0x3402f854b091e 0x9400e8013000e)) (q (w 0x160c2ba81550a86 0x16436282d70606 0x1425185850a66 0x125c377400d8002) (w 0x74009800d01be 0x400284a30afa 0x960098484801b 0x3600084950019))) (q (q (w 0x128c2be84cd0041 0x160008005001a 0x1400e80130069 0x2430540058002) (w 0x123c09c40098bde 0x574004400d800a 0x8340be816702a2 0x41d684a30b0e)) (q (w 0x1cbc002800d091e 0x15f406f8714800b 0x1400083ad0946 0xf9c0128000800b) (w 0x1c251857d0ac2 0x40028013075a 0xe39d8002800b 0x1600084970009)))) (q (q (q (w 0x262e680130bb9 0x424b80050002 0x1e00386ea800b 0x4c344400d8002) (w 0x4c37c401d8cf2 0x4c30d40218e5e 0x4c34840258c1a 0x4c38440298d3e)) (q (w 0x1bcc00987268057 0xc6074831e805f 0xd638a80130ddd 0x2a008c0110df5) (w 0x4c36c400b8696 0x400988de8073 0x41c2803d8042 0xfc412831c807f))) (q (q (w 0x126029815a808b 0xfc02284970df1 0x6c36c403f8002 0x1d040a5401b8026) (w 0xe43644045829e 0x17f400985f08073 0x13240bf80448097 0x6c00386ed0df6)) (q (w 0xfa400740458072 0x1361ec844f08f2 0x11601480450049 0x9bc30681750099) (w 0xe4003809f003e 0x1faa026c001000a 0x97410685f10662 0x11400d80070016))))))) (q (q (q (q (q (w 0x9420e80390022 0xd4c01a400b8002 0xfc026800b0002 0x4ec01a400b800a) (w 0x112c01a40458002 0x540c585f1009b 0x6c00380450052 0x1401c803f0022)) (q (w 0x244a008c41d0002 0x1242d6401b84ba 0x540c581930be2 0xa4003801f0df6) (w 0x161c29284f70036 0xfc00580110946 0x2e00080050072 0xc052833305b1))) (q (q (w 0x11941a9843f0032 0x141c314819f0252 0x15d42be85610b0e 0xd400084a30b06) (w 0x2c05f8001005e 0x125c01f8001000a 0x125c00080090002 0x1bc05840038002)) (q (w 0x4009861e800b 0x2e01580008013 0xedc46d83d700f9 0x463f0841b0a9a) (w 0x8a43e780410329 0x5620780331176 0x4401c83a700a1 0xe5424788bb0042)))) (q (q (q (w 0xc07180f502ee 0x940ac82290576 0x40098709070a 0x4600080130dd6) (w 0xf8200cc0b50dd5 0x38c0008013095a 0x4400dc6eb0006 0x32008c0010026)) (q (w 0x3d40b78107002a 0xa4008800301c6 0x360048001070a 0xe14247804d0041) (w 0x3402586eb0002 0x3600083850026 0x4600080130031 0x4009801b0019))) (q (q (w 0x8c034400d8012 0x22ec01381b71196 0xf6421b848f0066 0xc0c28107003e) (w 0x38c00080130dd6 0x1014001800d0012 0x200ac00d0012 0x4400a4017802e)) (q (w 0x167c01a40118006 0x96c105851f0ece 0x5600083850096 0x169c0d384ff0f91) (w 0x4741268035046e 0x16c03081d307ae 0x41c28107008e 0xc0c780e30ada))))) (q (q (q (q (w 0x1a2400a85b50036 0xe14025825b0932 0xe1401e80010026 0x46008800d0002) (w 0x101400084990039 0x1a7c00683850022 0xb02006c0010026 0x1164021800300ca)) (q (w 0x3411f82290242 0x2400b800301c6 0xb940db810a8023 0x22ec39b854d07c2) (w 0x38c11f87e10242 0x4c001841d0dd6 0x24008800d0002 0x1e4048400b8016))) (q (q (w 0xbec10a81a5001e 0x1fec01b8031046a 0x14fc03481d30076 0x6442b68577021a) (w 0x3411f80110016 0x1f7c001800901c6 0x340018009047e 0x2e00086230013)) (q (w 0xca2006c009095d 0x2d40c1823f03c2 0x241f9800c801f 0x7fc1dd80ec8023) (w 0x41414d80050162 0x134406b829305a6 0x3425384a1005a 0x128c0c1823f016a)))) (q (q (q (w 0x1b241b380010c9a 0x24096800b001e 0x21a437740058006 0x15d400285ad041e) (w 0x1b2425183670b06 0x44348800f0c9a 0x17c4006800b0002 0x1b6c0018009025a)) (q (w 0x97405540058012 0x3421b82d70dde 0x107409e86910be2 0x24001800b000a) (w 0x1bba001c0090db6 0xc13280090c52 0x60008497001a 0x43f240038926))) (w 0x400386e68003 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h42 h52 h56 h59 h63 h64 h108 h114 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735402 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u20 Z1187 20),Z2413,Z3964⟩,⟨Z334,Z1559,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4059⟩,⟨(R Z591 u28 28),Z1814,Z3510,Z4135⟩,⟨Z814,(R u122 Z2160 122),Z3861,Z814⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2439,Z3986⟩,⟨Z462,Z1596,Z3052,Z4079⟩,⟨Z671,(R u101 Z1894 101),Z3616,Z4156⟩,⟨(R u20 Z899 20),Z2231,Z3901,(R u20 Z899 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1427,Z2594,Z4004⟩,⟨Z504,Z1647,Z3293,Z4099⟩,⟨Z773,(R u37 Z1961 37),Z3670,Z773⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2343,Z3924,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨Z178,Z1516,(R u101 (R u85 Z2742 85) 101),(R Z4042 u114 114)⟩,⟨Z547,Z1753,Z3328,(R Z4117 u42 42)⟩,⟨Z791,Z2022,Z3776,Z791⟩,⟨(R u85 Z1108 85),Z2372,Z3942,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 (R u20 Z1195 20) 56),Z2417,Z3969⟩,⟨Z379,Z1580,(R u122 (R u121 Z2973 121) 122),(R Z4064 u63 63)⟩,⟨(R Z614 u108 108),(R Z1843 u52 52),Z3517,(R Z4140 u63 63)⟩,⟨Z818,(R u59 Z2190 59),Z3866,Z818⟩⟩,⟨⟨(R u65 Z70 65),Z1341,(R Z2460 u64 64),Z3992⟩,⟨Z486,Z1600,Z3178,Z4083⟩,⟨Z718,(R u101 Z1901 101),Z3632,(R Z4161 u63 63)⟩,⟨(R u20 Z941 20),Z2241,Z3906,(R u20 Z941 20)⟩⟩,⟨⟨(R u20 Z149 20),(R Z1446 u84 84),(R (R Z2641 u113 113) u123 123),Z4013⟩,⟨Z513,Z1657,Z3300,Z4104⟩,⟨Z778,(R u101 Z1986 101),Z3735,Z778⟩,⟨(R u85 Z1061 85),Z2356,Z3928,(R u85 Z1061 85)⟩⟩,⟨⟨(R Z190 u84 84),Z1530,(R u56 Z2768 56),Z4047⟩,⟨Z554,Z1770,Z3397,(R Z4122 u42 42)⟩,⟨Z795,Z2029,Z3783,Z795⟩,⟨(R u21 Z1142 21),Z2376,Z3947,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1202 56),Z2424,(R Z3973 u114 114)⟩,⟨Z403,Z1585,(R u122 (R u121 Z2979 121) 122),Z4069⟩,⟨Z645,(R Z1865 u108 108),Z3564,(R Z4145 u114 114)⟩,⟨Z822,(R (R Z2218 u105 105) u108 108),Z3876,Z822⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1389 u89 89) u123 123),(R Z2484 u108 108),(R Z3996 u42 42)⟩,⟨Z496,(R (R Z1629 u28 28) u64 64),(R (R Z3184 u58 58) u64 64),(R Z4087 u114 114)⟩,⟨Z722,(R u37 Z1907 37),Z3656,Z722⟩,⟨Z982,(R (R Z2299 u41 41) u61 61),Z3915,Z982⟩⟩,⟨⟨Z156,Z1500,Z2681,Z4034⟩,⟨Z519,(R u37 (R u1 Z1672 1) 37),(R Z3311 u120 120),Z4108⟩,⟨Z783,(R u101 Z1996 101),Z3758,Z783⟩,⟨(R u85 Z1068 85),Z2362,(R Z3932 u114 114),(R u85 Z1068 85)⟩⟩,⟨⟨Z285,Z1541,Z2806,Z4051⟩,⟨Z558,Z1796,Z3433,Z4126⟩,⟨Z805,Z2044,Z3827,Z805⟩,⟨(R u85 Z1158 85),Z2383,Z3951,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,Z2430,Z3979⟩,⟨(R u65 Z434 65),Z1589,(R u59 (R u57 Z3003 57) 59),Z4074⟩,⟨Z651,(R u101 Z1889 101),Z3579,Z4149⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2222 u105 105) u123 123),Z3895,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1421,(R (R (R Z2562 u49 49) u52 52) u58 58),Z4000⟩,⟨Z500,Z1636,(R (R Z3260 u123 123) u125 125),Z4092⟩,⟨Z757,(R u101 Z1934 101),Z3663,Z757⟩,⟨(R u20 Z1001 20),(R (R Z2325 u105 105) u125 125),Z3919,(R u20 Z1001 20)⟩⟩,⟨⟨(R u20 Z161 20),Z1511,Z2700,Z4038⟩,⟨Z542,(R Z1734 u42 42),Z3321,(R Z4113 u63 63)⟩,⟨Z787,Z2011,Z3762,Z787⟩,⟨(R u21 Z1077 21),Z2368,Z3937,(R u21 Z1077 21)⟩⟩,⟨⟨Z289,Z1553,Z2852,Z4055⟩,⟨(R Z586 u28 28),Z1801,Z3500,Z4131⟩,⟨Z809,Z2052,Z3832,Z809⟩,⟨(R u85 Z1168 85),Z2391,Z3958,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 (R u20 Z1189 20) 56),Z2414,Z3966⟩,⟨Z335,Z1561,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4060⟩,⟨Z593,Z1818,Z3512,Z4136⟩,⟨Z815,(R (R Z2165 u105 105) u108 108),Z3862,Z815⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1314 u28 28) u58 58),Z2446,Z3987⟩,⟨Z471,Z1597,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z4080⟩,⟨Z688,(R u101 Z1895 101),Z3617,Z4157⟩,⟨Z903,Z2232,Z3903,Z903⟩⟩,⟨⟨(R u65 Z130 65),Z1430,Z2626,Z4008⟩,⟨Z506,Z1653,Z3294,(R Z4101 u63 63)⟩,⟨Z774,(R u37 Z1969 37),Z3716,Z774⟩,⟨(R u21 Z1050 21),Z2345,Z3925,(R u21 Z1050 21)⟩⟩,⟨⟨Z180,Z1518,Z2753,Z4043⟩,⟨Z548,Z1756,Z3331,(R Z4118 u42 42)⟩,⟨Z792,(R u56 Z2023 56),Z3778,Z792⟩,⟨(R u85 Z1112 85),Z2373,Z3944,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u20 Z1199 20),Z2418,(R Z3970 u42 42)⟩,⟨Z382,Z1582,(R u122 (R u121 Z2975 121) 122),Z4066⟩,⟨(R Z615 u108 108),(R Z1844 u52 52),Z3521,(R Z4141 u114 114)⟩,⟨Z819,(R Z2192 u41 41),Z3868,Z819⟩⟩,⟨⟨Z87,(R (R Z1362 u25 25) u28 28),(R Z2461 u64 64),Z3993⟩,⟨Z489,Z1606,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4084⟩,⟨Z719,(R u101 (R Z1904 u69 69) 101),Z3635,Z4165⟩,⟨(R u20 Z944 20),Z2242,(R Z3907 u42 42),(R u20 Z944 20)⟩⟩,⟨⟨Z150,(R u85 Z1481 85),(R (R Z2642 u113 113) u123 123),Z4014⟩,⟨Z516,Z1658,Z3303,Z4105⟩,⟨Z780,(R u101 Z1987 101),Z3742,Z780⟩,⟨(R u85 Z1062 85),Z2358,(R Z3929 u42 42),(R u85 Z1062 85)⟩⟩,⟨⟨(R Z192 u84 84),Z1532,Z2770,Z4048⟩,⟨Z555,Z1773,Z3399,(R (R Z4123 u42 42) u63 63)⟩,⟨Z796,(R u56 Z2030 56),Z3820,Z796⟩,⟨(R u21 Z1144 21),Z2379,Z3948,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1216,Z2425,Z3974⟩,⟨Z404,Z1586,(R u122 (R u121 Z2982 121) 122),Z4070⟩,⟨Z647,(R Z1866 u108 108),Z3566,(R Z4146 u114 114)⟩,⟨Z823,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3877,Z823⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1390 u89 89) u123 123),(R Z2486 u108 108),Z3997⟩,⟨Z497,(R (R Z1631 u28 28) u64 64),(R Z3208 u125 125),(R Z4088 u114 114)⟩,⟨Z723,(R u37 Z1910 37),Z3658,Z723⟩,⟨(R Z983 u84 84),(R u101 Z2304 101),Z3916,(R Z983 u84 84)⟩⟩,⟨⟨(R u20 Z158 20),Z1501,(R (R (R Z2695 u84 84) u114 114) u120 120),Z4035⟩,⟨Z520,(R u101 (R u65 Z1692 65) 101),(R Z3312 u120 120),Z4109⟩,⟨Z784,(R u101 Z1998 101),Z3759,Z784⟩,⟨(R u85 Z1069 85),Z2365,Z3933,(R u85 Z1069 85)⟩⟩,⟨⟨Z286,Z1542,(R Z2832 u63 63),Z4052⟩,⟨Z559,Z1797,Z3434,Z4127⟩,⟨Z806,Z2046,Z3828,Z806⟩,⟨(R u85 Z1159 85),Z2386,Z3952,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1305,Z2432,(R Z3980 u63 63)⟩,⟨(R u65 Z443 65),Z1591,(R u59 (R u57 Z3013 57) 59),Z4076⟩,⟨(R Z665 u69 69),(R u101 Z1890 101),Z3612,Z4151⟩,⟨(R u85 (R u65 Z862 65) 85),Z2228,Z3896,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1423,(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z4001 u114 114)⟩,⟨Z501,Z1639,(R Z3261 u125 125),Z4094⟩,⟨Z763,(R u101 Z1938 101),Z3665,Z763⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2329,Z3920,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨Z172,Z1512,(R u37 (R u21 Z2710 21) 37),(R Z4039 u42 42)⟩,⟨Z544,(R Z1737 u42 42),Z3322,(R Z4114 u42 42)⟩,⟨Z788,Z2016,Z3763,Z788⟩,⟨(R u21 Z1078 21),Z2369,Z3938,(R u21 Z1078 21)⟩⟩,⟨⟨Z290,Z1554,(R Z2855 u120 120),Z4056⟩,⟨(R Z588 u28 28),Z1808,Z3501,(R Z4132 u63 63)⟩,⟨Z811,Z2055,Z3854,Z811⟩,⟨(R u85 Z1170 85),Z2409,Z3959,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1191 56),Z2415,Z3967⟩,⟨(R Z352 u69 69),(R Z1576 u63 63),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4062⟩,⟨Z612,(R Z1839 u52 52),Z3514,Z4138⟩,⟨Z816,Z2170,Z3863,Z816⟩⟩,⟨⟨(R u65 Z67 65),Z1325,(R Z2456 u64 64),Z3988⟩,⟨Z473,Z1598,(R (R Z3103 u108 108) u123 123),(R Z4081 u42 42)⟩,⟨Z700,(R u101 Z1896 101),Z3619,Z4159⟩,⟨(R (R Z932 u84 84) u114 114),Z2233,Z3904,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨Z139,Z1439,Z2627,Z4011⟩,⟨Z510,Z1655,Z3296,(R Z4102 u63 63)⟩,⟨Z775,(R u37 Z1970 37),Z3718,Z775⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2351 u42 42),Z3926,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z182,Z1519,(R u56 Z2764 56),Z4044⟩,⟨Z550,(R Z1761 u114 114),Z3339,(R Z4119 u42 42)⟩,⟨Z793,(R u56 Z2025 56),Z3780,Z793⟩,⟨(R u21 Z1130 21),Z2374,Z3945,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 (R u20 Z1200 20) 56),Z2420,Z3971⟩,⟨Z400,Z1583,(R u122 (R u121 Z2976 121) 122),Z4067⟩,⟨(R Z616 u108 108),Z1845,Z3524,(R Z4142 u114 114)⟩,⟨Z820,Z2214,Z3874,Z820⟩⟩,⟨⟨(R u1 Z102 1),Z1373,(R Z2482 u108 108),Z3994⟩,⟨Z491,Z1609,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4085⟩,⟨Z720,Z1905,Z3645,(R Z4166 u63 63)⟩,⟨Z962,Z2243,Z3908,Z962⟩⟩,⟨⟨(R u20 Z151 20),(R u85 Z1487 85),(R (R Z2644 u113 113) u123 123),(R Z4015 u63 63)⟩,⟨Z517,Z1659,Z3306,(R Z4106 u114 114)⟩,⟨Z781,(R u101 Z1988 101),Z3746,Z781⟩,⟨(R u85 Z1065 85),Z2359,Z3930,(R u85 Z1065 85)⟩⟩,⟨⟨(R Z193 u84 84),Z1538,Z2771,(R Z4049 u63 63)⟩,⟨Z556,Z1774,Z3412,Z4124⟩,⟨Z797,(R u56 Z2031 56),Z3823,Z797⟩,⟨(R u21 Z1145 21),Z2380,Z3949,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1222,Z2427,Z3976⟩,⟨Z405,Z1587,(R u59 (R u57 Z3001 57) 59),(R Z4071 u114 114)⟩,⟨Z648,(R Z1870 u108 108),Z3568,(R (R Z4147 u63 63) u114 114)⟩,⟨Z824,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3879,Z824⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1391 u89 89) u123 123),(R Z2487 u108 108),Z3998⟩,⟨Z498,(R (R Z1632 u28 28) u64 64),(R (R Z3258 u123 123) u125 125),Z4089⟩,⟨Z724,(R u101 Z1932 101),Z3660,Z724⟩,⟨(R Z985 u84 84),(R u101 Z2311 101),(R Z3917 u63 63),(R Z985 u84 84)⟩⟩,⟨⟨Z159,Z1504,(R (R (R Z2696 u84 84) u114 114) u120 120),Z4036⟩,⟨Z521,(R u101 (R u65 Z1698 65) 101),(R Z3316 u120 120),Z4111⟩,⟨Z785,(R u101 Z2000 101),Z3760,Z785⟩,⟨(R u85 Z1073 85),Z2366,Z3934,(R u85 Z1073 85)⟩⟩,⟨⟨Z287,Z1543,Z2849,Z4053⟩,⟨Z565,Z1799,Z3436,Z4128⟩,⟨Z807,Z2048,Z3829,Z807⟩,⟨(R u85 Z1166 85),Z2387,(R Z3953 u114 114),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2435,Z3984⟩,⟨(R (R Z455 u89 89) u105 105),Z1592,(R u59 (R u57 Z3014 57) 59),Z4077⟩,⟨(R Z668 u69 69),(R u101 Z1891 101),Z3613,Z4152⟩,⟨(R u85 (R u65 Z868 65) 85),Z2229,Z3897,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1424,(R (R (R Z2565 u49 49) u52 52) u58 58),(R Z4002 u114 114)⟩,⟨Z502,Z1642,(R (R Z3263 u123 123) u125 125),Z4097⟩,⟨Z764,(R u101 Z1941 101),Z3666,Z764⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2332,Z3921,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨Z174,Z1513,(R u37 (R u21 Z2716 21) 37),Z4040⟩,⟨Z545,Z1749,Z3325,(R Z4115 u42 42)⟩,⟨Z789,(R u56 Z2017 56),Z3764,Z789⟩,⟨(R u85 Z1104 85),Z2370,(R Z3939 u63 63),(R u85 Z1104 85)⟩⟩,⟨⟨Z291,Z1556,(R Z2856 u120 120),(R Z4057 u114 114)⟩,⟨(R Z589 u28 28),Z1811,Z3506,(R Z4133 u114 114)⟩,⟨Z812,(R Z2058 u120 120),Z3859,Z812⟩,⟨(R u85 Z1171 85),Z2411,(R Z3960 u63 63),(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u20 Z1193 20),Z2416,Z3968⟩,⟨Z378,(R Z1578 u63 63),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4063⟩,⟨(R Z613 u108 108),(R Z1842 u52 52),Z3515,Z4139⟩,⟨Z817,Z2188,Z3864,Z817⟩⟩,⟨⟨(R u65 Z68 65),(R Z1335 u89 89),(R Z2458 u64 64),Z3991⟩,⟨(R Z484 u42 42),Z1599,Z3158,(R Z4082 u42 42)⟩,⟨Z707,(R u101 Z1898 101),Z3620,(R Z4160 u63 63)⟩,⟨Z936,Z2240,Z3905,Z936⟩⟩,⟨⟨Z141,(R Z1444 u84 84),Z2639,Z4012⟩,⟨Z512,Z1656,Z3297,(R Z4103 u42 42)⟩,⟨Z777,(R u101 Z1985 101),Z3721,Z777⟩,⟨(R u85 Z1060 85),(R Z2354 u42 42),Z3927,(R u85 Z1060 85)⟩⟩,⟨⟨Z185,Z1529,(R u56 Z2767 56),Z4045⟩,⟨Z551,Z1765,Z3341,(R Z4121 u42 42)⟩,⟨Z794,(R u56 Z2028 56),Z3782,Z794⟩,⟨(R u21 Z1133 21),Z2375,Z3946,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 (R u20 Z1201 20) 56),Z2421,Z3972⟩,⟨Z401,Z1584,(R u122 (R u121 Z2978 121) 122),(R Z4068 u42 42)⟩,⟨(R Z617 u108 108),Z1848,Z3525,(R Z4143 u114 114)⟩,⟨Z821,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3875,Z821⟩⟩,⟨⟨(R u1 Z104 1),(R Z1388 u89 89),(R Z2483 u108 108),(R Z3995 u42 42)⟩,⟨Z492,(R (R Z1628 u28 28) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4086⟩,⟨Z721,(R u37 Z1906 37),Z3654,(R Z4167 u63 63)⟩,⟨Z980,(R u37 Z2278 37),Z3909,Z980⟩⟩,⟨⟨(R u20 Z155 20),(R (R Z1496 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),(R Z4016 u63 63)⟩,⟨Z518,(R u37 (R u1 Z1666 1) 37),Z3309,Z4107⟩,⟨Z782,(R u101 Z1995 101),Z3756,Z782⟩,⟨(R u85 Z1066 85),Z2361,Z3931,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,Z1540,(R (R Z2802 u114 114) u120 120),Z4050⟩,⟨Z557,Z1788,Z3432,(R Z4125 u114 114)⟩,⟨Z804,Z2042,Z3825,Z804⟩,⟨(R u85 Z1156 85),Z2382,(R Z3950 u42 42),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1231 u84 84) u120 120),Z2428,Z3978⟩,⟨(R u1 Z411 1),Z1588,(R u59 (R u57 Z3002 57) 59),Z4073⟩,⟨Z650,(R u37 (R Z1888 u5 5) 37),Z3570,Z4148⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2221 u108 108) u123 123),Z3881,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1393 u89 89) u123 123),Z2560,Z3999⟩,⟨Z499,Z1634,(R (R Z3259 u123 123) u125 125),Z4090⟩,⟨Z751,(R u101 Z1933 101),Z3661,Z751⟩,⟨(R u20 Z995 20),(R u101 Z2317 101),Z3918,(R u20 Z995 20)⟩⟩,⟨⟨(R u20 Z160 20),Z1507,(R (R (R Z2699 u84 84) u114 114) u120 120),Z4037⟩,⟨Z541,Z1712,Z3319,Z4112⟩,⟨Z786,Z2009,Z3761,Z786⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2367,Z3935,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z288,Z1548,Z2850,(R Z4054 u42 42)⟩,⟨Z576,Z1800,Z3439,Z4130⟩,⟨Z808,Z2050,Z3830,Z808⟩,⟨(R u85 Z1167 85),Z2389,Z3954,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2437,Z3985⟩,⟨Z459,Z1595,(R u59 (R u57 Z3015 57) 59),(R Z4078 u63 63)⟩,⟨(R Z670 u69 69),(R u101 Z1892 101),Z3615,(R Z4153 u63 63)⟩,⟨(R u20 Z898 20),Z2230,Z3899,(R u20 Z898 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1426,(R (R Z2567 u52 52) u58 58),Z4003⟩,⟨Z503,Z1645,Z3291,Z4098⟩,⟨Z771,(R u37 Z1959 37),Z3668,Z771⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2339,Z3923,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨Z176,Z1515,(R u101 (R u85 Z2736 85) 101),Z4041⟩,⟨Z546,Z1751,Z3327,(R (R Z4116 u42 42) u114 114)⟩,⟨Z790,(R u56 Z2019 56),Z3775,Z790⟩,⟨(R u85 Z1107 85),Z2371,Z3940,(R u85 Z1107 85)⟩⟩,⟨⟨Z331,Z1558,(R u56 Z2875 56),Z4058⟩,⟨(R Z590 u28 28),Z1813,Z3509,Z4134⟩,⟨Z813,(R Z2060 u120 120),Z3860,Z813⟩,⟨Z1182,Z2412,Z3962,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
