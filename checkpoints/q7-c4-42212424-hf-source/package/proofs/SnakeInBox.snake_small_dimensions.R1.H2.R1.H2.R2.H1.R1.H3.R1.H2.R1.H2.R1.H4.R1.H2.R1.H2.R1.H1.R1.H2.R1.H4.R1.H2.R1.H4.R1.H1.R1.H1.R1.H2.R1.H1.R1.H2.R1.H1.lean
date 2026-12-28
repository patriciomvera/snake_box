import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2743184 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 483375) (lf 14832738501) (lf 17248936127)) (node (lf 96217938927759) (lf 3959873587) (lf 16711753881) (lf 3293535)) (node (lf 100615582834823) (lf 1548349) (lf 9445746397716005126304) (lf 1638472)) (node (lf 35736342749201) (lf 35738356260897) (lf 2056439) (lf 35736342749201))) (node (node (lf 11074183301) (lf 15906250925) (lf 13893165199) (lf 141304224555201)) (node (lf 10403094675) (lf 9002857885867424759972) (lf 53332555702301) (lf 123154966773776)) (node (lf 13745371906056) (lf 95507501207548606221221916) (lf 128108608413863) (lf 138555109113976)) (node (lf 106113677910173) (lf 9445602264933595480224) (lf 958517) (lf 106113677910173))) (node (node (lf 13356032135) (lf 4058562945784431820814) (lf 123709085573265) (lf 3211543)) (node (lf 99516339626131) (lf 105015642841255) (lf 53332690001951) (lf 86871887822876)) (node (lf 120407060603027) (lf 139100905971885) (lf 8389501005) (lf 120407060603027)) (node (lf 123708011454609) (lf 127008023060679) (lf 2023607) (lf 123708011454609))) (node (node (lf 84122371432583) (lf 4362477613) (lf 531472590289027094) (lf 3277119)) (node (lf 47832447000599) (lf 136901614280857) (lf 14966972575) (lf 105565196386356)) (node (lf 52231030431767) (lf 106115691405471) (lf 1007733) (lf 52231030431767)) (node (lf 56628540137479) (lf 745549) (lf 2056379) (lf 56628540137479)))) (node (node (node (lf 1089541) (lf 1532079) (lf 8707854109071898083468) (lf 1153058960070918334)) (node (lf 113811198828687) (lf 12148170899) (lf 136353804779672) (lf 3342703)) (node (lf 118208171532435) (lf 33539064504349) (lf 63778922971204) (lf 136352864600136)) (node (lf 35736342732825) (lf 35738289045536) (lf 2056419) (lf 35736342732825))) (node (node (lf 1543577607) (lf 12684992653) (lf 1712209) (lf 3187075)) (node (lf 1220629) (lf 9002857885867424645268) (lf 123709890977949) (lf 85772107743256)) (node (lf 10268893333) (lf 106115557187741) (lf 9076870068535266394278) (lf 10268893333)) (node (lf 123705863954585) (lf 4899512325) (lf 8121147495) (lf 123705863954585))) (node (node (lf 1140924423) (lf 16040468655) (lf 123709085524113) (lf 3293473)) (node (lf 99516339626117) (lf 9076653869361651925142) (lf 12913153249393756454942) (lf 1277980)) (node (lf 103914386186389) (lf 9298010295745849426076) (lf 7449927759) (lf 103914386186389)) (node (lf 3557072901) (lf 963883583378350214) (lf 2039929) (lf 3557072901))) (node (node (lf 110510650499205) (lf 401425) (lf 14430036119) (lf 3342661)) (node (lf 30238650327047) (lf 1116998273120780440) (lf 53332689952801) (lf 105565330604086)) (node (lf 7010483411371519295630) (lf 12953575607) (lf 974899) (lf 7010483411371519295630)) (node (lf 127005875298439) (lf 1794255) (lf 563017031416119356) (lf 127005875298439)))) (node (node (node (lf 2483200005) (lf 4094042157) (lf 6375989319) (lf 17249050873)) (node (lf 6493974569610265067656) (lf 33538661720085) (lf 14967087323) (lf 83572547584016)) (node (lf 118209782210711) (lf 35738221977629) (lf 1892455) (lf 1884262)) (node (lf 35736342700049) (lf 141300197744817) (lf 1859763) (lf 35736342700049))) (node (node (lf 4764917767) (lf 3288719399) (lf 5436448841) (lf 3260675)) (node (lf 15944596496389) (lf 279253416822489110) (lf 139103322218653) (lf 105563317338136)) (node (lf 10805780629) (lf 139100906021021) (lf 136904835915977) (lf 10805780629)) (node (lf 88521223381137) (lf 1630279) (lf 7986798647) (lf 88521223381137))) (node (node (lf 1677795333) (lf 16040583343) (lf 5839151123) (lf 3244331)) (node (lf 17044108140563) (lf 106115288719541) (lf 15101321423) (lf 98966650126366)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 16040911023) (lf 8117288054694580748428)) (node (lf 99517413499013) (lf 44535120453701) (lf 9445854497302812360888) (lf 99517413499013))) (node (node (lf 112709673787525) (lf 105564995961004) (lf 16711950551) (lf 3162443)) (node (lf 84022336846697872777953286) (lf 4094124083) (lf 436900847076114464) (lf 138550679928886)) (node (lf 8191210140627843072142) (lf 105015911309471) (lf 811091) (lf 8191210140627843072142)) (node (lf 2617548809) (lf 6241787981) (lf 9445872513900345131228) (lf 2617548809)))) (node (node (node (lf 10000343173) (lf 7315234853) (lf 14966989007) (lf 17249018049)) (node (lf 7674638256168252833928) (lf 522446697188851732) (lf 1810525) (lf 100065222246416)) (node (lf 18143619768341) (lf 68723839311901) (lf 531481387455791142) (lf 138552827412566)) (node (lf 87046200935750735069642768) (lf 141300197695649) (lf 991349) (lf 87046200935750735069642768))) (node (node (lf 10134610055) (lf 3154436111) (lf 53331750363153) (lf 3178761)) (node (lf 10182728842672787832836) (lf 531458844581478422) (lf 1826911) (lf 123155503644696)) (node (lf 1269787) (lf 106115557073053) (lf 1024109) (lf 1269787)) (node (lf 123705863938193) (lf 56630687948871) (lf 16712130775) (lf 123705863938193))) (node (node (lf 40133852274697) (lf 4362477615) (lf 1761367) (lf 3178813)) (node (lf 30238650343447) (lf 136902151184567) (lf 122610245099679) (lf 1294366)) (node (lf 1302559) (lf 34638307647519) (lf 7382859856) (lf 1302559)) (node (lf 6912598055) (lf 43985364615176) (lf 2072827) (lf 6912598055))) (node (node (lf 112710479093893) (lf 1466419) (lf 16711868569) (lf 3293515)) (node (lf 118207768879251) (lf 12685107355) (lf 15101321377) (lf 123158187999296)) (node (lf 53328528793629) (lf 12819292335) (lf 2056437) (lf 53328528793629)) (node (lf 2550431752) (lf 7315628109) (lf 9335178535360133824700) (lf 2550431752))))) (node (node (node (node (lf 1106053) (lf 163831125229612) (lf 15906611405) (lf 17248805055)) (node (lf 113810124972175) (lf 3691405331) (lf 136354475983048) (lf 3318163)) (node (lf 118207768879239) (lf 35738222026805) (lf 1859683) (lf 117661166649416)) (node (lf 53328528793617) (lf 35738356162593) (lf 2023651) (lf 53328528793617))) (node (node (lf 13221666949) (lf 12684992677) (lf 16040845519) (lf 141303956119745)) (node (lf 14161191059) (lf 9002857885867424759956) (lf 68725987057693) (lf 126453501706256)) (node (lf 17593863946248) (lf 95509714830349899919622172) (lf 127008828350631) (lf 17593863946248)) (node (lf 123705863954589) (lf 9445602264933327044768) (lf 16980582645) (lf 123705863954589))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 123709085556937) (lf 3277079)) (node (lf 86321931657349) (lf 100617327796375) (lf 53332689936415) (lf 100066027552796)) (node (lf 981886983818403986) (lf 139100905971869) (lf 139104127393965) (lf 981886983818403986)) (node (lf 1351717) (lf 127007083520135) (lf 16577781975) (lf 1351717))) (node (node (lf 110510650499207) (lf 401453) (lf 531476438915268630) (lf 3350935)) (node (lf 30238650327059) (lf 136902151184537) (lf 8265145767599913156766) (lf 1474612)) (node (lf 122606352326807) (lf 12953575611) (lf 958515) (lf 122606352326807)) (node (lf 10847144912193109417990) (lf 181425459019852) (lf 2072701) (lf 10847144912193109417990)))) (node (node (node (lf 1409359877) (lf 12483674284) (lf 5436465223) (lf 1153058959534047422)) (node (lf 927828394321764486) (lf 12550856883) (lf 136354475868312) (lf 3252619)) (node (lf 118209782145171) (lf 68723570860085) (lf 63778922971172) (lf 138551887888456)) (node (lf 53328528777241) (lf 35738154827808) (lf 2056403) (lf 53328528777241))) (node (node (lf 2617319431) (lf 15906349229) (lf 53331750412361) (lf 3195139)) (node (lf 15944596496403) (lf 1499191) (lf 139103053766813) (lf 86871619387416)) (node (lf 10805780631) (lf 139101174472891) (lf 8781695141208057757862) (lf 10805780631)) (node (lf 106113677910161) (lf 1459208065542299652) (lf 8121147479) (lf 106113677910161))) (node (node (lf 1677795335) (lf 12819226791) (lf 1008921229322191048) (lf 3227943)) (node (lf 702645114753925252) (lf 9076626847213796245654) (lf 123710025195735) (lf 123155772080156)) (node (lf 121506572230805) (lf 1564735) (lf 7449927727) (lf 121506572230805)) (node (lf 434213) (lf 1035941177416278150) (lf 17249018089) (lf 434213))) (node (node (lf 110511187435657) (lf 4362477585) (lf 122609976631447) (lf 3227975)) (node (lf 47830836371463) (lf 1116998273120764056) (lf 53332555735073) (lf 109963377180726)) (node (lf 8191075032088930599054) (lf 106115691307167) (lf 1007715) (lf 8191075032088930599054)) (node (lf 100067236438150) (lf 14631420108) (lf 563017031415988284) (lf 100067236438150)))) (node (node (node (lf 4630683653) (lf 7315267629) (lf 7449731143) (lf 17249050849)) (node (lf 7674566190327676371080) (lf 270245118056103956) (lf 14832853147) (lf 85771570872336)) (node (lf 118209782145159) (lf 68723839311925) (lf 61029808136231) (lf 2031736)) (node (lf 53328528744465) (lf 141300197728441) (lf 1728691) (lf 53328528744465))) (node (node (lf 4765048839) (lf 4228259887) (lf 6510223437) (lf 3293443)) (node (lf 29139004497941) (lf 531458844581576742) (lf 139103053652125) (lf 109961363914776)) (node (lf 10268876937) (lf 106115557138605) (lf 15638249672) (lf 10268876937)) (node (lf 106113677893785) (lf 47834058006599) (lf 7986667575) (lf 106113677893785))) (node (node (lf 40133852209157) (lf 16040452239) (lf 14698602707) (lf 3260715)) (node (lf 30238247673875) (lf 101717107974297) (lf 123710025097375) (lf 100066161770526)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 16040714415) (lf 8117414157133615939732)) (node (lf 11544076420) (lf 43985364631620) (lf 2056315) (lf 11544076420))) (node (node (lf 95118293082253) (lf 97318457409680) (lf 15101255833) (lf 3195211)) (node (lf 84023517546408279781031942) (lf 8254890043) (lf 53332622835744) (lf 109964048269376)) (node (lf 1318945) (lf 12819325111) (lf 811059) (lf 1318945)) (node (lf 3288653833) (lf 7315529805) (lf 9445872513900345131196) (lf 3288653833)))) (node (node (node (lf 11074084997) (lf 7315365933) (lf 14027448463) (lf 17248821441)) (node (lf 1204243) (lf 522450545680875540) (lf 68725987057755) (lf 105562780467216)) (node (lf 18143619768329) (lf 33538661785629) (lf 531485236082032678) (lf 126458870415456)) (node (lf 87046201075363972919820304) (lf 7121298999747529801888) (lf 8121131061) (lf 87046201075363972919820304))) (node (node (lf 11208351879) (lf 7449468967) (lf 5436416017) (lf 3178773)) (node (lf 10182836931262867980292) (lf 105015777091751) (lf 53332690034775) (lf 126454038577176)) (node (lf 87421711769747) (lf 139101174472877) (lf 892973) (lf 87421711769747)) (node (lf 123708011454621) (lf 56630687883271) (lf 16712130743) (lf 123708011454621))) (node (node (lf 4899086345) (lf 401455) (lf 531476438915366982) (lf 3277117)) (node (lf 47830836387863) (lf 136901614297241) (lf 14967070879) (lf 123155906297886)) (node (lf 34636831121431) (lf 11732417495893935505438) (lf 7382859824) (lf 34636831121431)) (node (lf 3691307015) (lf 15638012103) (lf 16980599003) (lf 3691307015))) (node (node (lf 918828891648401540) (lf 3691421747) (lf 16711950537) (lf 3342667)) (node (lf 87421443301511) (lf 12819325083) (lf 15101305041) (lf 126456722931776)) (node (lf 18144022437905) (lf 12819292319) (lf 2007267) (lf 18144022437905)) (node (lf 3221536776) (lf 14832771277) (lf 9445872510601273245884) (lf 3221536776))))) (node (node (node (node (lf 1204359) (lf 1433773) (lf 14832738445) (lf 1153058960071049438)) (node (lf 96217938911367) (lf 12282405043) (lf 123159665246360) (lf 3211631)) (node (lf 118209782161559) (lf 35738222026781) (lf 843875) (lf 123158724870216)) (node (lf 53330676293663) (lf 35738289143856) (lf 2023635) (lf 53330676293663))) (node (node (lf 7231862348606289805445) (lf 11611185293) (lf 16040714383) (lf 1157563659344150720)) (node (lf 10403111059) (lf 9002839869819446395028) (lf 12839492372788972978204) (lf 136349106503696)) (node (lf 17593863929864) (lf 95509714816837451367415836) (lf 131407143297191) (lf 17593863929864)) (node (lf 88521357598865) (lf 9445602263833815416992) (lf 16712114357) (lf 88521357598865))) (node (node (lf 1122313) (lf 12819243183) (lf 114912724066449) (lf 3178785)) (node (lf 99516339658901) (lf 7010591510958326464662) (lf 52232909938719) (lf 105563585773596)) (node (lf 981886983952621714) (lf 139100905906333) (lf 15906472108) (lf 981886983952621714)) (node (lf 3557138469) (lf 127008023109831) (lf 16577781943) (lf 3557138469))) (node (node (lf 110511187370119) (lf 4362477613) (lf 14967038151) (lf 3178821)) (node (lf 47830836371475) (lf 1116998273120780468) (lf 1843297) (lf 123157382692916)) (node (lf 87421577519247) (lf 106115691372719) (lf 1007735) (lf 87421577519247)) (node (lf 127005875364007) (lf 1695949) (lf 68726792364093) (lf 127005875364007)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 6376005711) (lf 1153056760510791870)) (node (lf 927837190414786694) (lf 12282388627) (lf 1794139) (lf 3187075)) (node (lf 100615985488007) (lf 68723570860061) (lf 63778251636772) (lf 1753174)) (node (lf 53328528777233) (lf 106115691421873) (lf 2056371) (lf 53328528777233))) (node (node (lf 4764803079) (lf 15906218125) (lf 5436465225) (lf 3227907)) (node (lf 29138736029715) (lf 34638307680279) (lf 139103322218701) (lf 98966247473176)) (node (lf 10268893321) (lf 103916399665309) (lf 9076870068535266164902) (lf 10268893321)) (node (lf 123705863954577) (lf 112713432342661) (lf 8121147447) (lf 123705863954577))) (node (node (lf 4899020807) (lf 11745419407) (lf 941365585509941392) (lf 3162411)) (node (lf 810731505810817156) (lf 9076653869361651826838) (lf 15101321435) (lf 136349911810076)) (node (lf 121506840682645) (lf 35738356244535) (lf 1648378493358686254) (lf 121506840682645)) (node (lf 303109) (lf 1035945575462789254) (lf 17249018041) (lf 303109))) (node (node (lf 900799099506311300) (lf 106114751783057) (lf 9076798001593970114710) (lf 3293511)) (node (lf 47832447049751) (lf 1531963) (lf 53332622934096) (lf 1490998)) (node (lf 8191210140627843104918) (lf 12953575599) (lf 1007699) (lf 8191210140627843104918)) (node (lf 126455515504774) (lf 1679437) (lf 563017030879117372) (lf 126455515504774)))) (node (node (node (lf 4630814725) (lf 4094009381) (lf 7449862223) (lf 17249050817)) (node (lf 7674638256168252850316) (lf 522450545680990244) (lf 14967070875) (lf 86871082516496)) (node (lf 7895918115861830975622) (lf 35738221912093) (lf 531485236082262086) (lf 2064508)) (node (lf 53330676293657) (lf 141300197728433) (lf 9224480056518695862450) (lf 53330676293657))) (node (node (lf 11208302727) (lf 7449485359) (lf 53331750395921) (lf 3326211)) (node (lf 29138736029701) (lf 531458844581576726) (lf 1135030266232520908) (lf 1245208)) (node (lf 10805780617) (lf 106115557138589) (lf 16644907208) (lf 10805780617)) (node (lf 123705863938201) (lf 56630687899719) (lf 2040055) (lf 123705863938201))) (node (node (lf 4899020805) (lf 8781505959783715618958) (lf 14430134419) (lf 3309867)) (node (lf 47830433718291) (lf 136901614297269) (lf 15101321375) (lf 105563719991326)) (node (lf 8117414157133615939724) (lf 35738356146207) (lf 131407076245678) (lf 8117414157133615939724)) (node (lf 1368103) (lf 40136872591368) (lf 8389615707) (lf 1368103))) (node (node (lf 112710479126669) (lf 105564995960976) (lf 16711868617) (lf 3244363)) (node (lf 87421443301523) (lf 12819341499) (lf 53332488618016) (lf 1572928)) (node (lf 18144022470681) (lf 12819325087) (lf 679987) (lf 18144022470681)) (node (lf 3288637449) (lf 6241755205) (lf 9445872513900345000124) (lf 3288637449)))) (node (node (node (lf 10000375941) (lf 11879686309) (lf 14966972615) (lf 141304224751841)) (node (lf 1543675923) (lf 103916265447589) (lf 53332555816989) (lf 109960827043856)) (node (lf 144128933447761928) (lf 68723570810925) (lf 131407277777063) (lf 136354475212896)) (node (lf 88521357631641) (lf 9445602264933595545776) (lf 1024117) (lf 88521357631641))) (node (node (lf 11208417415) (lf 4228243471) (lf 6510223377) (lf 3227925)) (node (lf 86321931657363) (lf 105015777091735) (lf 53332690034719) (lf 136349643374616)) (node (lf 102815008792731) (lf 139101174472861) (lf 8389501005) (lf 102815008792731)) (node (lf 106113677861009) (lf 12027736546106405347334) (lf 2023655) (lf 106113677861009))) (node (node (lf 4899151881) (lf 4362477615) (lf 423386199232135190) (lf 3326269)) (node (lf 30238247673863) (lf 106115288703129) (lf 14967038159) (lf 138549069316126)) (node (lf 52229017165847) (lf 11732412989545260630046) (lf 7382630448) (lf 52229017165847)) (node (lf 6912663591) (lf 8560226109437932765320) (lf 16980598971) (lf 6912663591))) (node (node (lf 918828892453707908) (lf 3959857203) (lf 15101141145) (lf 3277149)) (node (lf 100615985504407) (lf 16845856923) (lf 17248821469) (lf 136352327729216)) (node (lf 35736342749209) (lf 12819226783) (lf 2007251) (lf 35736342749209)) (node (lf 3221520392) (lf 15906513101) (lf 17249034479) (lf 3221520392))))) (node (node (node (node (lf 9798992004) (lf 1532077) (lf 15906480269) (lf 1153058960071049406)) (node (lf 113810124955783) (lf 12550840499) (lf 136354475983000) (lf 3285391)) (node (lf 100615985488019) (lf 68723839311931) (lf 7315431461) (lf 126457259802696)) (node (lf 18143888220177) (lf 35738289143840) (lf 2023603) (lf 18143888220177))) (node (node (lf 1105927) (lf 15906218149) (lf 8781650092566125265038) (lf 3162371)) (node (lf 14161240211) (lf 9002857884217955877012) (lf 139103322218715) (lf 138548129792016)) (node (lf 101715094462613) (lf 106115557187765) (lf 9076870068535266394310) (lf 101715094462613)) (node (lf 106113677910169) (lf 5167980613) (lf 16980549813) (lf 106113677910169))) (node (node (lf 13745036271623) (lf 11879702671) (lf 123709085556881) (lf 3244321)) (node (lf 99516071190661) (lf 9076653869361651925158) (lf 52232641437727) (lf 109961632350236)) (node (lf 2213753419977885646860) (lf 9298023808194401632412) (lf 1957999) (lf 2213753419977885646860)) (node (lf 368677) (lf 127008023044231) (lf 16577650871) (lf 368677))) (node (node (lf 84122371432581) (lf 532529) (lf 14967038103) (lf 3227973)) (node (lf 47832446984211) (lf 1116994424628740248) (lf 53332690051105) (lf 138550545711156)) (node (lf 122606218076311) (lf 106115691372703) (lf 974931) (lf 122606218076311)) (node (lf 127005338427527) (lf 1794253) (lf 563017031416119388) (lf 127005338427527)))) (node (node (node (lf 4630585349) (lf 3288703013) (lf 7449747535) (lf 1126035162746568894)) (node (lf 927837191354310790) (lf 1482805) (lf 6376104027) (lf 3219847)) (node (lf 118208171532423) (lf 35738221977645) (lf 63778922725412) (lf 1835104)) (node (lf 53330676293661) (lf 106115691389089) (lf 1859795) (lf 53330676293661))) (node (node (lf 2617434119) (lf 1433647) (lf 6510223439) (lf 3252619)) (node (lf 29139004465171) (lf 34638307581975) (lf 123709890863261) (lf 100065759117336)) (node (lf 12416393367) (lf 139100906021045) (lf 9076870067985174806694) (lf 12416393367)) (node (lf 123708011454623) (lf 13691822212) (lf 7986798679) (lf 123708011454623))) (node (node (lf 1140924421) (lf 16040452263) (lf 6107619411) (lf 3195179)) (node (lf 1237015) (lf 9076653868811560468630) (lf 15101321431) (lf 138548935098396)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 16040911055) (lf 6936696433977169445004)) (node (lf 3557138469) (lf 1646665) (lf 16712016057) (lf 3557138469))) (node (node (lf 86321394720901) (lf 106114751766673) (lf 15101255881) (lf 3342663)) (node (lf 47832446984199) (lf 4228358203) (lf 53332622934048) (lf 123157516910646)) (node (lf 8191210140627843104910) (lf 12953575583) (lf 1007667) (lf 8191210140627843104910)) (node (lf 3288653861) (lf 5436448837) (lf 563013732344234044) (lf 3288653861)))) (node (node (node (lf 9463472261) (lf 3020201997) (lf 14027448519) (lf 17249018081)) (node (lf 7674638256168252850312) (lf 522450545680990228) (lf 9224371956933029675162) (lf 98965710602256)) (node (lf 1253401) (lf 68723839311917) (lf 531485236082262054) (lf 136353804124246)) (node (lf 53330676293649) (lf 141300197695665) (lf 8389599349) (lf 53330676293649))) (node (node (lf 13355786375) (lf 4228243495) (lf 6510223433) (lf 3350935)) (node (lf 29139004465157) (lf 531454995955236886) (lf 1008927827197264028) (lf 117657945423896)) (node (lf 6789122479188201341064) (lf 139101174472885) (lf 1941613) (lf 6789122479188201341064)) (node (lf 106113677893777) (lf 47833655336967) (lf 16712130791) (lf 106113677893777))) (node (node (lf 1677860873) (lf 1450033) (lf 14698569875) (lf 3326251)) (node (lf 17044108140551) (lf 106115288719513) (lf 14967070935) (lf 109961766567966)) (node (lf 8117414157133615890572) (lf 34638576148511) (lf 7449976881) (lf 8117414157133615890572)) (node (lf 3691372583) (lf 43985364631560) (lf 8389615675) (lf 3691372583))) (node (node (lf 95118293049477) (lf 105564995944592) (lf 14430052505) (lf 3260747)) (node (lf 100615582834835) (lf 12685107379) (lf 15101321437) (lf 117660629778496)) (node (lf 35736342749213) (lf 105015642808479) (lf 2023669) (lf 35736342749213)) (node (lf 3221536804) (lf 7315497029) (lf 9445872513899808129212) (lf 3221536804)))) (node (node (node (lf 11074117765) (lf 12685025453) (lf 16040714439) (lf 141304224751809)) (node (lf 10134659219) (lf 6936804533563976614036) (lf 68725987057741) (lf 1179664)) (node (lf 17593863946260) (lf 68723570810909) (lf 135805324288167) (lf 138553498501216)) (node (lf 88521357631633) (lf 9445602264933595545760) (lf 8389566517) (lf 88521357631633))) (node (node (lf 13355901063) (lf 7449600047) (lf 114912858284177) (lf 3277077)) (node (lf 99516071190675) (lf 101717107859607) (lf 53332690001999) (lf 138548666662936)) (node (lf 120407194837147) (lf 103915996946589) (lf 8389500973) (lf 120407194837147)) (node (lf 123708011454617) (lf 127007486189767) (lf 2023639) (lf 123708011454617))) (node (node (lf 79791760533807327459983364) (lf 3288719377) (lf 531476438915366934) (lf 3211583)) (node (lf 47830433718279) (lf 136902151184565) (lf 14967038111) (lf 100067638165556)) (node (lf 52231030448159) (lf 106115691405495) (lf 7248412720) (lf 52231030448159)) (node (lf 6912532487) (lf 647245) (lf 2056411) (lf 6912532487))) (node (node (lf 87420906365063) (lf 3557187603) (lf 16711950489) (lf 3211615)) (node (lf 118208171548823) (lf 9224227824150620029082) (lf 15101206689) (lf 138551351017536)) (node (lf 53328528793625) (lf 1581121) (lf 2007219) (lf 53328528793625)) (node (lf 385069) (lf 14027432077) (lf 17249034431) (lf 385069))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb32391c3b508b5 0xaa2162c2c50b0e 0xcfc14fc29f0afe 0xb22166c0c903a2) (w 0x8940a74725850a 0xdb410547278446 0x159c22e436386c6 0x15e42fb445d88c6)) (q (w 0x130422e44638bf6 0x17de1da845c8acf 0x5440ab82f90289 0x15a42ba845e8bf7) (w 0x1cae13d82b48e53 0x17642f8472d81da 0x2fc06380068e5f 0x4ec060814e8e63))) (q (q (w 0x3d407d80068e67 0x1cd6059829681eb 0x1cba2b3c0db0acd 0x1be2397c5a30c22) (w 0x1bfa39bc61f0c3a 0x1c7e39b871f0c46 0xd861b0836b0415 0x1c021b5c5050a29)) (q (w 0x1ad438987378902 0x176430a85f48e73 0x186430886fe8e77 0x5a61b781688e7b) (w 0x1cea39fc5d90be9 0x17d23a0c3370b4e 0x1d0e30985d90682 0x1c3c3a2c47d0e01)))) (q (q (q (w 0x1c8430a86fc8e8f 0xdec16246fd8e7a 0x17041bd82c88e43 0x5a60d381688e93) (w 0x1cfa3a5c5d90be5 0x6cc360474d8c26 0x3c632080f08e9f 0xaca320c5870545)) (q (w 0xa6211cc23d0472 0x14dc2fc423d84f6 0x158c14947518932 0x168c38942938536) (w 0x1d4e2d386e28537 0xf8c32a86830cf1 0xcdc2fa47558406 0xe8a3acc5a70eaf))) (q (q (w 0x195a3adc1a706de 0xb2232bc2030c6e 0x169c2fa475d8b82 0x1774105475f8686) (w 0x1d8e1a583888ec3 0x1b8a11ec59b0479 0x1d9e3648765818a 0xa8a3b4c21d0415)) (q (w 0xdcc105476b8686 0x16d430885d08edb 0x1c3c0df86f48edf 0x1dce29b84628ee3) (w 0xb2a3bac5db092d 0x195410147778b82 0x1de6258875e8cab 0x50622b8141092d))))) (q (q (q (q (w 0x1daa07ac0f50db1 0xe9222bc2850b4e 0xa4a3b5c1b3067a 0x1df6188877b8396) (w 0x128c3bfc5390bdd 0x1e0e133838a8f03 0x1b8a278c18d09e1 0xe6a3c2c6b505c2)) (q (w 0x1bd23c3c24b0486 0x72c14a47898c32 0x1e36135838a8f17 0x1aaa3c7c5390bd1) (w 0x92c0f54791830a 0x176430247938576 0x1944345862c8f2b 0xd0410547978002))) (q (q (w 0x17fc1644799865e 0xa522ffc28d0b2a 0x99c2af479b84f6 0x1e7e34586748f3b) (w 0xa923d0c56b0a15 0x12ac24b47a3850a 0x9ec15947a5827e 0xcc41a2820a8f4f)) (q (w 0x102601184088663 0x18d23d4c1cb0a19 0x30400346358c6e 0x1eae0e581f68c6f) (w 0x13d23d6c28b0415 0x119430247af886e 0x18323d8c5d10af2 0x1ec43c9846588ca)))) (q (q (q (w 0xae23c9c0410e1a 0x1ece07085b303aa 0x18343dac4b908b9 0x1bb407087b30696) (w 0x1ede189838a8f67 0x1b8c3dcc19504ce 0x1ecc16c82d50dea 0x14943c983b10ba2)) (q (w 0x1e9a3d9c5b70a42 0xd2c1bd86ed0b66 0x15e42d286070dc6 0x14943c981d50f66) (w 0x1cb23d9c5b70a42 0x99c1c4472d8b66 0x1ecc2b386d88f77 0x14842db83b10f26))) (q (q (w 0x178410547938a4a 0x1e4e3c986b48f67 0x17a23dec27b056d 0x99c0fd47bf8a7e) (w 0xd823e1c05d0f83 0x6841d283a30672 0x1f1e06781228f8b 0x23e4c43d09e5)) (q (w 0xe72316c62f0c5a 0x5b2317c24b0486 0x15c09147cb827a 0x7943d682c88f9b) (w 0x1f4614282a08f9f 0x80a3e9c43707ad 0xb543d147978f2e 0x194632882028f47)))))) (q (q (q (q (q (w 0x14223eac5730565 0x19d41f147d78ad6 0x1f66193820a8ceb 0xcb619f832d0415) (w 0x1eaa3edc58d054d 0x8415147dd84ce 0x1f8611182a28fbf 0x1f423f1c06f02ad)) (q (w 0xb5439247e585aa 0x6540c586c48fcf 0x18a431380008fd3 0x18a609d816c8c4f) (w 0x1f9415180210c6d 0x18de14282d5065a 0x1fae2d980e108c1 0x1c051809f0bfd))) (q (q (w 0xb543f282a30042 0x79431b40a3850a 0x18de06e81228bff 0xae23f6c28b05fd) (w 0x181a3f7c5b306a6 0x15a415847f18bb2 0xae61a582b18572 0x16dc292824b0fe1)) (q (w 0x7ac15d87f08ad3 0x14842e880410ad2 0x18442db85250b46 0x1fce05081428ad3) (w 0x1fd62308575056d 0x1fd23fbc57508c1 0x183a3fcc0e10b66 0x1fee2d282a30b1a)))) (q (q (q (w 0xc643fec1950715 0x15a438a86b504ce 0xf043fc870c8fff 0x7541d887c30e02) (w 0x1b242ff86ed0d6a 0x1e242d280410ffe 0x1f0e2b487150f26 0x15a438a86190f25)) (q (w 0x1e4c3dc86f48f27 0x1f0c37185690e2a 0xdec30745698d6a 0x1f0e05a81248f27) (w 0x2523fcc1cb03f1 0x15bc2f547ff80e6 0x2cc08f4801852e 0x20160fa82929007))) (q (q (w 0x183a3fcc05d0ff1 0x6c404b480786ea 0x202e03380929013 0x15a2406c05b0f81) (w 0x18443ca480f88f2 0x203c1e4841d1023 0x204e29280410b6e 0x204a40ac13f02a5)) (q (w 0x204e38a85690902 0x179a40bc17909dd 0x12041e448198a72 0x14fc18e85e89037) (w 0x207e037880a903b 0x17840f583730c1d 0x178440348218412 0x236126808c900f))))) (q (q (q (q (w 0x1f7240dc41d1035 0x208e371878903aa 0xd1a3ecc3330fb1 0x1e8c05188210446) (w 0x148c02085b70bfe 0x28e30c85a50a4a 0x1f0434f80451011 0x8241218347101a)) (q (w 0x88e1bf81d5040a 0x107439880a303d5 0x105c21087010446 0x12041e488130bc6) (w 0x15a44118041101e 0x92c3fd40a38f12 0x1694151828503d6 0x12041e4841d0146))) (q (q (w 0x203c2e688230e62 0x15a429280410b6e 0x88e02081ea8147 0x12041e4841d0c09) (w 0xb6c2e8857908f2 0x149429080410b6e 0x18321a3c0a30ad2 0x88c12584651036)) (q (w 0x16dc2b480a3068e 0x1c3a051c5250082 0x10741e4822388f6 0x92c232860d068f) (w 0x14942db804103d6 0x1f7437c41eb8146 0x10741e4847b0dca 0xaec16a84650c1a)))) (q (q (q (w 0x16dc0ea81eb05b2 0x7ae05185250082 0x1ec42bc83470c09 0x1042db81eb0ba2) (w 0x7ae05185250a42 0xd1e2d282d50ba1 0x7ac30b80a30e1d 0x7ae02e81fa8147)) (q (w 0x105e18c81890715 0x107616d80fd0591 0x119614c85730a15 0x1b8a290c24d011d) (w 0x15c428a45238b4a 0x1f622b4c4610a2b 0x17361d1839f04da 0xe7c1d2826f06c5))) (q (q (w 0x1e8e10e82a08bff 0x1ec611085f30b1a 0x55a3e0c08902dd 0x154410547fb80e6) (w 0x203610f82729013 0x203e1d1839f0492 0x1f7e14287df0fc9 0x204e1d2821d053d)) (q (w 0x171c1b484cf0c11 0x17402b869c9037 0x208e06d86d89043 0x209619483390415) (w 0xa82413c4d50c11 0x20a6103828703a6 0x1462415c1c3053d 0xd94412482d8ae2))))))) (q (q (q (q (q (q (w 0x17ca417c3a3074a 0x147416348318a6e 0x20ba419c3690c0e 0xb2a41ac20b04de) (w 0xa7a41bc1d5019e 0x10ec1ec4839818a 0x90c1d1483b80b6 0xccc3ec8361107b)) (q (w 0xe941378360907f 0x20412a4841873e 0x1f6441f836104da 0xb1a41fc8410666) (w 0x20b4230484383ca 0x211e1af820a908b 0xb1a17fc13d05fd 0xa7a424c5c106d2))) (q (q (w 0x206a425c0190036 0x165c38a481b8c36 0x1da61228768909b 0xe9415182a9050e) (w 0x14bc2c486068553 0x21462a8884f8b7a 0xe8c429c2490c0d 0x18d4000485586c6)) (q (w 0xd9441e82c68c6b 0x21660f482ca90af 0x1db242dc08102e1 0x93c163476d86f2) (w 0x17641bc860710bb 0x92c165485f8b82 0x145a430c2850e4a 0x171442148638a0a)))) (q (q (q (w 0x21962e287249087 0x20aa3f0c7e10549 0x151c307482b8602 0x21a621d855e90cf) (w 0x1462435c76d0e49 0x9c2436c3b50a0a 0x1704435486f843a 0x21b62d7886c90d7)) (q (w 0x21c61b485c10e49 0x1e62439c083084d 0x181a42fc28510be 0x9a434f48758f66) (w 0xd401d809090ef 0x21ee01e82c690f3 0x82a43ec2490f65 0xd22195c33b0656))) (q (q (w 0x1fc2104c2050412 0x181a1a4c32b0492 0x215c124887f8b1a 0xe8a440c3690746) (w 0xda4440839f101a 0x22061a58608901b 0x220e2b785d3056a 0x199e1f1879f0ccd)) (q (w 0x1e7e14280fd0e91 0x221619b82a9073d 0x182e30585810c19 0x183600f822503a5) (w 0x232290c03b0a41 0x16943f2408d8076 0x1f9e2dd87e68fcb 0x21c21a3c5bb068d))))) (q (q (q (q (w 0xb4c3cf487185a2 0x1d0e2d387428f3f 0x10723efc2d50fbd 0x6c440f441d8b76) (w 0x1c8e2d78722903f 0x1fba3d4c5a10f51 0xd043d847ef81da 0x1ec62e287ce8683)) (q (w 0x205a3e7c1ab1081 0xe541a448178946 0xe562e088328693 0x220a419c1ab107d) (w 0x6dc41a45658aca 0x18ce3198000906b 0x2315c62b0001 0x193410140018c62))) (q (q (w 0x193632782028c63 0xf8a101c6530405 0x19cc1f1464f8ce2 0x19c633b83e28ca7) (w 0xf8a339c67907c5 0x1a3431843e38cf6 0x193e346864e8c63 0x1932315c68f0c55)) (q (w 0x1a3c329464d8d1e 0x18f6345863c8ca7 0x19aa325c68b0c95 0x1a1c000466b8d16) (w 0x80e34382028003 0x1922338c6870ce1 0x1a0c33646498d06 0x19de34186808cdb)))) (q (q (q (w 0x19ca319c6830c65 0x198c32e46738d06 0x198e2d287de8cbb 0xb121a0c5a70681) (w 0x16843c546798f62 0xd261c683488cf7 0x143a1c6c1cb08c9 0x9f43cb44658396)) (q (w 0xa5c0e4868184fe 0x6c0e946838526 0x1e3a343c2a50fc2 0x3b415a468b8b3e) (w 0x16743c7468d86a6 0x151411585f48d1f 0x1e3e13d82968f17 0xe2a3d8c76d0eb9))) (q (q (w 0xedc31647df8622 0x20fe22f845d08a2 0x131e26384c50ce5 0x17c2420c26b0711) (w 0x15c0fe478b8f16 0x21f610f887c9107 0xe8c1cf86090c16 0x221e2df84df06de)) (q (w 0xe8a441c2691105 0xcac1a4888986da 0x9b413788468693 0xe8a423c3a5073e) (w 0x211c195826d06ca 0xd261a4839e9117 0x1a2e345856f0cf5 0x1eba446c2790569)))))) (q (q (q (q (q (w 0x84150488f832a 0x82c414c829050e 0xe941cf8341048a 0x18340ab4885910a) (w 0x15ac2f34891853e 0xf62449c59d0a16 0x34c3cb4895886e 0xbbc3aa489786a2)) (q (w 0x226e11385449133 0x226a44ec1950f05 0x17d4150889b8806 0x227e2c085870be6) (w 0x1d82450c4b908d9 0x1d8623185f50442 0x7660ec81df0f2d 0x156a0efc5d90c11))) (q (q (w 0x1fc429b88a38a8e 0xc0444f88a58e96 0x99c1c4838b0696 0x2212453c5a7032a) (w 0x2232442c3370b4e 0x1bb415085ad01b2 0xd8c1b4834b044e 0x6ac36c874b03be)) (q (w 0x13bc21e84b90d3e 0x5cc19b85a709ea 0x8411381d2911b 0x17d42c682a10546) (w 0x2214446849908c6 0x229c37a8337113e 0x225c376488d8b4e 0x14402580cf0e4a)))) (q (q (q (w 0x1c961a58125023e 0xb1c0e181d503ed 0x18b244bc2850fa2 0x2c40fe88a78096) (w 0xa7c19281c30156 0x18c432880a90cb2 0x151c2ad853b0e4a 0xd4436c84df0c1e)) (q (w 0xc0444b86ed06a6 0xd2c17785bf0bb2 0x65413383890716 0x1c962d385e3051e) (w 0x20a614388290545 0x225e137826d0415 0x7f4454c0450131 0x18b2455c1c30c1a))) (q (q (w 0x185437a48ad81a6 0x1c4c4468725115f 0x14bc1e085348e4b 0x10bc21983e2911b) (w 0x22ce05881249163 0x1954321835501e5 0x71c04d86330002 0x75401d81f7000e)) (q (w 0x26404b82cf003a 0x114028804b019e 0xa9c0548125023e 0x10a421e869f1156) (w 0xaac1a58267032a 0x76142870d0b8e 0x3ce27a87510abd 0x127425ec4bd09dd))))) (q (q (q (q (w 0x197c192835d0c87 0x18c432688b10cb2 0x1fca326c2ef0cae 0x17e40b684930296) (w 0x88415384df0222 0x9c443786d9040e 0xdfc2d3822f06aa 0x52e2ec82850696)) (q (w 0x183c167846b0b29 0x924121846b8a06 0x14ec0e382710a16 0x740a5864d041a) (w 0xa142ec82ef01e6 0xe2c1a582ab0b8e 0x654133838905d2 0xa3c08b88af06fe))) (q (q (w 0x1c4c2cc85a70bc6 0x32a00ec70d0e4a 0x147422a83dd0046 0xf0430782cf08da) (w 0x137c0cf8111054e 0x1b640e180450e22 0xd540fb81fb10c6 0xa142e38237047e)) (q (w 0x754235414b8696 0x156c0fb850b0a8e 0x90e2e3853b038e 0xf740118401075d) (w 0x183c16783c10a3a 0x44438882a70bf2 0x70c022853709be 0x7ec2ad86d90b52)))) (q (q (q (w 0x8fc1aa814b03ee 0x1a7c121864d046e 0x10a421b843d0e02 0xe24079838b0696) (w 0x171c14285d904ce 0xe6417486f50556 0xa3c08b801d02e6 0x1c4c2cc85a70bc6)) (q (w 0xbfa00ec70d0e4a 0x225c2ee8023850e 0x1a7c1b7814b8742 0x5fc0c986c90db2) (w 0xabc0fd42438316 0x12e430243998246 0x156c27783af8a8e 0x1d2c2fa85370932))) (q (q (w 0x169c12185bf0bb2 0xe3c2df88a48487 0x90e39285a70486 0x142c281888d0a51) (w 0x1e5a1c7c1d503de 0x7e415981cd0502 0x151c2ab838e87bb 0x16640ee87110b86)) (q (w 0x7d4285438f8e26 0x374069857307ba 0x155c1c782b10566 0x96c38985ad0b32) (w 0x22a4091438f84c6 0x15640bf80d90852 0xdbc29b822d0db2 0xd2c1c783630e96)))))))) (q (q (q (q (q (q (q (w 0xf7643b82570742 0x18cc15883570ca9 0x14402581f30156 0x1b2406c8123023e) (w 0x5cc0d581b70db2 0x96c131887707ba 0x169c16886ed0486 0xd2c45242438e4a)) (q (w 0x171c0ca82670712 0x7412182e90dea 0x1c3439285a7022e 0x1bd43f48782803b) (w 0x7418083370686 0x136422987a4803b 0xa0c15a42438bb6 0xb22235c0d307bb))) (q (q (w 0x16fc0ef44d986ce 0xda41b786d28aaf 0x197e20185448c9b 0x196a392c5750569) (w 0xc96192865b8406 0x155a3a8c07f02e1 0x1e9630a84df06de 0xeaa000c0010c7d)) (q (w 0x1664284850b039a 0x1fa60ee85188c7f 0x18ca3f9c4030be9 0x141c2af488d8156) (w 0x10dc1ec81fd114b 0x76c15b48a980ba 0x1bc03480989157 0x22d630a81de915f)))) (q (q (q (w 0x26245bc36f0741 0x1bc03483eb087e 0x22ee16882c89173 0x22b245ec43309e9) (w 0x22b615b80dd81ba 0xab414180bb0241 0x18f40fc81cd115a 0x18f602e8122855b)) (q (w 0xc8245fc0d90569 0x22c232cc6310cb2 0x13d42ea82f30cae 0xe6a460c5ef0bce) (w 0x128c44948c386d2 0x48c36481f5118b 0x230c0678173036e 0x1bb429c82d110e2))) (q (q (w 0x7412b871510ee 0x1c543c086c8918f 0x16644638301066a 0x11144574781803a) (w 0x19661778658918f 0x7bc32882ad0565 0x15bc17981f583ea 0xab62f785e71126)) (q (w 0x183c2e986590d1d 0x13ac2ac8547071e 0x1b6426f836f055a 0x96c133818b02fe) (w 0xab62df853904c6 0x15ac2eb81f50a15 0x105444c41f58ade 0x96c2798559071e))))) (q (q (q (q (w 0x4c31642f384c6 0x7cc0ed850f024a 0xbbc23582b303de 0x22c433a86570502) (w 0x7d434782f3085e 0x230424f849b0946 0x16b438a8539055a 0x96c2cc828f0f02)) (q (w 0x99c37a801d04c6 0xd6c101866083eb 0x13ca179c2ef055b 0x22c41f1855d082a) (w 0x1754333863e86b7 0x8042a6438f8ad6 0x7540fb81c70642 0x1c442e183c10a5e))) (q (q (w 0x1a1431f85030a0a 0x193c329865d0cca 0x179c24d84a31162 0x10cc2a3838f0d1e) (w 0x157c2ad8701085e 0xdfc38a85391152 0x7d400e8599051e 0x230424d835a8403)) (q (w 0xc5c219823f0cae 0xe242af855b060e 0x1bd429c81950716 0x16640fa82010e2a) (w 0x175c2f5401d803a 0x183a100c30d03eb 0x74386430d8b7e 0xc86451860e803b)))) (q (q (q (w 0x1d2a00ec01d0e25 0xa14174435b8c2a 0x22da1c7c29f054e 0x4c28744eb8342) (w 0xeac31a86688a1f 0xb44151456b8026 0xdec0ef463f850a 0x8cc11882b08c9f)) (q (w 0x197611982b28cb3 0x7d2333c2110bdd 0x1f5c2f341f5860e 0x2ea1f7c54107de) (w 0xc428c40018002 0x8d411888628063 0x8d6282850a8177 0xcdc31f46698b32))) (q (q (w 0xbc018463f8b4e 0xc60e6850e805f 0x143e2d383370e95 0xb442d383370fa1) (w 0x19f405584a48f03 0x1f5e33a86710c5a 0x169c153858d0be9 0x16a4282802e90c7)) (q (w 0x228e14288ba9133 0x18da454c05d0249 0x84c33346378096 0x22de31286088ccf) (w 0x22ee0e6805103f9 0x1c52460c1f1056d 0x171c45148c98b4e 0x232e06c82b69147)))))) (q (q (q (q (q (w 0x96612c82610ca9 0x183a130c66106b9 0xdbc305435d8b12 0x1f4433181d28cc3) (w 0x1b62466c2d50b4a 0x4443a448cf89be 0x234e308874a91a3 0x7ea46ac05d0e01)) (q (w 0x1d8c14282c703aa 0x16e4376826705aa 0x235e37a801d11aa 0x157a46cc54d0ab5) (w 0xe641c448db8a72 0x235c46a86f504ce 0x235e21b84f291ab 0x20cc2e682510fb1))) (q (q (w 0x13d2419c1ab0f9e 0x128c2774435886a 0x237e21c869e91bb 0x1e22470c58d0549) (w 0x147430548e386fe 0x1bb414283691092 0xd8c2a8860a91cb 0x14ca473c3330fb2)) (q (w 0x1e8c10548e591ca 0x18241ce85510b1a 0x48a3d1c8e70c16 0xdbc36c88e981b2) (w 0xb7c47388290f46 0x1c0402e801d0b4a 0x238c2e8853311ca 0x235416f85b90b4a)))) (q (q (q (w 0x23a437647a3803a 0x1c0402e88cf10e2 0x1e8e46a87a308ce 0x7246ac1950de9) (w 0x238e3d181950f12 0x239636b88330d39 0x20ce36c88330d3d 0x64c47188d505be)) (q (w 0x1e8e00e87a302fe 0x53a3f4c5b10fd1 0xe2a471c2a70c1a 0x9442aa48e7862e) (w 0x23ae2ab879511d3 0x20c23f9c7f311a5 0x11d43d148318602 0x217c466401d803a))) (q (q (w 0x89c3f247a385aa 0x176442f87a30be6 0xb543d1c5a50c22 0x7600e870c8fcb) (w 0x142205dc0bb0711 0xe9e2ce83a70a82 0x18cc06e81e1056d 0x252284c6550ca2)) (q (w 0x13ca2a0c097002e 0x16c428444c38986 0x149c05185288a13 0x62c46e40a38b6a) (w 0x25c00b807c919b 0xccc4094017812a 0x1fc203ec61b06c6 0x17041a448138b82))))) (q (q (q (q (w 0x171442c434986d2 0xd2630a834890b3 0x104127852503d9 0x23b630a87f091bb) (w 0x2092477c43d0abd 0x13d242ac33910aa 0x20b439148f1887a 0x23ce2db85d0905b)) (q (w 0x61447ac4c109e5 0x30c033813691ef 0x2176128885c91f3 0xb1c47dc1d510d9) (w 0x16ec43d87e691fb 0x21fc424487b850a 0x7b243fc1e50aa2 0x225c3e248ff807a))) (q (q (w 0x37c31a43298652 0xf8c41f890181aa 0xca43e7483f8cea 0x182c12488248653) (w 0x1f140d0836f073e 0x24162da81de9207 0x182c304885d0f65 0x225c1cd49078eda)) (q (w 0x186430449098356 0x24360e188929217 0x542445c1c11115 0x13ba487c16302ce) (w 0x1eba488c49b0976 0x199c1c54913893e 0x16b415a4667862e 0xc4c345491584f6)))) (q (q (q (w 0x24660c58802922f 0x5c248dc195023d 0x1f2248ec60b04a6 0x134430547c98306) (w 0xbe419a8142923f 0x248619e846285f3 0xa8a491c4d50c15 0xb7c15142e185c2)) (q (w 0x22fe13d88be924b 0xb82482c6111209 0xbec30442e18b4a 0xd2c1d142fd85fa) (w 0x24a60dd8500924f 0x24ae1a981850711 0x182202cc0590245 0x16d4474c60511d2))) (q (q (w 0x24962d28924925b 0xa5a497c0e10245 0xa5a498c27b0b3e 0xc4414b49338152) (w 0x16b42b782b4926b 0xb9614782e4926f 0x24e61a9817d070d 0x1dd249dc4d50a01)) (q (w 0x18843ab44cb8996 0x1dd618b87be8eaf 0x17423dfc2670ab9 0x13ba49ec5a505be) (w 0x176440d493f8982 0x250e2e382ce9283 0x78a4a2c3690589 0x17043c949478c96))))))) (q (q (q (q (q (q (w 0x17041bd82ce8f27 0x252e39482b69293 0x542011c3750045 0x149a0a8c4af00ea) (w 0x123c1f1494d8b7a 0x10fc439494f87f2 0x65c0c2869490e7 0x1e460ca879092a3)) (q (w 0x221e30d81af110d 0x114e25384530995 0x209a0a1c2fb0285 0x162c2c282fb8c26) (w 0x204e3b688128997 0x16cc4a9c7290569 0xbd4105495581c2 0xbd62fa85f10456))) (q (q (w 0x53614f814d0749 0x22a4abc1751005 0xb5c162803901fa 0x1a0414b4039811a) (w 0x50e0a1816a8117 0x1a0609b806b0905 0x18cc455c0ef1155 0x10942aa49598caa)) (q (w 0x163442b495b84a6 0x186c1cf882510aa 0x21562e082d706d2 0xe1a4aec0cf023d) (w 0x15c092495f82ee 0x258e2c982a492c3 0x126429b83010bf1 0x65c27a855f0716)))) (q (q (q (w 0x13b24b2c26b087a 0x162c23649678932 0x186449e49698c1e 0x25ae2a38558927b) (w 0x1dca4b6c17f127d 0x8b42a247738602 0x12c42fa496f880e 0x25ce110854492e3)) (q (w 0x234a4bac34b03bd 0xb5443d48d38b46 0x24f62da893c90f7 0x1d5a485c5b51215) (w 0x6e40a847578b4e 0x1a362d9868c82a3 0x1fca232c5a108c9 0x15dc44f47f38bb2))) (q (q (w 0x23ae2df88ea913f 0x222a43fc5c510fd 0x16bc2b4488b8c42 0x21560d988548ad3) (w 0xe320a6c3350299 0x16741f7438d8b42 0x239e13288e687df 0x252a483c5c1120d)) (q (w 0x16f445b494b8b66 0x52e0d0814a916f 0x9d613a820504ed 0x9de29585830a59) (w 0x1e3a295c6110fe5 0xde443f452d8b36 0xfbe1f883ee8f1f 0x8f20a5c33d0295))))) (q (q (q (q (w 0x14143d447f38396 0x2236058888c90ff 0x118c4bbc96f02ad 0x153c268860492f3) (w 0xa5a4bdc5790aee 0xbc3cb497d8b36 0xa5411982ef013a 0x1e9c15b81f70532)) (q (w 0xbe0ee85b104f6 0xbc0fb82110529 0xa62017c1dd04f6 0xbe13d802f0016) (w 0x11824bfc6130f29 0x193a4c0c45101aa 0xbc4159464f8b82 0x1f5428b498385de))) (q (q (w 0x261607081208fab 0x16562ec85c10b29 0x13224c3c0d508bd 0x1182329c6530cfe) (w 0xada33fc5af076a 0x252a4c4c0e70506 0x10e427a498b81c2 0x1a4c25186a6931b)) (q (w 0x26462a8860e931f 0x1b023d0c7a10d1d 0x1a4a4c9c695031a 0x264e4c981790306) (w 0x14be2de88090a5d 0x11b2404c4b10bf1 0x209a4cac5bf099e 0xdf43e0499786de)))) (q (q (q (w 0x36c262845e8f83 0x19be33783bc9333 0x1106223844107d5 0x48a223c6130c9d) (w 0x13ba4cdc0db02fa 0x138a4cec4f307e2 0x10ac3aa499f8922 0x268e23c86b49343)) (q (w 0x19c433e49a58e1a 0x3ae075845e8ce3 0x204231cc6270c71 0x10dc2ae467d8b6a) (w 0x269e31a83e29023 0xe1c1c5834d04b1 0xadc2b985169353 0x26b60e582989357))) (q (q (w 0x17643f885770be1 0x26c605986c8935f 0x8ae116822b02ad 0xb22430c2d310c1) (w 0x164c2c2810505ae 0x3c631580f09367 0x26d625f84bb0ce9 0xad24dbc76d0c1d)) (q (w 0x26e613d85b301c2 0x13b24ddc1cb03f9 0x10429349bd886e 0x19ac1de49bf8a52) (w 0x77443649c18cea 0x270e0ee87a690db 0x1d524e2c17b0245 0x16d430349c78a7e)))))) (q (q (q (q (q (w 0x7740fd49c98c32 0xb1c47f82c89397 0xf4e1da83d291ff 0x7ea4e6c5bd0c0d) (w 0x18d433749cf80ae 0xf6e1ed85348cdf 0x274615b85750fd5 0x23b24e9c0e708bd)) (q (w 0x1c943f548ed8b7a 0x9fc0ec472581c2 0xed441641d984fa 0x17e31c805e8fd7) (w 0x18e61dd80ef1089 0x209a416c1950711 0xb12422c5c106f6 0x1740fe49d5820a))) (q (q (w 0x1a2632b868893af 0x8d24ecc2910715 0x167c29c82358396 0x277624d84ec93b7) (w 0x18b213ec27d0529 0xe124efc65103b6 0x7744a549e184ce 0x13cc24d88b093c7)) (q (w 0xc2c2f449e589de 0x9941c249e78bae 0x15624f5c31713d3 0x12224f6c55d0426) (w 0x15624f7c5010892 0x27c629e85e707e2 0x248631084b11241 0x1a324f9c18f0fbd)))) (q (q (q (w 0x27d626080ed0e52 0x10d24fbc4bb0ea9 0x3bc3164435893e 0x18e60f0863881df) (w 0x145e11b823f0a2d 0xe143d381ef0529 0x27ee10d855e93f3 0x72c282802f03f1)) (q (w 0x21060cb8840805f 0x27f602580df0241 0x105620a840d0ab9 0x47a223c4d5088d) (w 0x28060be89ff81b6 0x7b2501c61303bd 0xdec0b8803b049a 0x1b02502c1a31292))) (q (q (w 0x2812503c6c31292 0x16f43ca4a0589aa 0x1ba422386d49413 0x8406546f98df2) (w 0x25e2010c63f0f02 0x32e0dd86210962 0x1b523c0c5d70bd1 0xe82327c6e90c9e)) (q (w 0x111c3724a0b84ae 0x1b9e36f86d10dce 0x32a191c65b0645 0x1e7c36d40cb867a) (w 0x21ae169886a8cb7 0x2242506c33f1121 0x283e16e80c5066a 0x115e06282d308ad))))) (q (q (q (q (w 0x1dda32dc65b0ddd 0xc1c3c0477785a6 0x251616b89448f03 0x284619b86210749) (w 0x283a4a3c9470ca1 0xda41644a0f8366 0x82a50ac2d71427 0xb241afc35f06ca)) (q (w 0x2c00881fc942f 0x1dde14287769433 0x104e20584130ab1 0x284616e81bf1421) (w 0x2852021c07f0085 0x17041674a158b82 0x1b0c19e86e89437 0x98c12d86508d87))) (q (q (w 0x9f6185827c943b 0x287e1a783550ca1 0x24ea510c56f0bcd 0xb7414f493b8c36) (w 0xee01d81ec9447 0x28960b884250c1d 0x289e2e083691169 0x28a60e2831b0525)) (q (w 0x28ae2e083690c11 0xede1db804d07a9 0x1ae228dc1dd0a35 0x15444bf465b8cb6) (w 0x39c1ee4a2d8b7a 0x6fc03e839e87bb 0x274078407d85ba 0xda442b88fe81e3)))) (q (q (q (w 0x1b92517c2850b82 0xd4432a465b8cb6 0x224c41585ee9463 0x1d541ab86529057) (w 0x101c11585449127 0x241a115c1570bf2 0xb4c14286130e86 0x1d0e29c882a880f)) (q (w 0x1822415c33306c5 0x3f41bd87490b1a 0xf8426449078b82 0x69c3a743df87be) (w 0x1d3e1be820a87c3 0x3ec043814302e1 0x3ee2bb8640810f 0xa520a1c06f0049))) (q (q (w 0xc3c32a46418ade 0x19042f54a338606 0x28de0c88692946b 0x5c251cc5050a19) (w 0xdf448e4a3b92b6 0x24e439686ac923b 0xdf44c8493986a6 0x151c30549918b7a)) (q (w 0x6740d28692947b 0x1b040d886948d27 0x60434846938d26 0x184c1988978947f) (w 0x290e06d89569483 0x54c039813d0415 0x47a522c33102ae 0x82a523c0db02ea))))))))) (q (q (q (q (q (q (q (q (w 0x138a1b8c37706e2 0x29260ef87f10846 0x292e2d387990be9 0x293606080c9000d) (w 0x293e258891d1481 0x293a528ca2d1481 0x2942527c61309aa 0x2040494a518962)) (q (w 0x152e2a5855c94a7 0x29561a8825d0711 0x82a52bc5c510c1 0x219a52cc3710f96) (w 0x256c0b748678972 0x1cfe308873e94b7 0x8a4b8c61d12e1 0x47a011c20b0f66))) (q (q (w 0xd0c41c4a5d81c2 0x314196829e9073 0x14ac2a288d2818b 0x12fc1dc845c94bf) (w 0x271e29e89c694c3 0x12a625484af07d5 0x1dba257c36f1215 0x103c2ad476f8b46)) (q (w 0x154c3074a638abe 0x153c2de897e94cb 0x29a624884b694cf 0x256e0b8895b0c1d) (w 0x1952535c23705e5 0x13544834a6d8c92 0x1f2e1ba87ca920f 0x10721bbc377059d)))) (q (q (q (w 0x20941d2441d86f6 0xee44d34a6f8366 0x10f42ae4a718776 0x29d613588ee94e7) (w 0x1fc2518c34d1461 0x29de2de855106fa 0x29e625883310e99 0x1d82191c2150645)) (q (w 0xcf44b84245848a 0x25c619e873a8ec3 0x77a53dc4810a65 0x29f62ec86070846) (w 0xe823e6c1930f99 0x64c4b04a7f912e 0x2086445882092c3 0x1a0a540c24f0589))) (q (q (w 0x168c3b046839452 0xa4c3b9838c8ec3 0x1f6e30687da9507 0xd8a542c42f0fad) (w 0x1dac3a5839f0442 0x15523b5c33d0366 0x15444764a87849e 0x4f42ee87ec91db)) (q (w 0xcec1b188ec827b 0x8bc34145dd8656 0x1fb625585f48d07 0x1212476c1890d95) (w 0x2a262dd85d105b6 0x24a1bac3750e9d 0x1544198443f887e 0xaec13b474f9026))))) (q (q (q (q (w 0x1d3e1a2874e8577 0x9c6049824704e1 0x332409c3710cf1 0x554050813f1172) (w 0x67c2a18221045a 0x22e63198a328143 0xcc2545c04b0245 0x1e2a546c97914ee)) (q (w 0xdda1fec5f107fa 0x11042a0437783ca 0x2a3e12e8a328a83 0x3f43f8851d0e41) (w 0x28ec3c94a9186f6 0xa5251dc37b01fa 0x30c3f14a93838a 0xdde2e283768fc7))) (q (q (w 0x7ea54ac4950289 0x168c295404d809a 0x1f0627087c08a57 0x26224cbc61b132d) (w 0x16cc1ee49898b66 0x2666227899887bb 0x270a4dbc5c1136d 0x16c428d49c38b62)) (q (w 0x20762cf881c8a37 0x8a40cc5991031 0x168c52f4023865a 0x1fae2d787ea94bf) (w 0x18e2392c5b30e49 0x186c03e46398b66 0x21e002808680fb 0x293a517c2d1145d)))) (q (q (q (w 0x65c4784a4f8346 0x1dae30a876a91e3 0x290254bc5970bd5 0x17145484a418962) (w 0x1d0e2cc87429523 0xd224acc5b312b1 0xfa4043434985ae 0x8d62d08234810f)) (q (w 0xbd23bfc59d0efd 0x2612516c1df145a 0x25cc1d24a9980ba 0x163416749738be6) (w 0x216c52c4a9b8b02 0x153c439437186e2 0x3402f485b89c2 0x47a439c1fb03ee))) (q (q (w 0x1a242a64a9d8312 0x1a2609f816c8a9b 0x1aa254fc1c90531 0x20a2550c18f032a) (w 0x2992197c5a7065e 0x10fa414c4e106fa 0x1f6c404443f8106 0x12c42d3897702ae)) (q (w 0x2a2438945a78686 0x20260e58a828fb7 0x153c1df82bb14f9 0x14ac2fa84ab07d6) (w 0x1b2447985c50bb2 0x1b8c3bd83010622 0x1c4a15dc29b0e26 0xa6215dc2bb0c22)))))) (q (q (q (q (q (w 0x11643ed477b84fe 0x1c223edc4e50536 0x6543ed86111152 0x88c38942bb8576) (w 0x72c4eb87008447 0x1b8c111870984ce 0x14c438442bb8576 0xaee15d86e30e26)) (q (w 0x1ad20f1c02b03c5 0x23ca15dc6ed0576 0x1bb437a861f05b2 0x43403180428fb7) (w 0x1f6a4bbc1e90786 0x299615d829b0a62 0x29f2541c4990f5d 0x11642424aa386d2))) (q (q (w 0x299653284e5154b 0xb6438788210249 0x222c34f48218dda 0x12c44044aa7830e) (w 0xb643878aa70d92 0x1c7c37a88210dda 0x299411186e30bc6 0x12e432742bb8576)) (q (w 0x1c7e25c8a268c9f 0x1ad239dc5dd0e75 0xe2a15dc7130576 0x8fc4fb4805900a) (w 0x14dc24c855b09de 0x17cc2fa8433085e 0x8342c6857f01e6 0xbbc06786790592)))) (q (q (q (w 0xc04416811f0696 0x1bb42e282670716 0xaec2e4837f05d6 0x36c32784ee9043) (w 0x1c7c277464f823e 0x2024370464f8c9e 0x27de31a88b08e3f 0x10bc337845b089e)) (q (w 0x1d4c39d4a6589e6 0x193c24c871f1012 0x1a0c195464f9042 0x1a643e783010d86) (w 0xb9c2cd896113fa 0x193c36986e90dbe 0xaec2e4882113fe 0xe8409e88968c9f))) (q (q (w 0xd9c34f86c9067a 0x5cc46a86d9027b 0x1a0e0c5819302fe 0x1b4c34c86c30f9d) (w 0x62c34186e905ce 0x193c0ca817f0326 0x27da0c9c2bb0b92 0x13d402880d50976)) (q (w 0x27f4092811f09de 0x12fc4a7855a8c9f 0x9741c48a65047e 0x18d431988051466) (w 0x27f437186f50c9e 0x47c06a812500a2 0xaec28885ab1152 0x1eaa327c1930c2a))))) (q (q (q (q (w 0x28cc12c8389046e 0x96636f88050606 0x2352341c279059d 0x64e32781930c2a) (w 0xa5c1af81e50d05 0x1714180833b0656 0x64e0c986b48c9f 0x1c3c341c4470db1)) (q (w 0x2a3c1c446c381b6 0x64c36146d3870e 0x14431982588d87 0xa406a86c30dd2) (w 0x26ea12cc125023e 0x64c37c86c384ce 0x1b9c12c811b01b6 0x1b7e0c985e301b6))) (q (q (w 0x20c066840907d5 0x24c09f813b0142 0xd14039815502ae 0x1bc13888ae8143) (w 0x204c0868107000e 0x1b6436484b10142 0x1a7c50081890892 0x5cc38786f50e02)) (q (w 0x1184208866e8143 0x5562ba827f0e52 0x96417581930141 0x48402b805d008a) (w 0x28615d85c90dbe 0x4fc0b284410125 0x28605086ec82cb 0xfaa12cc08302e1)))) (q (q (q (w 0x1a0a138c4a7095a 0x26ea13fc11f01b6 0x193c204c3a104ae 0x1b641b386210b36) (w 0x1b8c06780db0236 0x5544d6411b82e6 0x46c090805d00a2 0x1c3c2cd89fd04fe)) (q (w 0x64c28885ab0dc6 0xe92050c0a10576 0x1bb208dc39f048a 0x982050c6b50142) (w 0x12c436441558406 0x1bc0d181648327 0xc1418a865482cb 0xc2418d86548407))) (q (q (w 0x184c26a8a2c848b 0x1b440c985d90b7a 0x246c5008a9d0dca 0x8f2130c75301c2) (w 0x3842d9827b1182 0x18542ee85fe84ff 0x15c34b82610dc2 0x261408f817304fe)) (q (w 0x38415585c905ce 0x83c1c542618142 0x26e2107c30f0526 0x16844d6427f86a6) (w 0xc1638486f48577 0x246c387431b88f6 0x284389831b01c2 0x1c4a18dc6f504c2))))))) (q (q (q (q (q (q (w 0x2a64380444984c2 0x12b6224847b0142 0x1c12258ca990141 0x29f41f5464f8446) (w 0xdbc341c4b30956 0x5fc36c86c90e76 0x187c2db811f0316 0xa6c07084b10c9e)) (q (w 0xc6c22480a104c2 0xaea130c6e3095a 0x1ab4050831b84f6 0x6ec08d40a184c2) (w 0x112606586c884c3 0x55c037813b000d 0x37c54544ad82a6 0x12c60ed800081bf))) (q (q (w 0x9820e2c1c512b1 0x7f2130c33d0c42 0x64c130464f93b2 0x1f6c16c8531090a) (w 0x1b2437685a30dea 0x1a5e3f683ea84c3 0x287a0e2c27b0389 0xe2431686ad861e)) (q (w 0x6e44f746d18716 0x11c22e869f0972 0xe22023c459005a 0x18b4133838b0d5a) (w 0x36c0be899b008e 0x1b640d18a8c808f 0x64c22486f5008e 0x2a4364870f0c26)))) (q (q (q (w 0x28405680b50166 0x12c11b88b8808f 0xe2c14881fd03ee 0x11262a1820a8523) (w 0x65413382910711 0x1022148c0ad016a 0x18540d0813d00ae 0xdec14886f50bba)) (q (w 0x2a1209ec0b30d92 0x48c279899d005a 0x13042b3899912da 0xca2204c0db02fe) (w 0xb9c37a869f0c2a 0x1bb407082910f9a 0x16ac20486d9027a 0x2cc2f187130d92))) (q (q (w 0x11e02380a1016a 0x19f209ec17f0c79 0x138a148c54f09c2 0x1a5a204c3e507ce) (w 0x29dc14883310a56 0xa4630885d90b46 0x1724111863d0e01 0x1b2414886d902fa)) (q (w 0x12644b642238166 0x984111874f0bea 0x17642d184590556 0xa4436c80db0c22) (w 0x11c05080b30d92 0x1d8413f86f48447 0x12ac39d42618bb2 0x1a341a586f51492))))) (q (q (q (q (w 0x9ec36c84591372 0x1b6411186ed04c2 0x2cc36486110522 0x11c2db85a30142) (w 0x2861808782808f 0x117a111c0470dc5 0x18ec05c4261889e 0x4414a40b98c4e)) (q (w 0x11444e9427f8172 0x138e0cf8a448523 0x2e4078845108bd 0x189e13389f281e3) (w 0x1ad231dc18f0f05 0x1fc04942238446 0xd7e1af86788cfb 0x91405780b70c65))) (q (q (w 0x19e602d8746848b 0x19ea34bc27b0cf5 0x170455146ad8602 0x14260e785088dbf) (w 0x9ec370c1dd056d 0x1b9e07089188dcb 0x1be63f5883708b9 0x2022382c0ed13c5)) (q (w 0x2cc52e47098152 0x1a8c21c87068e3f 0x1a8e0ee87ea8873 0x1b92383c0ed08b9) (w 0x16ac4a9472981c2 0x1f3e07087cc8ec3 0x1f6e2ec837d05e9 0x9ec11a88310cf5)))) (q (q (q (w 0x2016059891a8fdb 0x77415b85750cfd 0x77415c89048aeb 0x13e627c860a8cff) (w 0x14360e683a90a19 0x14b202cc18700b1 0x3844e848138166 0x2082418c1dd1043)) (q (w 0x113241bc1dd076a 0x16bc418488b9116 0x1ca62d787289063 0x1bb2457c3011265) (w 0x134453348b98b82 0x20de2d988369183 0x26a2017c1dd005d 0x128427a48d58406))) (q (q (w 0x24ce52a88d48943 0x24fa15cc2b90c15 0x8a400b493f830a 0x69c1d04017812a) (w 0x634348422986de 0xa4405c46918d52 0x6f416b83a2929f 0x256611f815492a7)) (q (w 0x12824b0c0a91531 0x19c425244a18866 0x19c60288900894b 0x1f0a459c0511165) (w 0xee41b547c380a2 0x1144230499b8a92 0x13ba230c9010c6a 0x7da4d4c4bb093a)))))) (q (q (q (q (q (w 0x22c2289c5130392 0x127627984ef093a 0x24ca13fc27f0a59 0x39c07749338ce6) (w 0x3be30a866081cf 0x14b2330c7db0c15 0x113c25249ad815e 0x274e1fc84a493a3)) (q (w 0x276605a80ad0c69 0x9fe13d859b04fd 0xd441a680550389 0x270c4e5898903ee) (w 0x5f41c449e383ba 0x27f605482ba93ef 0x132a101c88d0405 0xb3a265c6130fb6))) (q (q (w 0xc444af47db821a 0x261e228898692bf 0x62454e888d11a9 0x36c0ba8122911b) (w 0x27fe1f689c091ab 0x149c29480410791 0xf260c487828083 0xbea293c1e90fb5)) (q (w 0x19ea17dc5d90b7a 0x1e0a33dc2bb048a 0x141c0fe47db8622 0x10dc13388950f3a) (w 0x107e20f85548a0f 0x162c54d88dd08d9 0x162e2e086090c16 0xfec27d84930969)))) (q (q (q (w 0x13ee04c8157029e 0x7da26cc2d909b1 0x75c4ef48dd801a 0x28b61a989f693bf) (w 0x22b2519c5390ab5 0x9ec05680b513be 0x16042c382fe915b 0x160626a890285ff)) (q (w 0x1d4a125c24b1079 0x1a7c13583fd0fbe 0x129c2ed86c90dea 0x20f606c811e87fb) (w 0x15dc3a9888112bd 0xd4c45c81de9103 0x1d8c30449038696 0xc043c686f492bf))) (q (q (w 0x47c05489790196 0x1134237870d01b6 0x5ec25383e707d2 0x113627f86b50d3e) (w 0xf8c06880d70c69 0x1bd4135895e89ff 0x129c22685010376 0x1ad434f817b0bb6)) (q (w 0x1c3449c86ec889b 0xcf437a85bf0b2a 0x16142c385f50602 0x1d7c22685770b06) (w 0x23aa226c5db094e 0x2422c2c14914a2 0x3340018019011e 0x25e41028221045a))))) (q (q (q (q (w 0x114c2c284630a8a 0x1b6422681b913de 0x5042e483e707d2 0xe2ed84a70ebe) (w 0x4fc24b857d0995 0xe2ed84a70006 0x5cc0c389ef0d3d 0x111c37640198d6a)) (q (w 0x1b6400c871f019b 0x1ad437186c91486 0xc2e484a70e1a 0x6b402b869e8283) (w 0x61c49780cc830f 0x61e4818386819b 0x33428089ef07f9 0x1b2400c81870db2))) (q (q (w 0x1bd400185c90d6a 0x23242fa83010eae 0x176c25385e30282 0xd2c2ab40198e1a) (w 0x1d4c2fa40cd870e 0x33606683010622 0x1bb436c80d91005 0x17d42bb881b132e)) (q (w 0x51a0a0c7590dc6 0x14c0458293042e 0x166c40181250052 0xc04195822f0166) (w 0x1bd43ac86e30282 0x265a029c701019a 0x1b6437a808b8b7e 0x1b2402981750312)))) (q (q (q (w 0x11bc22981390d6a 0x129c2ed80030032 0xfa416b888a8007 0x25d4396401987ce) (w 0x11cc38689970db2 0xd5c0e240538dc6 0x336239870d0e5a 0x1b642ac854701dd)) (q (w 0x8bc05b80af019a 0x14dc29682950d92 0x17c4180833d0656 0x9ec02985770bea) (w 0x1b8c2cd80190dda 0x1bd428087590852 0x129c23e84e50ee2 0x1c4200cc0030bb6))) (q (q (w 0x1efc4f185471412 0x64272874704ce 0x140421484730e1a 0x14e25380030352) (w 0x17c4330853712d5 0x10a42ed80530ea6 0x129c00181a90a02 0x1cb43a9878a80a7)) (q (w 0xf9c02986d906a6 0x11cc38685db094e 0x2902029c0190006 0x220436481b50e12) (w 0x77c36c837905ea 0x101c2e084470dc6 0xc00c80530dda 0x27ba001c4a70bb6)))))))) (q (q (q (q (q (q (q (w 0x5f434a4019835a 0x5ec34d40538322 0x118a029c0530daa 0x290c36440b78676) (w 0x33637186b50db2 0x1eaa09cc4cd1455 0xe8412b88bb03b2 0x28a438883670602)) (q (w 0x88c06682930532 0x1ad414781cb0166 0x5061688884819b 0x16ec16c85330ba1) (w 0x188414d871308f6 0x248406686c8828f 0x16840e586690a6e 0x1b8c1118711028e))) (q (q (w 0x21c2066c6210282 0x6ec31f8021013e 0x15c08e4021819a 0x36c0e0869f02e6) (w 0x1b8c05981af0db2 0x3340dd86c90042 0x250438640218d6a 0x18bc16340218042)) (q (w 0x15e02b89c4819b 0x8601081bf0691 0x288208ec5bf12fd 0x15842f741418ac6) (w 0x11a41e641478bda 0x153c1e2894c82f7 0x6b618f8812830f 0x6e6091800b023d)))) (q (q (q (w 0x16cc0f083bb1041 0x16fc2678a0283c3 0x8b62ec85f8842f 0x3c2149c31d1525) (w 0x126c1f140f1929e 0xac01685188533 0xe2219dc8990246 0xac3cb43cd8cb2)) (q (w 0xac40dc81230502 0x16b423583cd056a 0xf9e08b89a4879b 0x1f821fec3b50df1) (w 0xb1c165876d0252 0x61446b42cb850a 0x21d2203c4c10f12 0x147439887e10eda))) (q (q (w 0x113614281e903ca 0x1c44260828507f9 0xb2c2038a89089a 0xb6c2dd841d0db2) (w 0x11fc38785a5050a 0x172439c83e708b2 0x1bd2165c481022e 0x245c3c443fd922e)) (q (w 0xb0428e8606880f 0x101c2e842c18b1a 0x1c5416586e30b76 0x1562203c2db0ede) (w 0x15ec05185470a72 0x10dc3b78715080e 0x172439c847f0e1e 0xe52051c2db022e))))) (q (q (q (q (w 0x87c10587b305ee 0xda43c783a3073e 0xbdc47b86f485ef 0xe5607e812b0db2) (w 0x2a44203c8f70db1 0xb12226c9170e2a 0x1bd450a83690582 0x28c2e58395089a)) (q (w 0x1ce44d2870f086e 0x45c2dd85c908fe 0x28e16586e305b6 0x8042f585d5138d) (w 0x245c38a42cb8946 0x12e43f543958dea 0x99c40885470c1e 0x1b6420e837b0b1a))) (q (q (w 0x10dc2dd81d511ee 0x1ce40518711134a 0x11fc38781170b92 0x11343908406889b) (w 0x1ce44d2843705b6 0x11fc38781170b92 0x27242118a86880f 0x2854162858d1216)) (q (w 0xb6c20386f506d2 0x17dc39c44078146 0x1b6426080cf022e 0x1724082870d01fa) (w 0x1c3c20380a30e22 0x1ed448240a388fe 0x290c3648a7906f2 0xed448b87150b46)))) (q (q (q (w 0x15a2203c0a30d6a 0xdec26a860b0a8e 0xed430b84070db2 0x1b8c2998346880f) (w 0x144430b83cf080e 0xb642dd88fc880f 0x1ed4485444d86d2 0x1bd41b4844d0b1a)) (q (w 0x1172203c3b5080e 0x2a6a1d7c569075e 0x1b641bd882711f6 0x16ec20380cf01b6) (w 0x101e30b80a30d6a 0x1b8c26c87dd0de9 0x2a6c3f3858d03aa 0x36c36c837b104e))) (q (q (w 0x28c35a85bb019e 0xbdc2e8444d8c2e 0x245c37a82d9035e 0x16ec1bd88270af2) (w 0x13e417b44538c2e 0xb6442485d10a3a 0x16ec2bc89170dea 0x20941cf44698c2e)) (q (w 0x245c37a82d90376 0x154452186c9092f 0x1ad42dd84690c0e 0x1c5422986d90c2e) (w 0x11a6051828f0446 0x125a1fec36907f9 0x255c30386c90aa2 0x1b641fe84690b1a)))))) (q (q (q (q (q (w 0xa3c111871508a6 0x185c05186b50b76 0x27c08a43fd889a 0x1ecc26a87e1022b) (w 0x79428e89cd0c16 0x16ec3f3887b058e 0xd1c16a85a5050a 0x5f43dd41e58c2e)) (q (w 0xda41bd86f50db2 0xff437181e50696 0x1c4405186b508b2 0x6dc36441e5880e) (w 0x101e16c86f487fb 0x11641e781e50909 0xc4c14a41e58146 0xe12229c597089b))) (q (q (w 0x133c08e44698626 0x125e1338a32823b 0x25a2115c4b30455 0x5c42df8421084a) (w 0x13b40af84f48843 0xf2e1e5846c82bf 0xf22253c05d0a0d 0xd9c16744cb8632)) (q (w 0xdc2167c5c70222 0x137c23643678222 0x136629e85e686e3 0x249227cc499152d) (w 0xe92283c2850fb2 0xe7a1d2c39f0ed2 0x146630583a310fa 0xe322a2c073029d)))) (q (q (q (w 0x73c320438d8a72 0x73e2d0881d063a 0x1f322b0c56f152d 0xf4424456381b2) (w 0xf614282d110e2 0x15a607b8101000d 0x16161ee89b90001 0x2ee28285170175)) (q (w 0x1e32031c0630cf9 0x72c3bd4517832e 0xecc3394595815a 0x176e24f84f48b43) (w 0x6dc04c841b0121 0x17b60c587ae8837 0x7da2f8c26d1049 0x167c22645f784ce))) (q (q (w 0x18be2d986e0889b 0x285a234c26708d1 0x84c1c5463f8f5a 0x2940a742138436) (w 0x124c0a24641813e 0x196618589de828b 0x1e6c14980ad016a 0x9ec2cb82b7047a)) (q (w 0x114e13d84528cc3 0x19ce0c684a31319 0x23a33ec3530e59 0x203c303408f84a6) (w 0x1a6e14089de84a7 0x1be60d9888914dd 0x17c641785f1108d 0x171e08885c708d9))))) (q (q (q (q (w 0x183a047c425011d 0x10f4278442594b6 0x6ac040801689e3 0xb0c236401784da) (w 0x67c1b342c38b26 0xbd4128879486cf 0x130a128c5d90c12 0x111403142f58856)) (q (w 0xeae00783aa80c7 0x10ae1aa834f0c61 0x1c2637a83190d91 0x149a297c5e10a5d) (w 0x5f436045278b8a 0x1d6608088588b8b 0x1d7e14287e10f61 0x1d523bdc2d71185))) (q (q (w 0xe1c2f7823307e6 0x7d633381f50716 0x16cc016802b0fe9 0x2de2a180b68057) (w 0x8ce0d382dd0735 0x150e45980df0c59 0x7942f7c4710e19 0x13cc24d89a08ccf)) (q (w 0x723c6c99d09de 0x185436f479788b2 0xfe01f817a8dbf 0xa420bdc1b10fc5) (w 0x177c09c42918b66 0x1eb62cf89e68273 0x266a3d7c5b31155 0x147c16047b18b5e)))) (q (q (q (w 0x108627084208583 0x14ba149c59f0525 0x1764115451f8b12 0x14be2cf8a348457) (w 0x26aa2c4c17f11e9 0x67c25647b58b62 0x1eee30d8928895b 0x1efe2ea848f0bd5)) (q (w 0x1cd232ec65d03ed 0xad239ac59f063e 0x18a178c2f105de 0x188c1cf406380ea) (w 0x13623f0c2df066a 0x60c47a43f587ea 0x67434444d9887a 0x15443d947e389b6))) (q (q (w 0x1fae0f688488fcf 0x1fd608082f710ae 0x2112154c2a90fc1 0x4fc21247e18c2e) (w 0x5cc46b44258bbe 0x25620280949007 0x8f2014c0290055 0xae2cd879b048a)) (q (w 0x18d4122c9b50939 0x2382202c0010c5a 0x15f44b1480f8af2 0x174409587f49027) (w 0x4ae50a86190b82 0x169416f86230551 0x492154c1bb066a 0x176a2e8c11f0ce2))))))) (q (q (q (q (q (q (w 0x12ec1f185db9162 0x15721f1c9e5097e 0x1e72338c4ed10ce 0xc1c1c347f5886e) (w 0x97612e882c9043 0x1fde2d987f70569 0x12d2417c85d11fd 0x13d2422c3e507d2)) (q (w 0x154412a48478946 0x21662c8894890af 0x183a09cc61b0271 0x1892292c46d0a4a) (w 0x7d427a48678bb2 0x21d60dc8a7083eb 0x127c27683f30bcd 0x36c4c3887490fb))) (q (q (w 0x21d6260817f0ace 0x7f2318c3510c61 0x21a440c00f002a 0x2441ff844b0832) (w 0x21e03f8061012e 0x14b204bc1d70cb9 0x1f6437143ff863e 0xe26680028833)) (q (w 0x1ed2225c3370dc5 0x9bc1d0465d83ba 0x177c30448858666 0x1a6a445c5bd1113) (w 0x1f1c16442838506 0x20340b9805d06d2 0x203234dc5c10c32 0x170430c84b91006)))) (q (q (q (w 0xda434d858d1216 0x1f1e26088168d37 0x12ba401c6d90d92 0x1b8438844af89be) (w 0x9ec02380e10b66 0x203614786ed0e1a 0x1b8613d85b10dc1 0x19862d681cb0cc1)) (q (w 0xad417882370645 0x226c14f4237856e 0xbc619b835b0e82 0x1cd418f84a30ac1) (w 0xb443a866e8647 0x159c279899d0816 0x48c2d584c11222 0x1b8a016c17f0372))) (q (q (w 0x42c00342d185a2 0x26c4371410b8226 0x15863d687548817 0xeaa2b3c4a30d91) (w 0xeae3348a3907ee 0x1ad2337c3f70ad5 0x136c34447358146 0x205e266888a8d13)) (q (w 0x17b243ac1e50e01 0xb6435845ed8946 0xc5c32b489985b6 0x22ae02d89ba9137) (w 0x1bb423d86670e01 0x182c0b181148ccf 0x212417b851d0a0e 0x24f401e83690f1e))))) (q (q (q (q (w 0xa1416a88710c32 0x58e1bc8842822b 0x1c2a17bc3651085 0x1c0a283c7b9094e) (w 0x1b8c2838223094e 0x245c11186be894f 0x1c52283c8990d6e 0x1c343718917008e)) (q (w 0xf8a28ec2d505b6 0x17441f1478f8c6a 0x147628e86ec8f73 0x1474203c4070dd9) (w 0xb5437182db0a0e 0xb6c35a45078dda 0x153c30242db8dda 0x17d425583eb09ba))) (q (q (w 0x18442ec874f0a56 0x168c28386ed0b6e 0x102c3be86c88a0f 0xb5437184070a0e) (w 0x1b8a16dc2db0dda 0xb6416d82d5072a 0x186441a42db8dda 0x81413c82bb0816)) (q (w 0x1a6c50982070dc6 0x1c04438835f0b6e 0xb04479435f88ea 0xda43ae82c50afe) (w 0xd7c4d142c18c32 0x1b8a1afc6ed05b6 0x26ec3714395803a 0x1c0400e826700ba)))) (q (q (q (w 0x116423a835f0dea 0xc14371435f9346 0xc1623a89a30f2e 0xa1433182f70fb1) (w 0x141e2338a26880f 0x7f41188033128d 0x10dc02e83d70ff2 0x144438082318396)) (q (w 0x1c54345830b063a 0x1b8c4d184750a0e 0xd7c0858305080e 0x8c2182c6ed05b6) (w 0x1444345830b063a 0x1a9c37e85f08463 0x2cc36781a10f9a 0x10dc2c486dd0dfe))) (q (q (w 0x45c14780470242 0x1bb42e4870d00ba 0x45c253823105b6 0x1bfa1afc28f060a) (w 0xa3c38680470582 0x1bb41af80cf022e 0x45c253823105b6 0x17c2118c28f060a)) (q (w 0x1a7436381b70c32 0x1c2c3458883063e 0x8c43798703008e 0x1bb408b84a70396) (w 0x8c6147830505b6 0x1cd2160c1bd1015 0x88a118c6ed0462 0x1c321afc7150902)))))) (q (q (q (q (q (w 0xff41cf43d7860a 0x1a2c34f8301063e 0x1bd43c4888306d2 0xb6c0e589170e6a) (w 0x8c41eb835f0dda 0x180413b4231851e 0x29340f4887b0786 0x1e0c18087090546)) (q (w 0x1bd42988195068e 0x28c0f281150e02 0x79614285a50e6a 0xa142d2812b0229) (w 0x1f940f28714822b 0x12043fa87028257 0x1c6400e85390d6e 0x1f9408a812b0dee))) (q (q (w 0xb6c18282310dc6 0x16743d041158dda 0x5140a7412b8a72 0x199c08a870e83cb) (w 0x8c643a870c822b 0x9de25584b307d5 0x98216dca4d0d91 0xd4412e42618976)) (q (w 0x9760ca83e30cae 0x1582182c34d1041 0x11fc35a4347903a 0x1a3a1ebc70f06bf) (w 0x15321fec6090ba6 0xa0c158440786a2 0x153c48f4283856a 0x129e13d89f888ff)))) (q (q (q (w 0x9ec04b87af0cf5 0xc7432c44ab8396 0x12645078566863b 0x12ae2d984aa8967) (w 0x14ac098c13112e5 0x168c19b82f10bb2 0x1b8a19bc2e30c3e 0x1c5436483370956)) (q (w 0xcde37a8115134a 0xb8c38a85a30ed5 0x173219bc6f5066e 0x13d2283c5ff1056) (w 0x21dc477451d82e6 0x141a2b0c5390d3e 0x12cc28e85610f12 0x1bd419b843705c6))) (q (q (w 0x1e242ff44b387ae 0x1a7c43b88aa8a3b 0xb8c34583010a3a 0x200a28ec3370dea) (w 0xf5c28e81a70366 0x1b8c37a833707ce 0xcde35a87370966 0x216a259c3cf0e71)) (q (w 0x172425943bf877e 0x14743fa86b28a3b 0x162619b83d70a72 0x23da170c2e10dc5) (w 0x72c22645cd886e 0x1fd439b444d84f6 0xcdc29c858907ae 0x17c630882508b13))))) (q (q (q (q (w 0x1b222ffc6c3066d 0x89c27a8839031e 0x292c10588d30932 0x173436c8a770f32) (w 0x1b8c3c2832f086e 0x18442ec833707ae 0xcbe2c487150e02 0x88413b80830121)) (q (w 0x234c52f85f512de 0x67434f8a770662 0x1b24022805b0db2 0xf5c31385ff0b9a) (w 0x18442ec85a3066e 0xcbc2c487150e02 0x24628e86b5134a 0xcbe040837d02dd))) (q (q (w 0xcbc011832d0a89 0x8a060c0c10276 0xcde197814f00e6 0x65418288e704b9) (w 0x7600e809084bb 0xff2182c8cd0d8d 0xd2c1c0861709aa 0x3842db85850246)) (q (w 0x17426581150122 0xc404883b707af 0x24408a8a990a72 0xea41eb80908063) (w 0xea40ed81ea8753 0x28b436c80311532 0x99c04881150b3a 0x6242d386c88063)))) (q (q (q (w 0x64c43143a982e6 0x76c0eb83010406 0x7f40fd838b0386 0x1c3a101c0a90752) (w 0x80c54c43a988e2 0x99c01887150c3a 0x45438686e300ba 0x1c3c23d87010122)) (q (w 0x1e52018c3a90dea 0x1432101c54f09ba 0xede15a82830ae6 0x1c0436489610551) (w 0x1c3c01886e308f6 0x213a154c1150122 0x16441943d78762 0xb7c380805d11aa))) (q (q (w 0xc4371862308f6 0x45404880e10e1e 0x1c3c238870d0552 0x76371801d0063) (w 0x13940488117154a 0x277202cc3cf0062 0x260c19242a98976 0xa0c29f814087fb)) (q (w 0x97437a4141856a 0x24f408a80910062 0x6dc18244bb8dc6 0x239434e84c10a0e) (w 0x173c12e86f30f9e 0x1b8c25d85310b96 0x454048803100b2 0x1c0423a870c84bb)))))))))) (q (q (q (q (q (w 0x97602c825d060b 0x9dc24689330d91 0x10cc21783bf07d6 0x14ac47884f50d3e) (w 0x1b6453b87991496 0x1bd44fa81950dc6 0x24402c83050062 0x45c24285d9022a)) (q (w 0xc14018845909ca 0x121225dc09100b2 0x184425d893d0a62 0x13943718091022e) (w 0x1c5418284590062 0x102202cc05904ba 0x29dc00e878b08b2 0x18442ec82511496))) (q (q (w 0x97402c84990e2a 0x1b8c2d2803109ca 0x12441f5401d8b6e 0xa3c023870c8063) (w 0x11e0488117003a 0xa3c13b840b0575 0x80c048811504f6 0x7402385b70c22)) (q (w 0x1bd4180889c80b3 0x1c3c02c873b0bea 0x11c23886110bb2 0xada023c5a30122) (w 0x7202cc295063a 0xc1407085b30f7a 0x80e08a8091079e 0xaea12ec31d0d2d)))) (q (q (q (w 0x2b415d4295816a 0x9ec101829504ba 0x11c38a8091022a 0x9ec02c4203803a) (w 0xc6c08a40598b3e 0x976048801d0166 0x45218dc0470e29 0xc6c37a801d089a)) (q (w 0x80e10187008637 0x68434f85630db1 0x36409e440b836e 0xe8444b869e827b) (w 0x17842a888251106 0x233c257836f0c16 0x1b24205813d0db2 0x7430c81cb0406))) (q (q (w 0x97418d8091022a 0x16209ec70d0752 0x16cc13d82950b2a 0x740e5859f01c2) (w 0x1c5409e8091022a 0x62451b401d808e 0x16600e8710808f 0x18c2048c1dd0bed)) (q (w 0xcd43714115869a 0x80e16f86e2827b 0x97621784bf09d9 0xdbc26f81090c51) (w 0x57439541098342 0x36c016415d82be 0x2892016c5ab130e 0x138412c429589c2))))) (q (q (q (q (w 0xb6260802c85bf 0x200218dc7bf0991 0xa2437143358b3e 0x20440b98a0a8513) (w 0x77c2a384b911ae 0x16f42ee86150fe2 0x1b6407683b68753 0xd2c1b1836f041a)) (q (w 0x15c41e887a8876f 0x1b8c22f845d0ab2 0x118c3ab80ed0a6e 0x1c3c4cb82710db2) (w 0x77c1d485470972 0x16f41db87f114fa 0x16ac30a85dd0bb2 0x135448e41df8b32))) (q (q (w 0xb7616e86e28753 0xede1fa843107b1 0x1b8a11cc2390481 0x7443714241867e) (w 0xa8615086e283a3 0x1b8a152c2a50dc5 0xa8c37142cd859a 0xb5616a86e28547)) (q (w 0x1b8a193c3270dc5 0xa9c37143338666 0xa7e14f86e2854f 0x1b8a19fc7330dc5) (w 0x2fc37140c98192 0x31e06386e2817f 0x1b8a169c2d30dc5 0xa1c3714285850a)))) (q (q (q (w 0xbae14782ea850f 0x1b8a173c28f05cd 0xd0c371429d853a 0xf463e886e28687) (w 0x1b8a196c32d0dc5 0x212c37143f590e2 0x10c63cf86e28817 0x1b8a1a0c3410dc5)) (q (w 0x217c371444d8f32 0x8261478208890b 0x1b8a248c89f0dc5 0x1a1c371414b8296) (w 0x12ee46486e2895f 0x1b8a264c8a30dc5 0x1d04371438f871e 0x147641986e28a1b))) (w 0x1b8a298c7790dc5 0x2244371454590f6 0x161647186e28ae3 0x17cc2f90dc5)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1918587496001439842308),(1,1153060607929049209),(11,515044718680813029445344657553),(12,5192910944804581875748040850210961),(14,2040039),(16,139103321989303),(17,815247201609703581),(20,47832446869511),(21,36572035423906712019771398),(22,37783396411919996863897625),(23,63778587074613),(24,122610379243724),(28,62266801009150399167463567),(29,126455515504783),(30,106115154485383),(31,126457260597399),(32,609138438975003871660595593416),(33,59847953106111429574983815),(35,702640711069343769),(38,40135395950599),(41,864777999537676313),(43,17044108132369),(44,2039910),(47,21761550277852453192908804),(49,61964864567030738534408327),(62,8301904131263621701780),(67,4543754980432328064379527609065607),(69,1126023616330735775),(70,113260906021007),(71,131402243891334),(72,56629211357220),(74,66800826302577616448790670),(75,531454995955310628),(80,12684107808),(81,16711606425),(91,9445872497405053116589),(92,1033125766064871882756),(93,531481385241010208),(95,84122639949876),(96,67102061430629964144861329),(98,6789217066326187810969),(99,84122639835188),(100,86321663090740),(101,1139534413736157332),(102,5192905983371837441557511305314479),(110,1787959290313760772),(111,47830903496711),(115,1787976884513071108),(117,4353854987594685997063),(119,1139541562508189855),(120,2393557092253526268894048925302788),(121,626473226744986171454265884704),(122,84122774044702),(125,1112492474403037332),(132,968380033428332691),(133,118209782145156),(138,1751935993403334700),(141,633901773675207332047424520352),(142,139104194666711),(149,8389099556),(152,42540427933790803450366594580787437717),(156,123709756547255),(158,106115556941876),(160,37783285708923811433463812),(161,59243416400319521383055493),(162,995397782834733202),(163,68726725247036),(165,633901771793504309846450774068),(166,633892100386920383311192031389),(168,8301958157414907936913),(170,2324550991755692310558),(174,2393564522313901250874321855062047),(175,436899746759041055),(177,1040432681274720431),(178,557121078272726585324201902213),(180,7121159369465303056526),(189,8117414155484079988869),(195,1044962122311327951),(201,139103322218524),(214,4612230984222426505241),(220,17593863946245),(226,215419098289421144135032782852),(231,8389042221),(232,95118829854772),(236,3800267998004917886980),(239,76473081355648603488067639),(240,463918594066161671),(241,10847144912193109417993),(242,4482878044082744748514611005898892),(245,40135395950617),(250,2535588431865418743148354831089696),(256,563013731270221853),(257,136902151184436),(260,1135011021691519029),(263,292763115857379348),(265,59927746158624),(267,139103322169534),(273,1139537711398584407),(276,9445602263833278406809),(277,76473561025074554004021396),(278,1139544861982818492),(280,136903560593591),(281,58337681405930114869616793),(282,7248601141),(283,2515310964047142346650864492707862),(284,292187097019033137788999819302),(286,544965795038658580),(288,103915459944500),(289,1139531116677685405),(290,123325043858895551496192029),(293,9445602261634188107936),(296,9445872511701321760988),(297,633900867054507998530906620048),(300,67103020796430335752716433),(302,53332488675407),(304,531478088451285014),(312,139103322218702),(314,12886352016),(315,139103053660317),(318,563013729055580196),(319,299599625423736800246283517958),(321,4353710854811873886212),(322,12282388532),(323,12550823988),(324,12013690932),(328,51682885427219),(329,68723033915437),(330,75566940456348175727583382),(332,15053106167432971141196),(333,16980549752),(334,103916265316404),(335,846777896022474804),(336,9002857885867223318580),(337,9002857885867223187508),(338,9002839868169239298100),(339,9002857882567748780084),(340,563003285842878544),(342,2361467000100271521822),(344,34088551759894),(348,9445804944500086587414),(349,3557179412),(352,62871263752303636082950277),(353,74357129229051205103542439),(354,855785096552431766),(357,309520072691940993088365117469),(358,828757449729155124),(359,7932969247040450379935),(360,106115288719412),(361,101717107744820),(362,136901614297140),(365,99515802632220),(366,106115288473652),(367,7637807818416556523665),(368,9187325323304106098740),(370,1116998273120780341),(371,1116994424628510773),(373,1116998273120534581),(376,9335151485721333112980),(377,2361467001749538963486),(378,436892599463444511),(379,8523265057949247488175),(380,8043649714779698905140),(381,1139537714418794655),(382,1153056759436763291),(383,9113547359708362563741),(386,16710811720),(390,1126030763626258622),(397,866595810711706172487977369630),(398,37781182613461273455771652),(400,9224480044421651202096),(401,4612231007312170688537),(402,37478951172067865758367772),(403,106115557187636),(404,9445602261633114284177),(405,139101174472878),(406,103915527053364),(407,8191142586633432547473),(408,139100905914525),(409,106115557072948),(410,563000534983155732),(411,4503160452175239148923871818842257),(413,36574359938868567825653767),(415,56825417196149820548546612),(416,9445872477611964604468),(417,139100905775156),(419,309521886043745401688390279214),(420,1139516820879048857),(429,1139544861982597308),(430,1108016365452378302),(431,16711950360),(432,106115691282591),(433,12953575596),(435,67103315912816914783772817),(437,64878568857670),(440,9076766473646993825942),(442,12819202207),(443,8523220018653901873302),(454,8389042196),(455,614092011044941599934191403060),(458,53332085735449),(460,2324537477657335635976),(466,77378373745327715944538272),(467,68726054035529),(468,9445746371873454940310),(469,97927456023324987318632457),(471,77380476935315260978020374),(475,4612235521358769496072),(479,1040445326866243729),(484,35738154672153),(485,4990042282019698233650276585357446),(486,299601136839274751560570314774),(488,9002857885867558862900),(489,463918595744276548),(491,9445804949456949657671),(493,16644907207),(494,47832917008403),(495,1576312652513779742),(496,869283249036443676),(497,1837537373954170912),(499,16711360598),(503,8389271629),(506,106115154231348),(510,2515310963140226607498010661535772),(511,4612230984222426505236),(514,1967609156092556865479070091100164),(515,274853519207739438184538759212),(516,1008928926440464542),(517,846777894210412596),(521,7248404551),(522,6375989296),(523,562985690770677785),(524,106115557081140),(525,62569032400989367489888392),(526,1121496924475875481),(527,131407076188334),(528,7933032301282316247190),(530,609136020754375697937693139101),(533,1751935993403244575),(536,100615985504308),(538,563003284902903825),(540,8486403073003550941265),(543,62569327476838052316414088),(544,123709689569425),(547,139103321907359),(548,1139541011611467950),(549,139101174472756),(550,139100905914420),(553,4612230989720119058468),(555,1139511323186667673),(558,51682885550102),(560,123617018879048880733863940),(561,1153060608667254972),(562,7248314421),(564,68723839320117),(565,531458844581371923),(575,1153048513301045438),(578,9445872480361213517876),(584,9445872512247319167028),(587,8389509185),(590,1837521980589604893),(592,53331481591837),(594,4575211414528572620828),(595,35667591616024725936332853),(596,123709890871453),(597,47832447229981),(598,66497856770734981748236422),(599,9002839868168165466164),(600,16624648656740596985249796),(601,13489864728),(605,16442687540),(606,436899747496984607),(609,436893149621911583),(611,1824010081726464031),(612,7932969250889076490292),(613,68723839049753),(620,53332152672273),(625,76472675441731484377055377),(629,9445602263833278406813),(632,436900847075696657),(636,995364245313888316),(637,5111632738773631978111855227928712),(639,27203708975695270909239300),(643,9445602261634590703761),(644,17114986961677228093904422213609734148),(646,139102986444852),(647,1153060608667033781),(649,4095641094161359568901),(650,531485236082139206),(651,53330676514833),(652,77380513720766502276628640),(653,60480052314167),(654,9445602261625932595216),(655,1130530513351966886),(656,113260906135695),(657,16712114228),(658,5071211537235903418585006428446870),(659,8523251546600273862791),(661,139104932700348),(662,544968543952085012),(663,563000534983155748),(664,9445872513899069415476),(672,68010120926460533521105029),(673,14647106625287097622546),(674,1121500773101920308),(677,56630217932847),(678,4095636594410358423596),(683,1153060607727689918),(688,9664700513),(689,436879402505281553),(690,9445840973301669093398),(691,85770296369245),(692,100615582834820),(693,2804229396311583113222),(696,66497856883326622303944756),(698,4353895519990728548374),(704,9445746381770670203037),(706,604171565252549014224962224180),(709,9445732883066818846870),(720,14942268071505056833607),(738,5829873724570430832665),(739,8191322758108935544991),(744,1842020078498029588),(749,15053106167432769806368),(758,563003284634443801),(759,16711950422),(760,9335174032860554969308),(765,544759509646406076895413289100),(773,140753462083774),(774,1351821),(789,216055242866692),(790,218254266122244),(791,463918594066366486),(793,222652312633348),(794,224851335888900),(795,30238717452295),(796,56630687752199),(797,53330676514845),(798,40134322102294),(799,74356059178275094559817878),(800,6936696433976968110220),(801,436899193781739549),(804,3318049),(805,3252519),(806,106115690315806),(807,2398315446752919068680),(808,217707194990636),(809,3542202753600092471326),(810,222105241501740),(811,224854020571180),(813,8264573720276410548248),(814,60480052191254),(815,15906611372),(816,4612230984222426472470),(820,66527702081572),(821,3252551),(822,3318087),(823,4021714505176413519878),(824,75566940379735850207543344),(825,563003284634443793),(826,217709342736460),(827,3318111),(828,84119082115081),(830,391848905400557599),(831,9335174019656951717910),(832,5030592243527534587363922174705809),(833,9445872511699777994909),(836,8080529676185585819798),(837,8389099573),(838,391848905400533023),(840,5756068777312087449624),(841,725163654659670032),(843,4026982453),(849,463922444504735799),(854,12684009522),(872,160948225145240892881282056196),(873,1819489987746766880),(879,139102114029751),(880,56628540252182),(882,531481384569970710),(883,3579060193707361017881),(892,9445602261634255134873),(894,141295566651456),(898,463922444504588319),(899,423386198426705951),(900,105563586273341),(911,3209981195944173215769),(912,828762947891486870),(913,463922444504809545),(914,391851654649405465),(915,6383316631413488566420),(916,463918594066391065),(917,531458844581601302),(918,391847256133115935),(919,139104932954332),(920,99516071190662),(922,16711606296),(923,16711360584),(924,8053653528),(926,141303955292224),(927,1139547611298758844),(929,6789217052029919109212),(930,15100747848),(931,10268442696),(932,828762948696793238),(933,1153060609204256956),(934,1139544861244620988),(935,9445872503451293245597),(936,67102393472023290447011975),(937,16980549684),(938,3320765255823988736044),(940,8523224525002509590663),(941,9445602261634255151257),(942,855785096552530070),(943,9002839870919159234708),(944,4464535452035601326102),(945,105007722922016),(946,86321931657268),(947,84122639171612),(948,105015844151461),(950,12819292332),(951,139104932921528),(952,88520954478656),(953,1153060607592603709),(954,563017031415767085),(955,824258248752439446),(957,7121289989798958989465),(959,8389361724),(960,563013732344012859),(961,4362567712),(962,136901613223960),(963,7121289990348647751840),(964,17249017920),(966,309514329740787404001386004512),(967,37782510923138222337867780),(968,711652310518341665),(969,1126030763625996447),(973,522450545815232548),(974,7248412737),(977,1139547607271923893),(978,139102650900639),(979,531458844581601318),(981,3557163046),(982,68726724976693),(983,47832447205383),(984,6912925775),(985,16845750444),(986,495452587550883862),(987,562985691106377760),(988,4612122915422146338836),(989,8302034753246813757597),(990,531454996156563478),(991,563013731471810620),(992,932341340871843994),(993,29139205824517),(994,9445602261634255151261),(995,563003285573984285),(996,53332622434321),(997,8191196629828961018006),(998,53327991848977),(999,436896996301938705),(1001,53331213467656),(1002,4353927053983474966566),(1003,2515249074903823188992562502352900),(1005,35737684934685),(1006,4362510374),(1007,292763116058705949),(1008,1126036811141275807),(1009,8080529675635695755414),(1011,138004750196908),(1012,56631426072631),(1013,69520355899816578129444998),(1014,77380587633871618388189237),(1015,391848905400434719),(1017,66524144902164),(1019,391851654649405462),(1021,66497856833787026402869393),(1022,436884902009765913),(1023,62870636653085369849487502),(1026,3578961113414436593686),(1027,1108016365116547231),(1028,1153060607592144916),(1030,9335016371683049512985),(1031,1130504673687797908),(1032,60479649685552),(1033,950360688592978068),(1034,66499000599473590939918484),(1035,1153048513301143742),(1036,68727665008732),(1037,1126023616330735799),(1039,7674552683927042113669),(1041,86867257270295),(1042,106115557081245),(1043,9445859000901164318879),(1044,1126035160665809055),(1046,436884902143983641),(1047,74357756485899307659485362),(1048,463918595073040409),(1051,463918595274367001),(1053,4899504145),(1054,247715573772001300),(1055,2393557093162323787637995855880196),(1056,53330676531217),(1058,138553499295951),(1059,563003285104230429),(1060,869295895434641574),(1062,16912425077),(1064,9445773406117616279718),(1065,9445859000898815402159),(1066,1013416031312650393),(1067,8523251542751781896334),(1068,1022417731868418198),(1070,9076874545743393079471),(1072,9076622342514455814294),(1074,8523251547150365401238),(1075,1157563109588336832),(1076,59378527240209),(1077,824258249155092630),(1078,56630687899703),(1079,105564995960997),(1081,21762435811644382449369094),(1083,1179697),(1084,6494006103054195196039),(1086,4612235521360111845453),(1087,6912770101),(1088,4630904837),(1089,2416123921),(1090,77378373754332165681971345),(1091,1013428126611865759),(1092,1153056759437025470),(1093,1153048513099817150),(1094,19647073917767359595200518),(1095,436899746289295385),(1097,1947346557761733558664032065798188),(1098,53331213451272),(1099,106115355779217),(1100,1121498024322269208),(1101,15089999637986056552494),(1104,9076766473646993752159),(1106,43985096015909),(1107,1787942797169467396),(1108,40134322102292),(1110,982960056644340609500382961685),(1111,851262250974355506),(1112,224306882363473),(1113,17594132406277),(1114,1139545960554700990),(1115,623997346814183088106639982782),(1116,2023478),(1117,3221430277),(1118,53332488593440),(1119,4353710854812477939737),(1120,139103724904655),(1121,7121289990349184696480),(1122,563009333559066653),(1123,61964864639088882328150149),(1125,4353679326865300643865),(1127,14967037982),(1128,968375087236792479),(1131,53332622778400),(1132,13503503106795475697710),(1133,8389263408),(1134,26390829277189),(1135,79171347423305),(1140,9445859000901500125390),(1142,8264843959344669401113),(1143,59380137852945),(1144,53332488495121),(1147,436896997979987999),(1148,55616491367525793297211525),(1150,609123930094064865856539254857),(1151,74357424264358697190703278),(1152,1842020078028251140),(1155,9445746376822800769177),(1156,58337681405932864185557137),(1157,1126036810940031166),(1158,90718098784348),(1159,67405731727066671241920652),(1160,563003285842878496),(1161,563003284903239712),(1162,544969643463712790),(1163,8389140533),(1164,436878302859436054),(1165,436884899660742676),(1169,1153052361591603359),(1171,9445602261634255159359),(1173,436884901674221599),(1174,9445859002550767567054),(1176,562982942461566996),(1177,27203708975713964620251165),(1178,4279937388216808874004),(1179,554009278781251606),(1181,8302025739449482346655),(1182,136904768495797),(1183,436899747228819487),(1185,7932955736241568268438),(1186,869295344537772182),(1189,423386197419933718),(1192,711647912471830561),(1193,77378373754333265394868369),(1194,423386197889835033),(1196,4095460943029506244638),(1197,619044377067098614631819894934),(1198,83015275585556),(1202,9335178535350804422673),(1203,121502545199184),(1206,436899747228540953),(1208,1139544860908855453),(1209,5192923331761572686812328440037536),(1211,8523301086194899755143),(1212,77380587498732847067537556),(1213,1153056210285240527),(1214,544968543817842708),(1216,531472589483352083),(1218,391843405828882440),(1220,47832447107091),(1221,423386197419933721),(1223,9297861653862831333392),(1224,1126026915335233695),(1225,711654512695975969),(1226,1013428127752831126),(1227,1126035161873916063),(1228,531474789647507481),(1230,53332622811168),(1231,8265145769249180598430),(1234,16710811672),(1235,3320765255821304053764),(1236,436899197472735261),(1238,4464382312055480492051),(1239,9445872507302738362558),(1240,85765463941141),(1241,7933050317332106633369),(1242,1783478785128718412),(1243,1126030763625996460),(1244,391847256133115929),(1245,3557163016),(1246,53332622934089),(1247,9076870068535266394247),(1248,30830929165428868883472390),(1249,56629010030645),(1251,4612176960270029504558),(1252,1126036812013772990),(1253,56628540211208),(1255,26390829408273),(1256,37480131894310016941391900),(1257,4575283473772683313180),(1258,7932955736791659626649),(1259,40135395934233),(1260,1842001386330562566),(1261,8389451829),(1263,2140070034721686568964),(1264,4362584124),(1268,35738289143853),(1269,68723839320109),(1270,7382630445),(1271,5192910944804581875748040917319825),(1272,563017031416135757),(1273,436884901540003869),(1275,292768063861022745),(1277,43984559145005),(1278,9999654962),(1279,61961211796407634201468934),(1280,391848903789715476),(1282,69521536486930945859100822),(1283,53803323994527478711566364),(1286,66497709295870380772401300),(1287,990898033041580185),(1288,9335065917328211706009),(1290,869295345343078550),(1292,3221397509),(1293,855784546461073558),(1294,26575585329),(1295,1783461190794838047),(1297,7121289988698641997972),(1299,139103120662711),(1301,1153058958460068023),(1303,9445768899768740126880),(1304,1819489987813892140),(1305,8389509168),(1308,63778587181092),(1309,75566350228087963141791897),(1310,140752388079727),(1311,5608458752490387791896),(1313,391842306719981593),(1315,391830211957825556),(1318,99516339626118),(1319,9335065898634903208084),(1321,62870599701049876713406600),(1322,35737819275296),(1323,8523220020303169265814),(1324,549700692219197856098387468438),(1327,139104932561068),(1328,463924093772226582),(1329,7248404528),(1332,1008928926910218396),(1333,2361467001749404704798),(1334,158883322904620),(1335,77378373727307819205763225),(1336,31133160660864922755940356),(1337,60479649480721),(1338,59380137992209),(1341,136904835907737),(1342,1153060609338237118),(1343,77378373754336014845083793),(1344,8818399452329718177942),(1345,121502545027104),(1347,131407076245671),(1354,1004404982089474194),(1357,1130507972356915350),(1358,292749920375586836),(1359,522446697188720645),(1360,702645111263600673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743184,get4 s2743184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8a2c4c7310dc5 0x24f4371414d829a 0x169643086e28b2b 0x1b8a2d3ca110dc5) (w 0x21ac371445788ae 0x1f603e86e28b67 0x1b8a2dbca0f0dc5 0x1d0c37145cb8eee)) (q (w 0x173e43286e28b9b 0x1b8a2eeca2f0dc5 0x8c37145f794ae 0x17fe50686e28047) (w 0x1b8a07dc0fb0dc5 0x1e8c37140c5818a 0x88e14782228c0b 0x1b8a147ca230dc5))) (q (q (w 0x8cc371403d807a 0x185e3af86e28467 0x1b8a30eca4d0dc5 0x204c371461f901e) (w 0x189e44286e28c47 0x1b8a16dc2db0dc5 0xbc4371450f8a1e 0x141e28386e285e3)) (q (w 0x1b8a060c0c10dc5 0x1643894337866e 0x50e06181428c53 0x182a318c0b5153d) (w 0x19662de860f10ce 0x2432331c47b0e25 0x199e2b8829f0932 0x14e433383010255)))) (q (q (q (w 0x103c1f787548ccf 0x14e424b879d047e 0xcb43fd802287df 0x5e00b8418881f) (w 0xcb233dc3071135 0x18ca197c337065e 0x482026c9df009a 0x15cc3f443378152)) (q (w 0xbec36c42b38566 0x88a17dc34b06a6 0x2304138850d0e8e 0xbec37a81df09ca) (w 0x9c43a9874c85f7 0x1c44111844b1182 0x1c340ef87470ae7 0x1a1e314871109ca))) (q (q (w 0xa92297c31f0a5d 0xaca152c5770b0e 0x146a159c1dd0b62 0xace159834b147a) (w 0x55a28dc2dd0a0d 0x796103833903ca 0x3a60ed80e9056d 0x2f606180bd000d)) (q (w 0x1cfa03dc01f00f5 0x12c0fe40c38b46 0xf9e1f387168673 0x16b411d823f0f4d) (w 0x1a6e12d855d0d1f 0x94e30f82a504a5 0x19ba34ec4a30efd 0x142c11e8a39015a))))) (q (q (q (q (w 0x152a2ccc5050b32 0x128c19a454b84b6 0x160c1ae4335863e 0x160e2cb85e686bb) (w 0x26d22f3c76d0c0d 0x10d631684f3086a 0x5c13680810129 0x101200bc1ab0832)) (q (w 0x150c12240958156 0x128445980d51202 0x35404a8a9c81ab 0x25645980df0942) (w 0x3562e880df13b1 0x15241dc851508b5 0x6e43c74245897e 0x1016260899c8773))) (q (q (w 0x181224ec6570939 0x7441c7451585aa 0x744153438f865a 0x17462cd89348a93) (w 0xc822f8c5b50be1 0x14fc13283750ba6 0x55a132c20d0eea 0x8da190c06f0192)) (q (w 0x8f441e897d02ea 0x14b211bc27b01b2 0x14344b883011362 0x151c15c452d8e9a) (w 0x9c426881dd0f6a 0x1c342b980e10c42 0x166215cc11708de 0xd6405680b50a12)))) (q (q (q (w 0x1cac11b81e106ae 0x9ec2bb89970db2 0x15cc15c850d0a5a 0x198c2d6870d01c2) (w 0x178c08b846f0bb2 0x1ad20f0c3cf06fe 0x1b620f0c1e108fa 0xacc25c84d30e0e)) (q (w 0x1c343808687076a 0x1ad40f0862108e6 0x134e41b87008573 0x45c15584711019) (w 0x26c2284c2b90e26 0x26ec15d82570f8a 0xaac36c82e700ba 0x172408b827b0c42))) (q (q (w 0x26c2296c2b90a12 0x14b411b80a90196 0xae42d6837f0bc6 0x32e0f087010a12) (w 0x188426783630aad 0xe00183ea846f 0x8da15cc4710e25 0xae41388003016e)) (q (w 0x1a1a001c0cb0c42 0x1c3438080b7906e 0xe0f080030d6a 0xa6c08d82e30e25) (w 0x1a1a08dc1bf0c42 0x9c408d859b005e 0xbe065800308e6 0x33c07683a90db1)))))) (q (q (q (q (q (w 0x6fc13d86210c5e 0x1c3401786870656 0xd8a001c00308e6 0xb742d3839f0682) (w 0xc2258621037e 0x1ad405b870c805f 0x2de0f08701005e 0x1d3436c81750325)) (q (w 0x1d4c02e81230f4a 0xbc22586b50e02 0xe0f08003016e 0x20ec21d88a51105) (w 0x1b62065c69f10ee 0x2dc00180d90f4a 0x1952001c02f0d6a 0x21b4314402f809a))) (q (q (w 0x9c43a6404d8e1a 0x278418080b79182 0xc37a875305f6 0x46e026886d0e22) (w 0x1b6406780a9149d 0x19f439587f30d92 0x1c4417d811b0956 0x16b400186f510da)) (q (w 0xd34017404d809a 0x134386402f86a2 0x46e1ab872c809b 0x7862f9865f0be9) (w 0x8de13d80b30ba1 0x13d214dc5670e29 0x12da0c6c43d031a 0x96215cc3e507d2)))) (q (q (q (w 0x1d4c1784259834a 0x1c34239870e85f7 0x1d4c22582a28657 0xea62df88888683) (w 0x112c286840306b5 0x1644151435b8ea6 0x115445043e58af6 0x1c27683b101f2)) (q (w 0x18403384370fa6 0x1c0443b85bf008a 0xf2a1f4c5e30536 0x7542948845000a) (w 0x14d42db81e5014e 0x4b4112872703f2 0xdbc30186010386 0xf941cd829f06c6))) (q (q (w 0xfa43b2813d0df2 0x139416e85bf026a 0x95c02285e30b92 0x16195870d08ee) (w 0x175c10c81cd13bd 0x4f42b385eb028e 0x26c05f828f0602 0x1dfa053c1c30b2e)) (q (w 0x102c180813d0ace 0x29c003412d85ba 0x7f40fd812d014f 0x4cc311412d808a) (w 0x10e425c85c308da 0x18408184f509de 0x4f41474135806e 0x264c09a41cd8eca))))) (q (q (q (q (w 0xb7409680610ace 0x70c0e689cb08ee 0x256a096c04503fa 0x10641b084df1322) (w 0x102c152861f0666 0x3fc0d382dd018e 0xa943118370826b 0xdc09980ff05ba)) (q (w 0x29a01bc13500da 0x4b409a803700c2 0x7f40fd81c308ee 0x114195870d000a) (w 0x4141b484c8800b 0x1c3400280378dda 0x11623b870c800b 0x1c04030c4b91379))) (q (q (w 0x11419587650ace 0x21c1c8817080db 0x5e436c851d00fe 0x139416e843709ea) (w 0x19cc34f81bd0e02 0x16243b387650ace 0x1b42c481030e02 0x1b6022832b0e1a)) (q (w 0x5cc0de88df09e9 0x10dc0af8140810f 0x40c36c80070012 0x4dc06780ff01f2) (w 0x262d682dd010e 0x2424c85b70535 0x1b42f180370e02 0xcac3868005008a)))) (q (q (q (w 0x2625c8966800b 0x17641ad813105f5 0x1c543a9844b0c2a 0xa82002c2dd000a) (w 0x1c4a01bc57d0b26 0x16002870d08f2 0x1b32022c5391189 0x70c38e80450cce)) (q (w 0xe7c30a8715051e 0x1160d382dd06de 0x1b62bc858d0545 0x21e387829b0b99) (w 0x6cc0e182dd0ccd 0xb741a08715051e 0xd0438a807d010e 0x214c1ce40a785ba))) (q (q (w 0x165207cc3630416 0x1c52081c01d14f6 0xbec21e826911b6 0xa1c1d281bd0d4a) (w 0x1f416e81030e3a 0x231438e412d851e 0x5142db41318a72 0x4c436681b3029e)) (q (w 0x11414781c30c1a 0xa24081812d0dfa 0x11603e837f050e 0x11602282e10e25) (w 0x1f4081c5e3010d 0x1ea096c2dd008a 0xe6c0a78727112e 0xe943018409152a))))))) (q (q (q (q (q (q (w 0xd8c11281e480f7 0x11640d9807b0c1e 0xb7403680fb000a 0xa24143828f00fa) (w 0x40c03dc045014e 0xbc438a807d06de 0xb7402280a70afe 0x1c5403d812c8263)) (q (w 0x114053857f05e2 0x21c38a407b85ba 0x1f42bf82f10267 0x4d602280a705ba) (w 0x102c0a78167026d 0x87409a81d30c1a 0x183c03d81a70466 0xb7403680fb0262))) (q (q (w 0x130436c407b851e 0x6cc09641318e1e 0x92430a839b0e2a 0x1b407d820b01f2) (w 0x114053828705ba 0x6cc08140f980f6 0x87417d839b0e2a 0xa3c03e82dd01f2)) (q (w 0xbec09940f9808a 0xdb43b4860114de 0x29c143807b01f2 0xa3c16e807d008a) (w 0xd8c30d8252808b 0x1ee43b81fd0386 0x1ea03ec1bf0a35 0xb7434f870100b6)))) (q (q (q (w 0x11f40df80450666 0x13c202dc61b00fa 0x1b0203dc69f0ace 0x13bc251898f09b2) (w 0x7541d8885080fb 0x1c144a5845d0e36 0x1f436d86ef01da 0x1c6c076865c80fb)) (q (w 0x632053c6db0dde 0x13041f086950946 0x182c2a38551014e 0x1c5409e807d0972) (w 0x5cc0de84190896 0x1d6c19983630746 0x1402d804505ba 0x51c12e82ca80fb))) (q (q (w 0x1ec36440a78946 0x92430584b90e1e 0x10641b1807d112e 0x1c541938333027a) (w 0x1ee02d80450896 0x10642cb822f014d 0x14389807d8d92 0x112c38a813d0602)) (q (w 0x1c3c03d8619008a 0x1cd4389405b80b6 0x1f203dc05b022e 0x112c38a80050602) (w 0x1c3c03d8045027a 0x1f630d85dc80f7 0x1ec0df841905ee 0xb74022805b050a))))) (q (q (q (q (w 0x6fc288807c808b 0x21dc33c89ca80b7 0x1bb430d851b0d3e 0x16e0df84e500b6) (w 0x1ee3b387c70e1d 0xe6c03ec25710e5 0x5a40b8849505f2 0x63434f807f1312)) (q (w 0x128c0ee81a706de 0x1c3c37686d901ea 0xb7408b807b0ece 0x9c1e7805b000a) (w 0x31c05f8007007a 0x1244474407f808a 0x17641ad82b914d2 0x1c5422586150a1a))) (q (q (w 0x14443b282dd00fe 0x1202dc04500b6 0x1bb402d870110da 0x16e0228589007a) (w 0x8ca03fc2850eb1 0xdbc4c4841900fa 0x1a7c02181d503ce 0x45c03d86d9031a)) (q (w 0x1fc37680270ece 0xf0c03283cf05ba 0x16c00287110b12 0x4a43b2870f0ace) (w 0xd6c4b94027808a 0x12ec22586150bb2 0xb7423e80270e2a 0x1b6426c869e804f)))) (q (q (q (w 0x9c0d381bd0ee2 0x120a013c00506fe 0x186c28d404388b2 0x140138043037e) (w 0x21dc29c88688087 0x77c38a80430d3e 0x1431480270e02 0x16c388807f0dda)) (q (w 0x16402282dd0b12 0x1464485400580b6 0x29ec3b740278c32 0x10e38a801d05c6) (w 0x14022c9db0c51 0x51a021c0430b92 0xf5202cc31f0946 0x15400983b70b42))) (q (q (w 0x8f404b80b90caa 0x113c13f830b0396 0x1ebc2cd856d08a2 0x16e13d85ad0526) (w 0x2752032c0ed1295 0xfec1f5407b85ae 0x53c20d80990926 0x1bc1c9839702ae)) (q (w 0x1eac0f181fc80fb 0x1fe328864b0396 0x1ad405fc4310db1 0x5dc05f40c7830a) (w 0x41438640bf8d6a 0x1db447e40f98d6a 0x1c443a38569059a 0x1b2416985c1050a)))))) (q (q (q (q (q (w 0x1ad406380bf01f2 0xd43b38136818f 0x31c2d285cb03da 0x5cc35a82d3017e) (w 0x20401d40358b82 0x13541bd81710077 0xaac02386c1140e 0x6240be8173050a)) (q (w 0x281436c4047806a 0xd40be8285008e 0x11e01a81950e1e 0x2fe011832d0a91) (w 0x12a428084430911 0x154c05f40c787d6 0x209c4918579018e 0x9d205fc0c909aa))) (q (q (w 0x1614044825502ca 0xa9c0e8801b0046 0x1a401f401b8192 0x9d42208165084e) (w 0xcb404482550f82 0x13542bc85fd0036 0x1dc27e81568037 0x6c4148023065a)) (q (w 0x109405f837f0192 0x6e0b9811709aa 0xeb401280690d3d 0x1e40ab829d0912) (w 0xafc00d83eb0952 0x1094064828505aa 0x4440868107000e 0x11c38784d50b82)))) (q (q (q (w 0xd408b8191032a 0x1a7a00dc37b02e6 0x15e40b784af02ca 0x20bc47f8793049a) (w 0x1c064801b058e 0x13541bd810d020e 0x11c38785c1050a 0x5cc01a8191032a)) (q (w 0x1b2401a817d0db2 0x1b2200dc0350312 0x256424b40238312 0x71c1c28781004b) (w 0x14e418c82670256 0x1af438a86a90b2e 0x111c0ac82ab0046 0xe3a011c01b003a))) (q (q (w 0x1e4c117820b0af2 0x298c2a3854d100e 0xdfc29c84970f02 0x14442e0826504ce) (w 0x149c26a861d003a 0x1c542ce828506f6 0x41c0038023088e 0xa1407e837b0a4e)) (q (w 0x5f436c40358036 0xbf201fc6b5006a 0x53c10584f709fa 0xcb4166801f0ae2) (w 0x1d940b18007018a 0xa1401f82d30eb2 0xfe00d85c102e6 0x1db41968727053d))))) (q (q (q (q (w 0xa7a023c2bd06f2 0x58c19686410c1a 0x183a03cc09f050a 0x15e4254854f09a2) (w 0x14a2044c58502a6 0x183c1ae851f07b6 0x28fc35540bf803a 0x13441f5815100a6)) (q (w 0xcb42a880bf099a 0x1e415f80890482 0x27c07b80a5008e 0x5cc1bf8285007e) (w 0xfe01a801b0b82 0x11e0c481770d55 0x11e02385c50d51 0x1b6401f81770d91))) (q (q (w 0x5f435c4035806a 0x44401fc7910db6 0x6543874053820a 0x22635a803500f3) (w 0x53c45b83730289 0x15c4422860d133e 0x58c19680c500da 0xb4c07b84570eca)) (q (w 0xdfc14280890862 0x14c00d801d02e6 0x6143604053806a 0x5dc365406d831e) (w 0x10c4044c06d0cb6 0x14c01a82ab022e 0x2a8447686b8813f 0xd4029809f014b)))) (q (q (q (w 0x11c01180a4806b 0x12a42bc82948047 0x1dc0e88157054e 0xcb430e813b000e) (w 0xddc26a816d14b2 0x1704142837b0a4e 0x5f40b980350db2 0x8e01186b50036)) (q (w 0x8e01180790d69 0x254435081810cb5 0x148425a83fb0ffe 0x1da439388450926) (w 0x115c3b280c50bfe 0x45c0b982ab0112 0x173c2e585f70862 0x8c2d9820705a6))) (q (q (w 0x12a2023c01b006a 0x17fc30b84fd12f6 0x14e2d982d30eca 0x14c36481770db1) (w 0xd40118431008e 0xf4200dc1730036 0x13741f54023844e 0x6bc49d403589ae)) (q (w 0x26640dc883e808f 0x14e0bf80db0982 0x1de2df80ff06e1 0xb0a03cc6150a1d) (w 0x6c447c40898b0e 0x18e0cf8062813f 0x50a052c59f04f9 0x168c2f8406780ce)))))))) (q (q (q (q (q (q (q (w 0x3162d687bc817f 0x1602063c01d1259 0x17042f340c98c36 0x3ee2d687a681f3) (w 0x91200bc13d002d 0x7432c41038b5e 0x4361b183a8820f 0xcba096c5bd0a49)) (q (w 0x5fc2024133833e 0x4de0cf840e826b 0xcea09dc1c90389 0x8441e641418a0a) (w 0x1e320a1c389070e 0x56c1ab816106b2 0x9ec4e180c50526 0x126c25e414583ba))) (q (q (w 0x1fcc08c8660829f 0x14c0bf82f48233 0x7d2029c5ab005a 0x54627a840d0f7e) (w 0x54e50c84b103f5 0x56637a81df0e21 0x251450a858d0259 0x231c245415b9366)) (q (w 0x7a40468007112e 0x56c2c5861b003a 0x10840b881090f96 0x41a084c37b0342) (w 0x1bea0afc37d0aa2 0x58600e86bb0086 0x19520b1c3131261 0x18220aac155098e)))) (q (q (q (w 0x1c420b2c60b0fce 0xc3c4f441678446 0x29f413b897882d3 0xfc4329416d867a) (w 0x16ac1a884a682df 0x28cc11d87aa8303 0xa3450a418d84b6 0x54009823c8323)) (q (w 0x73c3d682ac802b 0xc2c09d41b18a72 0x6420dfc23d1262 0x29b40cc419181ee) (w 0x1a8a0e2c319060e 0x71e1da82b30972 0x1f520e6c59b0f35 0x8437641d183ba))) (q (q (w 0x141a001c6f50006 0x70431340218382 0x11fc40b83ea83a7 0x78e26a86d883bf) (w 0x256a0f2c4df1475 0x79e2e084df06f6 0x137c1bd81110b15 0x7d610889fa83d3)) (q (w 0x5762d6815d09e9 0x8b426f83430d81 0x151c29b84990c1e 0xe0c408855f0ce2) (w 0x1d4c2ec85bf0696 0x50a103c18f086e 0xdaa0a1c35301b2 0x27b41fc87550822))))) (q (q (q (q (w 0xd4430785470ab2 0x123c25c834b069a 0x108434483ea8417 0x1c240a884ee8423) (w 0x57427641518ace 0x50e0be814282bb 0x524042810f02d5 0x942042c32d0c3a)) (q (w 0x208c1d7410f84e2 0x5262e085d9088e 0x2254006800b0479 0x10bc261400b802a) (w 0x5ae1358a72802b 0x5aa10cc11112b5 0x67c3c9869f0a8e 0x18b210ec6d9119e))) (q (q (w 0x6542d48a1f0282 0x1f8c16f83ea8283 0xd3c24e4223834a 0x1c3c0c786d90262) (w 0x1b240c78150844b 0x176429841518dea 0x8ee0c789a88467 0x22340ff83510799)) (q (w 0x9060c480e10c72 0x19d418489ad0c59 0x5425086430eaa 0x1f2434f424582f2) (w 0x163c03b4249919e 0x43a03bc187078a 0x16f430987531182 0x84c203410f899e)))) (q (q (q (w 0x5ac2798415069a 0x9ac21e884114ea 0x12fc2794187832e 0x8ec2508933085e) (w 0x97c3aa423b831e 0x14e446d81cf0f5a 0x57400a89130936 0x26da0c1c4370306)) (q (w 0x73e10283791502 0x1d74186841f0111 0x1634044c1cf058a 0x2a6c01d808c839f) (w 0x4440f3842102e2 0x236180877a8077 0xea0bbc1770fbd 0x79e0d1803b86f6))) (q (q (w 0x8160e088970a81 0x15f42bf812d1435 0x151c2ad8537045a 0x8b651385d9020e) (w 0x2f613b80bd09c5 0x41c116854f04ed 0x9361bd822d944e 0x1fa128c6c70dae)) (q (w 0x1fe181830f04ce 0x56a129c1bd0691 0xbca0adc10506d2 0xd6411c41f583ea) (w 0x16b40eb868f04b6 0x20b4355423984f6 0xdfc08387930696 0x137c01f88d6820f)))))) (q (q (q (q (q (w 0x1bb42a381070972 0x94201fc2671022 0x17e2083c6eb0222 0x9dc1f587cb0892) (w 0x1d2434c83bf033e 0x11b42be859312ca 0x90c19881070782 0xdfc0af85d90b7a)) (q (w 0x1c842c9812c820f 0x83c50f86d2825b 0x35c028862d0c66 0x5fc08f812501a2) (w 0x27843b9855a81a3 0x163409640d784ce 0x1d72092c8d10222 0xb4c00d81050ec6))) (q (q (w 0x14d403b412d850a 0x1d94121822b07d6 0x1f203bc44d0ea6 0xd64328406980d2) (w 0x59203ec28306ae 0x187c4c8415f86c6 0x2652042c32d010a 0xcdc1e380cf006e)) (q (w 0x8ca01bc29f0c3a 0x133c0f341658c26 0x133c0428036833f 0x20541f540378346) (w 0x1d2c01181e0810b 0x184c2ec8753090a 0x256c1a2822c8047 0x1b2436c88cf06ce)))) (q (q (q (w 0x5cc0c781850696 0x145c3c189e10d3e 0x1764133870f0b7e 0x78623b87008347) (w 0x83e3ce81e7886e 0x13d420a848f13a5 0x7f2119c43711ae 0x10ac33281cb0756)) (q (w 0xe04119830f0b36 0x256a119c2670622 0x8cc36c88cf043a 0x17642df834b041e) (w 0xc4436481050e2a 0x79436c420f8e22 0x83c1c48173030a 0x79638a85d904ce))) (q (q (w 0x8b425c88d703c1 0x99c387834b0702 0x83e08281a30602 0x61436c88cf0499) (w 0x1b240f2820f0712 0x4140d183010622 0x68e38a82670e1e 0x1f0c06880ad0281)) (q (w 0x1ff4187882d032a 0x87410c414184ce 0x1c440a086d9119e 0xd2c38a85d90b7e) (w 0x1ff418886c9105a 0x229c327414184ce 0x20b40688a1f015a 0x1ff418781950f86))))) (q (q (q (q (w 0xfc088810681a3 0x50406886d9119e 0xbac3fe83110d92 0x1bb42e481a30d6a) (w 0x1764133837f0e1e 0xe5435a403f8e2a 0x116401f80d1825a 0xfe133870f0dda)) (q (w 0x11643c1831301a1 0x7a436c818504ce 0xdfc01f85e30c4a 0xfe38786ed0b92) (w 0x2a44d881b702d9 0x126440440d18c2a 0x1ad4068817f09de 0xda43e4869f04a6))) (q (q (w 0xd6c51384b90c2a 0x16fc51388cf006a 0xda40ad8088820f 0x41450a858d05ae) (w 0x225c43c80068113 0x159c1248075013e 0xd446b84ed02e6 0x1c0421b80890972)) (q (w 0xb5c50a828b08ee 0xda40c8807b020a 0x19d201ac1070e2a 0x2b431686350bb6) (w 0x1f0c091811f0096 0x22f2025c14f002a 0x13fc025407b893e 0x1ec3e18015029e)))) (q (q (q (w 0x171c2c982ce8097 0xec10883c10212 0x233c08881a10916 0x12a01dc3690db2) (w 0x1b2401d804b82fe 0x41c38a85c90646 0xe5438780350d6a 0x1c3c22c80350d6a)) (q (w 0xd6376803f0dea 0x99c1a589f70db1 0xee0018217088e 0x5f436c8125033d) (w 0x11a4189834b0f06 0xdfc26785c905d6 0xec38a84170d92 0x1bb401a84730d6a))) (q (q (w 0x11bc380403b84ce 0x250c0ea81eb007f 0x48c02e803e8113 0xe241a58089019e) (w 0x99c01d82850036 0x1bb401a84730d6a 0x15c102869e8077 0x33c089810b011e)) (q (w 0x162c30585e10db2 0x206c09c836903d2 0x1ad401d86f50c36 0xd426786ed08e6) (w 0x277c04e87f2806b 0x245407d81690606 0x151c186834b094e 0x11dc380800b1022))))))) (q (q (q (q (q (q (w 0x24ac46787150bb2 0xd413385ad0b36 0xc040f380f28077 0x22613385d90f06) (w 0x1c440ee854b07f9 0xdd44f08077041a 0x88c21b820706fa 0xd0c23b822b0e02)) (q (w 0x2240c786c90ece 0x1b6434f80ff034a 0x16b42e4892b12ca 0x1c542ec8267006a) (w 0xee387803b0976 0x3741ca88ad023d 0x151c2ad821b0ca2 0xd441cc860f00a2))) (q (q (w 0xe24467834b069a 0x1ad40ca87fd1256 0x116438a85d90076 0x1c3c01a85ad0b7e) (w 0x10dc46d403b84ce 0x22613381e100ef 0x1ad40ca87b70729 0x1164133803b0112)) (q (w 0x2c380403b8e1e 0x38c01584770172 0x24540e582bb03ae 0x16fc45a834b0f4e) (w 0x16b407481170e1e 0x1413d87a50db2 0x22601a803b0dea 0x6cc13b89fd12f1)))) (q (q (q (w 0xaa04fc005067a 0x72c2d6827b012e 0x22426e809f0d92 0x16b4002827b01d2) (w 0x1e9436c8615006a 0x342044c03b0dea 0x1a7c1ca88bf0696 0x3640bf811f0ac6)) (q (w 0x1e9436c80890d6a 0xd42d685bf08b2 0x22601d86f50e1e 0x140c04d89bf000d) (w 0x142c05c817b0a8e 0x72c15d83010ab2 0x159c29a86970a72 0x1c44122869f0932))) (q (q (w 0x514005818302ba 0x45c2e48701086e 0x16b413d80e90526 0x1c3c2df84770472) (w 0xd4044884d0e2a 0x25e01d86f5000a 0x1e9c48a809d0639 0x1a6c34b81b10576)) (q (w 0x11dc38084370016 0x1c3c002827b012e 0x22438a803b0dea 0x122a01dc0350b5a) (w 0x119204bc03b0b92 0x1ec31b80d30ad6 0x4643308539071a 0x22438a8097079e))))) (q (q (q (q (w 0x1c3c01d86b5006a 0x1c3c01d86b5072a 0x226239803b88b2 0x151c1a5819301ad) (w 0xc08e8217046e 0x1ad401a803b0c26 0xd5c45640978112 0x36445f807d0242)) (q (w 0x58c056802e80fb 0x221c37a826708d2 0xa4c02e807d0db2 0xb9c01d803f04f6) (w 0x1ad431885c90556 0xd413d85ad0112 0xbe04b87150b36 0x151c1a581d10e21))) (q (q (w 0x1c5408e8217021e 0xbc01d80350b5a 0x1104039810c80fb 0x206424c87bb02ae) (w 0x2a40ba86c9027a 0x1c0402e81210246 0x186c0e0846f0aca 0x50c02b86f50d3e)) (q (w 0xec26785bf01b2 0x1ad401a807d005e 0xdc38840738112 0x275c4e586c90386) (w 0xdfc133841705d2 0xbc01d82ab0b92 0x1ad402e803500fa 0x5c1d040358112)))) (q (q (q (w 0x32c22088970a02 0x22c1b785df0bc2 0xd437a861b035e 0x1ad4017803b099e) (w 0x1cc36c803f0112 0x144c2ad40178076 0x116c07282330c66 0x98432a807f01d6)) (q (w 0xc3c1818355089e 0x1e0c1c487df094a 0x23dc0c2842f0866 0x94c37a8267127e) (w 0x1a7c26086ed0e2a 0x5c38685ab09b2 0x6143db402f8e1e 0x104c1a3403584ce))) (q (q (w 0x21f401bc18d0a72 0x98422f845d0ada 0xa5a01dc4c1019e 0xa2c0548897011a) (w 0xec50a868104f2 0xd437a82d7037a 0x172426c869f005e 0x1c342d5859b0e1e)) (q (w 0x2742017c6ed002e 0x216201ac7230206 0x14d43ee804103aa 0x235c0c780350e22) (w 0xfe43c984b909c2 0x20443ce86710a8e 0x1c3c2e48701086e 0xdec2e080170e1a)))))) (q (q (q (q (q (w 0x99c38a85d901fa 0xc0c11f8154806b 0x23c4279821307f2 0x29d40b585171082) (w 0x2f201dc197087a 0x18c03a844514a6 0x69416f806b0446 0xfc4f986c8807f)) (q (w 0x99c01a803b0d3e 0xdec00b870f0e1a 0x1bb401786d901fa 0x69c1a440358e2a) (w 0x1bb438a80350dea 0x245c01ac02f0db2 0x128c07882968077 0x1794024804f0972))) (q (q (w 0x23bc0fd81710ce2 0x1a7c43b8039087a 0x1c342d5859b0e1e 0x75413c8117002e) (w 0x28542c68295128a 0xdec2e081a701fa 0x22bc48440398db2 0x9e414580390d02)) (q (w 0x1bd416b81a7142a 0xdec07e80350076 0x166c2e4802f0db2 0xf8a017c6ed002e) (w 0xbc243403581aa 0x120a017c0170b92 0x15dc10540398b92 0x259442088f109e6)))) (q (q (q (w 0x16ac0cb843d030e 0xc0c09d403b8bb2 0x1e9c253823d03ae 0x1a041a580a907ba) (w 0xdfc172859b007e 0x1b240ce85c90556 0x16ac49586d90476 0x1c3c13380170e1a)) (q (w 0x243c4c84041805e 0x1c4421f827709c6 0x3d409486e500de 0x1a7c0358041019e) (w 0x1b240ce80390076 0x99c495823b0db2 0x5c38685ab0e1e 0xe638a85d9005e))) (q (q (w 0xdbc4d7800901dd 0x157436c85370a8e 0x21dc21e84d911de 0x5c386870f0d3e) (w 0x5b436440098c2a 0x16f411e802b0152 0xd2c14887110276 0x130411c811b0dca)) (q (w 0x1ebc38780ed0e5a 0x1c342d5802f04f6 0x562015c615002e 0xbfc0b6403b838e) (w 0x13ac01f8127112e 0x6f430a833d0652 0x12ac364403f86de 0x1b6401d8701007e))))) (q (q (q (q (w 0x185400481bd0056 0xbc38a80390dea 0x114a004c0170e1a 0x1584004402b8396) (w 0x179420940398e1e 0x22c40e683bd02ba 0x195c09d805b0cd6 0x1c1c148845f0ca2)) (q (w 0x46c3e382610dca 0x1ebc07684c10472 0xee13d85ab0526 0x9ec3d780b9037d) (w 0x7d40f7879a807f 0x1dc01f83dd1312 0x166c21b800b0d36 0x45c004803b0056))) (q (q (w 0x5c386870f005e 0x29ac1ee89de8017 0x73405281f71432 0xfe13d8293047a) (w 0x10600b870d0396 0x33c111807509f5 0x2a418082f3122a 0x96c0e5823d039a)) (q (w 0x1c04035804104ae 0xa4c2f186c90016 0xdbc01c81bd04f6 0xac37a803b0db2) (w 0x1c3c01781170012 0x269a005c0170e1a 0x2bc29e802b8baa 0x14bc12e85eb0022)))) (q (q (q (w 0xc7c251833500b2 0x166c38780090016 0x1c34017827b0f5e 0x20442b4009802e) (w 0xbb444b8909104a 0x1b640ca86f5055a 0x1c5402580350526 0x1a7c36481d503ae)) (q (w 0x2464062871102ce 0x38439487cf0696 0x2435a82e71372 0x172401782ab04f6) (w 0x2600b870f0e1a 0x1b2418a83550449 0x115c3c183890db2 0x99c386801b0862))) (q (q (w 0x5c00480050dea 0x1e741fb89b48017 0x18b421b86a307a6 0x272c4c4800d00be) (w 0x99c0ee86390122 0x17241e784828023 0x9dc042402f802e 0x1c440178701077e)) (q (w 0x1d9c1a1822b0022 0x8ec36c86930d92 0x1a7c00586ed1256 0x1c5425d85d912ca) (w 0x99c08b870f0e1a 0x5c00480050dea 0x53c00a87548017 0x1b6418b830706aa))))))))) (q (q (q (q (q (q (q (q (w 0x10c43c1838900f6 0x1bd4133870f0036 0x560058009000a 0x1bd4005826700ed) (w 0xbe3878009000a 0x340cb843d0869 0x2444e580111312 0x3613381dd0c72)) (q (w 0xcfc2008067000d 0x24c123832d026e 0x1d9403a80630132 0x4ca008c06b033a) (w 0x21ba01ac4db027e 0x2640498011048e 0xd41f58075088a 0x61c34f806b077e))) (q (q (w 0xbc380800d0e22 0x1bb449586d9033a 0x165c0a88765002a 0x1437a82670016) (w 0x5c387870d022e 0x2ec192400b8012 0x854334400d85de 0x20b42d5800d0436)) (q (w 0x243fe870d012a 0x2c35a8195002e 0x1f5a006c70f04ce 0x46500896d1332) (w 0xefc16d82770959 0x22ec00886d912ee 0x10cc380800d0e22 0x1b240798437085e)))) (q (q (q (w 0x25406f83010d3e 0x99c0ca87fd12ca 0x1ad4387870d0b56 0x2425d80170016) (w 0x1432008c7150bb2 0x289c36f835b0062 0x1c5400480110dea 0x10bc21989c08023)) (q (w 0x40798981001a 0x18dc31e81b90602 0x6543fe823b1236 0x176400484bb04ce) (w 0x1bb407082610e2a 0x16ac00586b50022 0x3600b870d0e1e 0x9b4077888b0aa9))) (q (q (w 0xe8453482b9096e 0x1b641b781ab0296 0x1434225849912da 0x3437a861506b6) (w 0x4437687cf0d3e 0x24387870d0e2a 0x3600b800b0d6a 0xf8c33d823f092d)) (q (w 0x99c41681950ffa 0x4f405386c88023 0x5611787870602 0x2a416d818b0f71) (w 0xa7c09e8086805f 0x230a018c2d10bc6 0x1b640d580150832 0x7e412b805d005a))))) (q (q (q (q (w 0xbc01881c303ee 0x33c0ea87cd0d3e 0xfd4168803d058e 0x165c2e0828506d2) (w 0x1ad400680110dea 0x1c3438780090016 0x4d40294015802e 0x139c29e8582805b)) (q (w 0x1441dc8a710ade 0x20c44c58989056e 0x9840ee86391396 0x2622017c5ab01c2) (w 0x37c09183b903e2 0x27fc1f5403181c2 0xa444c08035097e 0x7c44c281530152))) (q (q (w 0x1b24070826103b6 0x2403b8701077e 0x1c4401686d90b56 0x1f3c34f800d005e) (w 0x2c35a80150dda 0xe638780170e1a 0xe44c584e911b5 0x3400a86ed0062)) (q (w 0x1c34387800b0d6a 0x1c34018818b002e 0x2c35a80170e1e 0xc600a86ed001a) (w 0x10cc45889c108c1 0xce402888db085e 0xbc01881fd13ae 0x342d580e104c2)))) (q (q (q (w 0x2c35a80150dda 0xbe38780170e1a 0xac415b82810559 0xa0c0fa812a8063) (w 0x16ac21b83d90026 0x18c19f80068027 0xefc03483eb00ea 0xe841cd80130e02)) (q (w 0x62c364813d006a 0x1c444c281230152 0xc40ee81ef03e6 0xbc12b825b04c6) (w 0xb436c836f0356 0x1bb407087cf0d3e 0x3400886f5002a 0x1c3c004800b0d6a))) (q (q (w 0x2600b870d0b56 0x14ec0ec86ad08c5 0x1414285800f0a6e 0x2e0e5859b10fe) (w 0x2c4bc874f0e21 0x1f7440481fd0152 0x1b240c981b50396 0xc133861302ee)) (q (w 0x2e00484470db2 0x2400582d30045 0x1bb402687468017 0x2427280170016) (w 0x2d405686d08017 0x1b641dd8a0102fa 0x1ca437684470292 0x184c00b870d02ce)))))) (q (q (q (q (q (w 0x1ad4004800304ce 0x90445c400d8016 0x2dc138871114fa 0xe24180834b0e9a) (w 0x59436481890f06 0x2c35a800d0976 0x99c30980170e1a 0x2e00487150006)) (q (w 0x1c4160400d922e 0x15a4211808f07d6 0x3e430484410202 0x87c3d982730c7e) (w 0xe7c1d189070412 0x4e416b885506d2 0x3437a87710c36 0x2427286ed0b82))) (q (q (w 0x3e35a800b0bc6 0xf7c3df84151125 0x28c409d86770522 0x19f42298181069a) (w 0x462cb831308d2 0xa443198a19037d 0x1c440ef83ed098e 0x3b41a586550dca)) (q (w 0x1ebc39682390236 0xa4c00886f50c36 0x139400585ab04f6 0x4e00480170e1a) (w 0x324254812f04b1 0x17aa00ac36f09aa 0xc7c1ff80af0056 0x10ec34f80150d92)))) (q (q (q (w 0x11c24c8747085a 0x15742ad842907e6 0xdbc49181c90a8e 0x186c00986d9007e) (w 0x1ebc14980110dea 0x139435a800f04f6 0x1c34004800b0b2e 0x174c27c400f802e)) (q (w 0x5c2e48a2b13de 0x56004861b0016 0x542f0830114fd 0xda4004861b1456) (w 0x15b41f68036802b 0x134422f845d07d6 0x1a7c0dd80150972 0x266452180570d92))) (q (q (w 0x1c342d5800b01b6 0x2409c8117002e 0x248c2a38a328047 0xda401186d90057) (w 0x1bb400686f50c36 0x3600780090016 0x1b6400880c90de9 0x4c17382930d92)) (q (w 0x34155827b035a 0x13942e4800f022e 0x5c38680090016 0x3e1b48952801b) (w 0xe840f783010399 0x1cb4076834b018a 0xc04345401184ae 0x1bb400886d90452))))) (q (q (q (q (w 0x5c386800b001e 0x186c43b81c104ae 0x2400682670dea 0x8c0f18014801f) (w 0x99c37a88770382 0x3c35a8009001a 0xb9c49389b88023 0x3c35a80110dda)) (q (w 0x21dc37a81c10c36 0x1724006825704ce 0x3600b870d0012 0x123424c801f0bf5) (w 0x173414f856901ee 0x6d43b2875d07de 0x1c2418b83070696 0xb4c3c183890602))) (q (q (w 0x2c00d82850862 0x1437a82670012 0x271c2ad400f801a 0x77420884c50a9a) (w 0x1fdc3b0828103ae 0x3b434687ef13d6 0x7ea008c26706a6 0x5615780138cf2)) (q (w 0x14e424b8a63080d 0x1bd41a6826703ba 0x13c319401f800a 0x7c4c481fb0052) (w 0x3c37682671462 0x2c00680050dea 0x117a00fc0170e1a 0x1e74531814702de)))) (q (q (q (w 0x1dd429f856d0baa 0x7c011c267062e 0x442cb84e5002a 0x1bd4133800f0dda) (w 0x16ac004800b000a 0x1ad400680170e1a 0x220441d8744802b 0x7c4ef8012803f)) (q (w 0xe141ee830709ca 0x3c376801513d6 0x2c00286f504ce 0x3400b870d0012) (w 0x23740fd40138d6a 0x7e157801581ce 0x1b6407a8751000d 0xc8404184a8800f))) (q (q (w 0x11041808007103e 0x66406080350f06 0x1bd427286c90ece 0x1b640d484d5000a) (w 0xc6a003c69f0d6a 0xecc380402d882a 0x113c2f489c708fa 0xb422f845d0ada)) (q (w 0x19dc00f80070632 0x45451886510c8a 0x99c2d5859709ca 0x5c386800b0022) (w 0xd341a580130012 0x3400286f506a2 0x1e35a800f0dda 0x51c00f83f10ce9))))))) (q (q (q (q (q (q (w 0x8c2ea879d14c6 0x1c18b87750a7e 0x99c2d5859709ca 0x1bd400786ed0022) (w 0x2c00686b5000a 0x1e00b870d0012 0x75c32380150561 0xe1418c81c50332)) (q (w 0x4c00389eb0712 0x99c00786ed0022 0x139435a80050dea 0x5c38680090016) (w 0x26641f74007801a 0xc1c18b82670712 0xc1c01285ab0f06 0x6c3c18389062e))) (q (q (w 0x5c386800b04ce 0x3e00686ed000e 0x75434f8877139d 0x186c16888490042) (w 0x1bb4142800f0dea 0x3e003800d0012 0x460288a191309 0xef41c0805d0731)) (q (w 0xa444c08415005a 0x99c0ee81db13be 0x28c433b866d069a 0x18ca009c0e10046) (w 0x564c481fb0052 0x50c0118a310026 0x99c008859701c2 0x8c00882830b56)))) (q (q (q (w 0x16ac2cb82670286 0x12e40af401381c2 0x277c38882910b7a 0x4c37a861b03ba) (w 0x13940058007001e 0x5400480170e1a 0xd5c32a869f03a6 0x384006835900ae)) (q (w 0x139400986f50c36 0x2c003800f0022 0xd2c00b870d0012 0x1bd430d802a802b) (w 0x2c003800f0026 0x2400b870d09ca 0x1c440ea83d68037 0x12e4382806508ba))) (q (q (w 0x14fc2ad85470c16 0xd2c00d86d9002a 0x4c37a861b01c2 0x13940058007001e) (w 0x5600480170e1a 0x14fc0ee868511b1 0x1044019862b03fe 0x255423582830562)) (q (w 0x2c00880150e4a 0x1c3400780e10b56 0x150a008c007002e 0x5d45238a1d0156) (w 0x1264100401586ae 0x1b6415684d50032 0xe8409e86c9002a 0x342cb85c90696))))) (q (q (q (q (w 0x96c12b861b022e 0x4443b81c104c6 0x1c00780130dea 0x5c38684e50016) (w 0x131c0cd400d8012 0x26144f886490162 0x6e40ee854d0caa 0xac4208828100a2)) (q (w 0x255415a8283126e 0x9a4131800d0e4a 0x384009801104b6 0x165c2728007001e) (w 0x1c342d580090016 0x73c1644007802e 0x1dfc35f40098b7e 0x1b140bc86d48017))) (q (q (w 0x14dc11a400d80da 0xd94066400f8e5e 0x3c314401185b2 0x21743f5400f8932) (w 0x28ac30581130b1a 0x18642dc801d0012 0x181a004c36905b2 0x1d74162858d150e)) (q (w 0x2426e84670027 0x16e400e82d906d2 0x276c38a40098c32 0x3c00ac01d0e22) (w 0x10c37a400f8e26 0x16c40ee88ca802f 0x1c4436c86ed04f6 0x269400487a5003a)))) (q (q (q (w 0x223c37a400988b2 0x5422c8009134a 0x3c238870f0e02 0x28c37640098e26) (w 0x2423a8712801f 0x743f687108013 0x1bb430885d90b46 0x16bc13084a4802b)) (q (w 0x654277880514c2 0x6e0308a3a8033 0x2fa00fc3110791 0x10dc27984b91506) (w 0x62c35a40218e26 0x8638086c90042 0x843ed80170e25 0x8c0c786f48047))) (q (q (w 0x1b2438980210086 0x1b7c4ae80128043 0x1c3a009c36905b2 0x17b438c40218042) (w 0x8e00483e70d6e 0x1afc18f84a30015 0xc7c34e400b8e3e 0x963ed80430dfe)) (q (w 0x17aa005c7130016 0x26f425c890b0ba6 0x167c18f84a306de 0x5c35f86b10d56) (w 0x2c0c5818f02f2 0x2e38980210046 0x10c374818f09e9 0x10dc25185ed0d5e)))))) (q (q (q (q (q (w 0x84389800b0de2 0x5e05988a88017 0x10dc00b88470d7d 0x26f425c8026802f) (w 0x1ac444c84a306d2 0x5cc0c5818f0d7e 0x2cc19a4017802e 0x2c00b87128047)) (q (w 0x8401240178042 0x6a012c713002e 0x1bfc20e84a30b1a 0x940b9818f001a) (w 0x5c021800b003a 0x2e36480210e26 0x3638186e70d65 0x34021863b0de5))) (q (q (w 0x1b1c18f80090e26 0x3600580210e16 0x3400780230d65 0x1c4c005870b0d8e) (w 0x1c4a005c70f0042 0x3600583cf060a 0x5e25986e70dd9 0x2a00dc18b0e71)) (q (w 0x1bd2006c00d002e 0x7439e87150026 0x1f6c05987130b76 0x1ac2009c3cf0e72) (w 0x6c00940178902 0x4e00583cf001a 0x58200dc31f0f05 0x1c4c011802193b6)))) (q (q (q (w 0x2722009c0130036 0x9bc13685550f66 0x1a4435583a309c2 0x10c30c8369004e) (w 0x63c0bc8899002e 0x3400981730316 0x1b240058713003a 0x24386400b8e1e)) (q (w 0xe0018714801b 0x24c437640138016 0x4e009831f0166 0xb242c687e10db1) (w 0x48406780db0c9a 0x16ec15580b300ba 0x3437a870105b2 0x3600580130e26))) (q (q (w 0x3400180210e25 0x1c4a001c01f0016 0xe001800b06be 0x1b2400186630015) (w 0x9dc36f80148007 0x1c5437a85a312e2 0x30a005c7130006 0x1b84388400d8142)) (q (w 0x62009c713003a 0x29f4219837b0262 0x3424c827709ea 0x16d430880130dda) (w 0x1c4438781950006 0x1c340058715003a 0x1a0a009c0090e26 0x16ec006837b0c22))))) (q (q (q (q (w 0x38406d86ed0db2 0x2c00181950026 0x1c4c386870f0e2a 0x18443f640038012) (w 0xc35a800f0bb2 0x7438a87110b46 0x8c437640038e26 0x743888701106e)) (q (w 0x11ec00487130e1a 0xc1af80030e26 0x1ad2001c0450e26 0x127c14c4009801e) (w 0xe00380028017 0x2e005867b0715 0x80a006c0030545 0xc291400f8006))) (q (q (w 0x5600182848027 0x1e1200bc0030895 0xc28640198006 0x600180008037) (w 0x147200fc0030729 0xc2a240218006 0x96001814c8047 0x1452013c0030b29)) (q (w 0xc01e40298006 0xb600182da8057 0xb52017c00300f1 0xc09e40318006) (w 0xe00180048067 0x1c4a002c4d30e19 0xc35a4035800e 0x11d429940038dea)))) (q (q (q (w 0xae453480c6806f 0x176400985f50a56 0x20dc00f40398c22 0xd439b86b48077) (w 0x19fc25c898a807b 0xa437680e103ba 0x7c0038629006a 0x13d2014c03d0e1e)) (q (w 0x298433d800b1162 0x1e0c00f80e114aa 0x32005c267032a 0x540188023005a) (w 0xd2c180800b0dda 0x132c488882d0f06 0x7c0ca80290e2a 0x18a401e82670e1e))) (q (q (w 0x11ec01a8013000e 0x19d2005c0350e02 0x15407382a90f62 0x1c544e58575074e) (w 0x16c400c876f134a 0x18a428282670076 0x14cc3878437000e 0x2c1e78035003a)) (q (w 0x8c422c801e800f 0x1c3c00386ed0012 0x1e00583cf006a 0x1a004c03506be) (w 0x1bb2003c0350bde 0x11643148231000a 0xd42e48009000e 0x2002c00b079e)))))))) (q (q (q (w 0x37c0dc811f0522 0x60bf84c101c2 0x9a003c0050de9 0x74003870d006e) (w 0x8840124007806a 0x6c52f8039044e 0x11ec3c48017005e 0x3c00e80270a66)) (q (w 0x2601a80050dea 0x1f3c01087c70001 0x11ec38787890006 0x3c00e80270a66) (w 0x1c01a80050dea 0x13ba000c0090e2a 0x182c01984b90ace 0x92c127801102e6))) (q (q (w 0xac1b4884903da 0x1c5400086ed002a 0x14cc23d870f0012 0x1e242da8027001e) (w 0x1401a801d0dea 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2743184 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1050 21),(R u101 Z1936 101),(R u127 Z3246 127)⟩,⟨Z334,(R u57 Z1248 57),(R u108 Z2269 108),Z3755⟩,⟨Z546,Z1500,Z2485,(R (R Z4103 u42 42) u106 106)⟩,⟨Z785,Z1609,(R u121 Z2935 121),Z785⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1106 85),(R u101 Z1997 101),Z3306⟩,⟨(R u65 Z437 65),Z1336,Z2344,Z3909⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1521,Z2630,Z4165⟩,⟨Z806,Z1656,(R u57 (R u50 Z2955 50) 57),Z806⟩⟩,⟨⟨(R u65 Z130 65),(R Z1154 u151 151),Z2046,Z3424⟩,⟨Z491,Z1378,Z2389,Z3940⟩,⟨Z651,Z1544,(R u50 Z2770 50),Z651⟩,⟨Z823,Z1799,(R u127 (R u121 Z3038 121) 127),Z823⟩⟩,⟨⟨Z172,(R u20 Z1193 20),(R (R Z2194 u44 44) u171 171),Z3610⟩,⟨Z522,Z1436,(R u127 Z2428 127),Z4035⟩,⟨Z743,Z1582,(R u57 Z2915 57),Z743⟩,⟨Z956,(R u37 Z1875 37),(R u127 (R u121 Z3144 121) 127),Z956⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1066 85),Z1957,(R u127 Z3260 127)⟩,⟨Z346,(R u121 Z1271 121),(R u108 (R Z2273 u106 106) 108),Z3825⟩,⟨Z551,Z1506,(R (R (R u50 Z2562 50) u52 52) u178 178),Z4111⟩,⟨Z789,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2939 121),Z789⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1110 85),Z2011,Z3318⟩,⟨Z459,Z1340,Z2359,Z3918⟩,⟨(R u108 Z595 108),Z1529,Z2642,(R u108 Z595 108)⟩,⟨Z810,(R u50 Z1728 50),(R u57 Z3001 57),Z810⟩⟩,⟨⟨(R u20 Z147 20),(R u85 Z1159 85),Z2055,Z3473⟩,⟨Z502,Z1390,(R Z2406 u63 63),(R (R Z3950 u42 42) u106 106)⟩,⟨Z703,Z1551,(R u56 Z2812 56),Z703⟩,⟨(R u20 Z897 20),(R Z1813 u97 97),Z3052,(R u20 Z897 20)⟩⟩,⟨⟨Z180,(R u56 (R u20 Z1201 20) 56),(R u108 Z2205 108),Z3641⟩,⟨Z529,(R Z1445 u84 84),Z2444,Z4050⟩,⟨Z771,(R u127 Z1586 127),(R u57 Z2922 57),Z771⟩,⟨Z982,(R u101 Z1895 101),(R (R Z3180 u64 64) u190 190),Z982⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1078 21),(R u37 Z1969 37),(R u127 Z3291 127)⟩,⟨Z400,Z1305,(R u101 Z2304 101),Z3895⟩,⟨Z557,Z1512,Z2594,(R (R Z4117 u42 42) u106 106)⟩,⟨Z794,Z1641,(R u121 Z2943 121),Z794⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),(R u56 Z2023 56),Z3323⟩,⟨Z470,(R (R Z1362 u28 28) u155 155),Z2371,Z3925⟩,⟨(R u108 Z604 108),Z1536,Z2681,(R u108 Z604 108)⟩,⟨Z814,Z1765,(R u57 Z3014 57),Z814⟩⟩,⟨⟨(R u20 Z155 20),(R u85 Z1170 85),(R u57 Z2080 57),Z3521⟩,⟨Z513,Z1421,(R u127 Z2416 127),Z3964⟩,⟨Z719,Z1558,(R u127 Z2850 127),Z719⟩,⟨Z926,Z1819,Z3100,Z926⟩⟩,⟨⟨Z286,(R (R Z1230 u84 84) u120 120),(R u108 Z2255 108),Z3661⟩,⟨Z533,(R u21 Z1452 21),(R (R Z2459 u64 64) u176 176),Z4063⟩,⟨Z775,Z1591,(R u57 Z2926 57),Z775⟩,⟨(R u20 Z992 20),(R u37 Z1907 37),Z3205,(R u20 Z992 20)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1083 21),(R u101 Z1986 101),(R u127 Z3297 127)⟩,⟨Z405,(R (R Z1312 u28 28) u154 154),Z2329,Z3902⟩,⟨Z566,Z1516,(R (R Z2618 u52 52) u179 179),Z4131⟩,⟨Z799,Z1651,(R u57 (R u50 Z2948 50) 57),Z799⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1141 21),Z2029,Z3351⟩,⟨(R Z481 u42 42),(R (R Z1366 u28 28) u155 155),Z2382,Z3931⟩,⟨Z618,Z1540,(R u56 (R u50 Z2764 50) 56),Z618⟩,⟨Z818,Z1782,(R u121 Z3028 121),Z818⟩⟩,⟨⟨Z159,(R u20 Z1187 20),Z2170,Z3598⟩,⟨Z518,Z1427,Z2421,(R (R Z3970 u42 42) u106 106)⟩,⟨Z724,Z1570,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z724⟩,⟨(R u20 Z943 20),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u127 (R u121 Z3132 121) 127),(R u20 Z943 20)⟩⟩,⟨⟨Z291,Z1235,(R u108 Z2259 108),Z3668⟩,⟨Z542,(R u85 Z1481 85),(R u108 Z2468 108),Z4070⟩,⟨Z781,(R u127 Z1597 127),(R u121 Z2931 121),Z781⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u37 Z1913 37),Z3209,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1939 101),(R u127 Z3247 127)⟩,⟨Z335,(R u57 Z1251 57),(R u108 (R Z2270 u106 106) 108),Z3756⟩,⟨Z547,Z1501,Z2488,Z4104⟩,⟨Z786,Z1614,(R u121 Z2936 121),Z786⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),(R u101 Z1998 101),Z3309⟩,⟨(R u65 Z441 65),Z1337,Z2345,Z3911⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1524,Z2636,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z807,Z1657,(R u121 Z2973 121),Z807⟩⟩,⟨⟨Z139,(R u85 Z1156 85),Z2048,Z3427⟩,⟨Z496,Z1381,Z2391,Z3945⟩,⟨(R Z669 u69 69),Z1545,Z2799,(R Z669 u69 69)⟩,⟨Z883,Z1801,(R u121 Z3039 121),Z883⟩⟩,⟨⟨Z174,(R u56 (R u20 Z1195 20) 56),(R (R Z2195 u44 44) u171 171),Z3613⟩,⟨Z524,Z1439,Z2430,(R (R Z4039 u42 42) u106 106)⟩,⟨Z757,(R u127 Z1583 127),(R u57 Z2918 57),Z757⟩,⟨(R Z962 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3158,(R Z962 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1959 37),(R u127 Z3261 127)⟩,⟨(R Z348 u69 69),(R u121 Z1274 121),(R u108 (R Z2275 u106 106) 108),Z3854⟩,⟨Z554,Z1507,(R (R (R u50 Z2563 50) u52 52) u178 178),Z4112⟩,⟨Z790,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2940 121),Z790⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1111 85),Z2016,Z3319⟩,⟨Z460,Z1341,Z2365,Z3919⟩,⟨(R u108 Z598 108),Z1530,Z2643,(R u108 Z598 108)⟩,⟨Z811,(R (R Z1734 u33 33) u42 42),(R u57 Z3002 57),Z811⟩⟩,⟨⟨(R u20 Z149 20),(R u85 Z1166 85),(R Z2058 u120 120),Z3501⟩,⟨(R Z507 u106 106),Z1391,Z2409,Z3952⟩,⟨Z704,Z1553,(R u56 Z2813 56),Z704⟩,⟨(R u50 (R u20 Z898 20) 50),(R Z1814 u97 97),(R u108 Z3095 108),(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨Z185,(R u56 Z1202 56),Z2209,Z3645⟩,⟨Z530,(R Z1446 u84 84),Z2450,Z4053⟩,⟨Z772,Z1587,(R u57 Z2923 57),Z772⟩,⟨(R (R Z983 u81 81) u84 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3181 u64 64) u190 190),(R (R Z983 u81 81) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1080 21),(R u37 Z1970 37),(R u127 Z3293 127)⟩,⟨Z401,(R (R Z1309 u28 28) u154 154),(R u101 Z2311 101),Z3896⟩,⟨Z558,Z1513,Z2613,(R (R Z4121 u42 42) u106 106)⟩,⟨Z795,Z1645,(R u121 Z2944 121),Z795⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),(R u56 Z2025 56),Z3325⟩,⟨Z471,(R (R Z1363 u28 28) u155 155),Z2375,Z3928⟩,⟨(R u108 Z606 108),Z1537,(R (R (R Z2696 u84 84) u114 114) u120 120),(R u108 Z606 108)⟩,⟨Z815,Z1770,(R u57 Z3015 57),Z815⟩⟩,⟨⟨Z156,(R u85 Z1171 85),(R u121 Z2102 121),Z3522⟩,⟨Z515,Z1423,Z2417,Z3965⟩,⟨Z720,Z1559,(R u127 Z2852 127),Z720⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3105,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨Z287,(R (R Z1231 u84 84) u120 120),(R u108 Z2256 108),Z3663⟩,⟨Z538,(R u21 Z1456 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4067⟩,⟨Z777,(R u127 Z1592 127),(R u57 Z2927 57),Z777⟩,⟨(R u20 Z995 20),(R u37 Z1908 37),Z3206,(R u20 Z995 20)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1085 21),(R u101 Z1988 101),(R u127 Z3300 127)⟩,⟨Z406,(R (R Z1314 u28 28) u154 154),Z2332,Z3903⟩,⟨Z570,Z1517,(R (R Z2619 u52 52) u179 179),Z4134⟩,⟨Z801,Z1653,(R u57 Z2950 57),Z801⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1142 21),(R u56 Z2030 56),Z3412⟩,⟨(R Z484 u42 42),Z1372,Z2383,Z3933⟩,⟨Z645,Z1541,(R u56 (R u50 Z2766 50) 56),Z645⟩,⟨Z819,Z1785,(R u121 Z3029 121),Z819⟩⟩,⟨⟨(R u20 Z160 20),(R u56 (R u20 Z1189 20) 56),(R (R Z2191 u44 44) u171 171),Z3602⟩,⟨Z519,Z1430,(R u127 Z2424 127),Z3972⟩,⟨Z730,(R Z1577 u63 63),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z730⟩,⟨(R u20 Z944 20),(R u108 Z1852 108),(R u121 Z3137 121),(R u20 Z944 20)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1239 57),(R u108 Z2266 108),Z3670⟩,⟨Z543,(R u85 Z1487 85),(R u108 Z2472 108),Z4072⟩,⟨Z782,(R u127 Z1598 127),(R u121 Z2932 121),Z782⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u101 Z1933 101),Z3210,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1060 85),(R u101 Z1940 101),(R u127 Z3258 127)⟩,⟨Z343,(R u121 Z1265 121),(R u108 (R Z2271 u106 106) 108),Z3820⟩,⟨Z548,Z1503,(R u57 (R u50 Z2490 50) 57),Z4105⟩,⟨Z787,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2937 121),Z787⟩⟩,⟨⟨Z87,(R u85 Z1108 85),(R u101 Z2000 101),(R Z3316 u120 120)⟩,⟨(R u65 Z443 65),Z1338,(R Z2354 u42 42),Z3915⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1525,Z2639,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z808,Z1658,(R u121 Z2976 121),Z808⟩⟩,⟨⟨Z141,(R u85 Z1157 85),Z2050,Z3469⟩,⟨Z497,Z1388,Z2395,Z3946⟩,⟨(R Z670 u69 69),Z1546,(R (R (R Z2802 u114 114) u117 117) u120 120),(R Z670 u69 69)⟩,⟨(R u20 Z894 20),Z1808,(R u121 Z3040 121),(R u20 Z894 20)⟩⟩,⟨⟨Z176,(R u56 Z1197 56),(R u108 Z2201 108),Z3632⟩,⟨Z525,(R Z1442 u84 84),Z2435,Z4041⟩,⟨Z761,Z1584,(R u57 Z2919 57),Z761⟩,⟨Z980,(R u101 Z1889 101),Z3178,Z980⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,(R u37 Z1960 37),(R u127 Z3262 127)⟩,⟨(R Z349 u69 69),(R u121 Z1277 121),Z2276,Z3866⟩,⟨Z555,Z1510,(R (R (R u50 Z2565 50) u52 52) u178 178),(R (R Z4114 u42 42) u106 106)⟩,⟨Z792,Z1634,(R u121 Z2941 121),Z792⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),(R u56 Z2017 56),Z3321⟩,⟨Z462,Z1353,Z2369,Z3923⟩,⟨(R u108 Z600 108),Z1532,Z2645,(R u108 Z600 108)⟩,⟨Z812,Z1751,(R u57 Z3003 57),Z812⟩⟩,⟨⟨(R u20 Z151 20),(R u85 Z1167 85),(R Z2060 u120 120),Z3517⟩,⟨(R Z509 u106 106),Z1392,(R u127 Z2411 127),Z3958⟩,⟨Z710,Z1554,(R (R Z2832 u53 53) u63 63),Z710⟩,⟨(R u50 (R u20 Z899 20) 50),(R Z1815 u97 97),(R u108 Z3097 108),(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨(R Z190 u84 84),Z1216,Z2222,Z3649⟩,⟨Z531,Z1447,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4054 u42 42) u106 106)⟩,⟨Z773,(R u127 Z1588 127),(R u57 Z2924 57),Z773⟩,⟨(R (R Z985 u81 81) u84 84),Z1905,(R (R Z3182 u64 64) u190 190),(R (R Z985 u81 81) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1081 21),(R u37 Z1972 37),(R u127 Z3294 127)⟩,⟨Z403,(R (R Z1310 u28 28) u154 154),(R u101 Z2317 101),Z3897⟩,⟨Z560,Z1514,(R (R Z2615 u52 52) u179 179),(R (R Z4122 u42 42) u106 106)⟩,⟨Z796,Z1647,(R u121 Z2945 121),Z796⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),Z2026,Z3327⟩,⟨Z473,(R (R Z1364 u28 28) u155 155),(R Z2376 u106 106),(R (R Z3929 u42 42) u106 106)⟩,⟨(R u108 Z609 108),Z1538,(R (R (R Z2699 u84 84) u114 114) u120 120),(R u108 Z609 108)⟩,⟨Z816,Z1773,(R u127 (R u121 Z3026 121) 127),Z816⟩⟩,⟨⟨(R u20 Z157 20),Z1180,(R u121 Z2106 121),Z3524⟩,⟨Z516,Z1424,(R u127 Z2418 127),Z3966⟩,⟨Z721,Z1561,(R (R Z2855 u117 117) u120 120),Z721⟩,⟨Z936,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z3111 57),Z936⟩⟩,⟨⟨Z288,(R (R Z1233 u84 84) u120 120),(R u108 Z2257 108),Z3665⟩,⟨Z539,(R u85 Z1475 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4068 u42 42) u106 106)⟩,⟨Z778,(R u127 Z1595 127),(R u57 Z2928 57),Z778⟩,⟨(R u20 Z1001 20),(R u37 Z1910 37),Z3207,(R u20 Z1001 20)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1103 85),(R u101 Z1995 101),Z3302⟩,⟨(R u1 Z408 1),Z1325,Z2333,Z3906⟩,⟨(R (R Z586 u28 28) u140 140),Z1518,Z2627,Z4138⟩,⟨Z804,Z1654,(R u57 (R u50 Z2951 50) 57),Z804⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1143 21),(R u56 Z2031 56),Z3415⟩,⟨Z486,Z1373,Z2386,Z3937⟩,⟨Z647,Z1542,(R u56 Z2767 56),Z647⟩,⟨Z820,(R Z1788 u33 33),(R u127 (R u121 Z3036 121) 127),Z820⟩⟩,⟨⟨(R u20 Z161 20),(R u56 Z1191 56),(R (R Z2192 u44 44) u171 171),Z3604⟩,⟨Z520,Z1432,(R u127 Z2425 127),Z3979⟩,⟨Z731,(R Z1579 u63 63),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z731⟩,⟨(R u20 Z945 20),Z1867,(R u121 Z3138 121),(R u20 Z945 20)⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1242 57),(R u108 Z2267 108),Z3746⟩,⟨Z544,(R u85 Z1493 85),(R u108 Z2473 108),Z4076⟩,⟨Z783,(R u127 Z1599 127),(R u121 Z2933 121),Z783⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u127 Z3239 127),(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1062 85),(R u101 Z1941 101),(R u127 Z3259 127)⟩,⟨Z344,(R u121 Z1268 121),(R u108 (R Z2272 u106 106) 108),Z3823⟩,⟨Z550,Z1504,(R u50 Z2560 50),Z4107⟩,⟨Z788,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2938 121),Z788⟩⟩,⟨⟨Z88,(R u85 Z1109 85),Z2009,Z3317⟩,⟨(R u65 Z450 65),Z1339,Z2358,Z3916⟩,⟨Z594,Z1527,Z2641,Z594⟩,⟨Z809,(R u50 Z1724 50),(R u121 Z2979 121),Z809⟩⟩,⟨⟨Z146,(R u85 Z1158 85),Z2052,Z3471⟩,⟨Z499,Z1389,Z2400,Z3949⟩,⟨(R Z692 u142 142),Z1550,Z2806,(R Z692 u142 142)⟩,⟨(R u50 (R u20 Z896 20) 50),Z1811,(R u121 Z3041 121),(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨Z178,(R u56 (R u20 Z1200 20) 56),(R u108 Z2203 108),Z3635⟩,⟨Z528,(R Z1444 u84 84),Z2439,Z4048⟩,⟨Z763,Z1585,(R u57 Z2921 57),Z763⟩,⟨Z981,(R u101 Z1891 101),(R (R Z3179 u64 64) u190 190),Z981⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1077 21),(R u37 Z1961 37),(R u127 Z3263 127)⟩,⟨(R Z352 u69 69),Z1288,(R u37 Z2278 37),Z3868⟩,⟨Z556,Z1511,(R (R (R u50 Z2567 50) u52 52) u178 178),(R (R Z4115 u42 42) u106 106)⟩,⟨Z793,Z1638,(R u121 Z2942 121),Z793⟩⟩,⟨⟨(R u1 Z102 1),Z1129,(R u56 Z2019 56),Z3322⟩,⟨Z465,Z1358,Z2370,Z3924⟩,⟨(R u108 Z601 108),Z1533,Z2646,(R u108 Z601 108)⟩,⟨Z813,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z3013 57),Z813⟩⟩,⟨⟨(R u20 Z153 20),(R u85 Z1168 85),(R u57 Z2076 57),Z3519⟩,⟨Z512,Z1393,(R u127 Z2414 127),Z3959⟩,⟨Z718,Z1556,(R u127 Z2849 127),Z718⟩,⟨(R u50 Z901 50),Z1818,(R u108 Z3098 108),(R u50 Z901 50)⟩⟩,⟨⟨Z284,Z1222,(R u108 Z2254 108),Z3651⟩,⟨Z532,(R u21 Z1449 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4056⟩,⟨Z774,(R u127 Z1589 127),(R u57 Z2925 57),Z774⟩,⟨(R u20 Z990 20),(R u37 Z1906 37),(R (R Z3184 u64 64) u190 190),(R u20 Z990 20)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1082 21),(R u101 Z1985 101),(R u127 Z3296 127)⟩,⟨Z404,(R (R Z1311 u28 28) u154 154),Z2325,Z3901⟩,⟨Z565,Z1515,(R (R Z2616 u52 52) u179 179),Z4130⟩,⟨Z797,Z1650,(R u57 Z2947 57),Z797⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),(R u56 Z2028 56),Z3328⟩,⟨Z476,(R (R Z1365 u28 28) u155 155),(R Z2377 u106 106),Z3930⟩,⟨Z612,Z1539,Z2753,Z612⟩,⟨Z817,Z1774,(R u121 Z3027 121),Z817⟩⟩,⟨⟨(R u20 Z158 20),Z1182,(R u121 Z2109 121),Z3525⟩,⟨Z517,Z1426,(R u127 Z2420 127),Z3969⟩,⟨Z723,Z1565,(R u56 Z2863 56),Z723⟩,⟨(R u20 Z941 20),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z3112 57),(R u20 Z941 20)⟩⟩,⟨⟨Z290,(R (R Z1234 u84 84) u120 120),(R u108 Z2258 108),Z3666⟩,⟨Z541,(R u85 Z1478 85),(R u108 Z2462 108),Z4069⟩,⟨Z780,Z1596,(R u121 Z2930 121),Z780⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u37 Z1911 37),Z3208,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1104 85),(R u101 Z1996 101),Z3303⟩,⟨(R u65 Z434 65),Z1335,Z2343,(R (R Z3907 u42 42) u106 106)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1519,Z2629,Z4139⟩,⟨Z805,Z1655,(R u57 Z2953 57),Z805⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),Z2044,Z3417⟩,⟨Z488,Z1375,Z2387,Z3938⟩,⟨Z648,Z1543,(R u56 Z2768 56),Z648⟩,⟨Z822,Z1797,(R u127 (R u121 Z3037 121) 127),Z822⟩⟩,⟨⟨Z163,(R u56 Z1192 56),(R (R Z2193 u44 44) u171 171),Z3608⟩,⟨Z521,Z1433,(R u127 Z2427 127),Z4034⟩,⟨Z734,Z1580,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z734⟩,⟨(R u20 Z946 20),(R u37 Z1873 37),(R u127 (R u121 Z3143 121) 127),(R u20 Z946 20)⟩⟩,⟨⟨Z331,(R u57 Z1245 57),(R u108 Z2268 108),Z3752⟩,⟨Z545,Z1496,(R u108 Z2479 108),Z4077⟩,⟨Z784,Z1606,(R u121 Z2934 121),Z784⟩,⟨(R u21 Z1044 21),(R u101 Z1935 101),(R u127 Z3241 127),(R u21 Z1044 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
