import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040468655) (lf 119311441748119) (lf 3277107)) (node (lf 112711552966797) (lf 9076626847213796245654) (lf 15504023779) (lf 109963242962996)) (node (lf 118209782145159) (lf 7121298999747529801888) (lf 1080994217999302828) (lf 139653278580836)) (node (lf 125906229502117) (lf 14027432077) (lf 16980598971) (lf 125906229502117))) (node (node (lf 11074084997) (lf 106114751766697) (lf 16846135515) (lf 3244369)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 57731273252903) (lf 126456051843126)) (node (lf 51131384569877) (lf 1026932878649892996) (lf 16175194289) (lf 51131384569877)) (node (lf 100616656707719) (lf 53331750363153) (lf 2089087) (lf 100616656707719))) (node (node (lf 13355786375) (lf 12550856883) (lf 123709890928797) (lf 1179664)) (node (lf 1946329093) (lf 139101174472861) (lf 62129454243941) (lf 117661166649416)) (node (lf 270353) (lf 127008023109831) (lf 2056371) (lf 270353)) (node (lf 57727112224777) (lf 5839167571) (lf 17114603713) (lf 57727112224777))) (node (node (lf 92918464454791) (lf 846777897163571348) (lf 140202699579599) (lf 139648446742556)) (node (lf 810733704834072708) (lf 140200686117039) (lf 128108608659657) (lf 123159664394326)) (node (lf 123158188531868) (lf 119311039013061) (lf 974935) (lf 123158188531868)) (node (lf 8560118009301034107016) (lf 119311307530389) (lf 3350935) (lf 8560118009301034107016)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 8191327264458147414166) (lf 3277117)) (node (lf 96216999387271) (lf 101717107974313) (lf 63778654560292) (lf 125356405981236)) (node (lf 2147663892) (lf 1459212463588810756) (lf 132507192058031) (lf 139653412798566)) (node (lf 1026919682631049348) (lf 15906611405) (lf 1144052860663316666) (lf 1026919682631049348))) (node (node (lf 11074183301) (lf 132504104607913) (lf 1810525) (lf 3318163)) (node (lf 12013707411) (lf 68723839311901) (lf 64878098825254) (lf 139650191573046)) (node (lf 8117414157133615939732) (lf 47833655336967) (lf 958547) (lf 8117414157133615939732)) (node (lf 127005338427527) (lf 1513271052884049936) (lf 17114718431) (lf 127005338427527))) (node (node (lf 13355901063) (lf 33538661834773) (lf 139103053717661) (lf 92369446043676)) (node (lf 5704425477) (lf 139100905906333) (lf 7047274569) (lf 1638472)) (node (lf 6509830161) (lf 1035941177416278150) (lf 1126035161941164210) (lf 6509830161)) (node (lf 468400752277372936) (lf 14430150867) (lf 16175079617) (lf 468400752277372936))) (node (node (lf 110510650499205) (lf 1499191) (lf 53332555735073) (lf 109962437656616)) (node (lf 3691175955) (lf 35738356260913) (lf 128108608430249) (lf 138552827412566)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 8523800631) (lf 55528088969221)) (node (lf 12483674284) (lf 990910679573217428) (lf 3277077) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 62126769446953) (lf 9076798001593970114710) (lf 3178821)) (node (lf 44531361898505) (lf 105565532897448) (lf 128108474179749) (lf 138550545711156)) (node (lf 155033018785810) (lf 125907840344261) (lf 140203773452463) (lf 138554572243056)) (node (lf 56627600613383) (lf 16040730831) (lf 68727262117948) (lf 56627600613383))) (node (node (lf 1105927) (lf 1466419) (lf 68725718556701) (lf 3219847)) (node (lf 14161207443) (lf 139101174472891) (lf 131407143297191) (lf 123158187999296)) (node (lf 6375858209) (lf 1468229558448218118) (lf 679987) (lf 6375858209)) (node (lf 1035927981128999046) (lf 114912858284177) (lf 140204578824383) (lf 1035927981128999046))) (node (node (lf 2751537159) (lf 522450545680990228) (lf 6510338135) (lf 116558702215196)) (node (lf 83418980840616371454885892) (lf 69823350956087) (lf 62129454227529) (lf 117661971955796)) (node (lf 6509830173) (lf 44535120453641) (lf 958517) (lf 6509830173)) (node (lf 92919941079177) (lf 14430134419) (lf 3162371) (lf 92919941079177))) (node (node (lf 900812293645844612) (lf 531454995955236886) (lf 15101321437) (lf 125355600674856)) (node (lf 712727) (lf 35738289143840) (lf 132506789159081) (lf 1835104)) (node (lf 1315106070263537668) (lf 8560262142083443753096) (lf 17114783975) (lf 1315106070263537668)) (node (lf 12684992677) (lf 1761367) (lf 3309861) (lf 12684992677)))) (node (node (node (lf 4630683653) (lf 1369155863667154960) (lf 123709622493385) (lf 3211591)) (node (lf 7674638256168252850316) (lf 16845873339) (lf 1044961022799544484) (lf 116560447045686)) (node (lf 119859250946194) (lf 125908377247941) (lf 7584153680) (lf 119859250946194)) (node (lf 1324114369164140550) (lf 16040845519) (lf 139105067180221) (lf 1324114369164140550))) (node (node (lf 2617434119) (lf 1378131176279400466) (lf 121510733455517) (lf 109960827043856)) (node (lf 1946329107) (lf 106115557138605) (lf 9076843046387410583718) (lf 131954281152576)) (node (lf 1318945) (lf 113812943986823) (lf 2023635) (lf 1318945)) (node (lf 57727112241189) (lf 132506252353737) (lf 17114833121) (lf 57727112241189))) (node (node (lf 2751602697) (lf 103916265447573) (lf 140202833862875) (lf 126454307012636)) (node (lf 99516339626117) (lf 106115691405495) (lf 7584161865) (lf 1736788)) (node (lf 106113677893777) (lf 468418346611146760) (lf 7852564533) (lf 106113677893777)) (node (lf 8560118009301034123428) (lf 51132995510293) (lf 3252619) (lf 8560118009301034123428))) (node (node (lf 86321394720901) (lf 105015642742935) (lf 15101304993) (lf 138549740404776)) (node (lf 47832446984211) (lf 12953575601) (lf 132507057823917) (lf 126459138850916)) (node (lf 99517145063557) (lf 14631420108) (lf 16577781943) (lf 99517145063557)) (node (lf 15906349229) (lf 423386199232135190) (lf 3309863) (lf 15906349229))))) (node (node (node (node (lf 155655) (lf 12819226791) (lf 118211661586583) (lf 3309875)) (node (lf 918828891648401540) (lf 9076653869361651826838) (lf 15436906723) (lf 116560312827956)) (node (lf 100065692762246) (lf 1613893) (lf 1135039063399170220) (lf 1884262)) (node (lf 125906229436549) (lf 14832738501) (lf 17114816731) (lf 125906229436549))) (node (node (lf 13221568645) (lf 132503030833321) (lf 14698569883) (lf 3342673)) (node (lf 3422724115) (lf 1548349) (lf 64878166204486) (lf 1490998)) (node (lf 3394471143134332092428) (lf 1026937276964839556) (lf 16175177905) (lf 3394471143134332092428)) (node (lf 127005875314855) (lf 62127843385361) (lf 8523792478) (lf 127005875314855))) (node (node (lf 10134610055) (lf 12282388627) (lf 123709890863261) (lf 131951059927056)) (node (lf 3557007381) (lf 103915996946589) (lf 7047274597) (lf 123158724870216)) (node (lf 532513) (lf 127007486173319) (lf 1859795) (lf 532513)) (node (lf 57727649128457) (lf 5704933395) (lf 16980517089) (lf 57727649128457))) (node (node (lf 110510650499207) (lf 828761849185206420) (lf 1843297) (lf 98967321215016)) (node (lf 954862087049461892) (lf 140200551866551) (lf 128108608659625) (lf 126458199326806)) (node (lf 123158188531856) (lf 128107668906181) (lf 974903) (lf 123158188531856)) (node (lf 1433773) (lf 117112149942421) (lf 3178761) (lf 1433773)))) (node (node (node (lf 1204359) (lf 8781505959783715618958) (lf 9076798002144061571222) (lf 3211583)) (node (lf 113261375783055) (lf 106115288719529) (lf 522474738158174244) (lf 126455917625396)) (node (lf 1476558856) (lf 1459221259681832964) (lf 140203907735759) (lf 1966192)) (node (lf 1368103) (lf 14832738445) (lf 2072701) (lf 1368103))) (node (node (lf 13221666949) (lf 132504104607889) (lf 68725987057749) (lf 3285391)) (node (lf 14161191059) (lf 68723570810909) (lf 131407277777095) (lf 109964048269376)) (node (lf 8117414157133615939724) (lf 56629748359175) (lf 958515) (lf 8117414157133615939724)) (node (lf 127005875298439) (lf 1513271053890756624) (lf 17114718399) (lf 127005875298439))) (node (node (lf 13356032135) (lf 33538661720085) (lf 9298167940976811278492) (lf 100066027552796)) (node (lf 5704687637) (lf 9298023808194401632412) (lf 7047274537) (lf 131954818023496)) (node (lf 6510092321) (lf 1035945575865442438) (lf 1024117) (lf 6510092321)) (node (lf 468400752277356552) (lf 14698586323) (lf 139654890127552) (lf 468400752277356552))) (node (node (lf 110512261111941) (lf 279253416822489110) (lf 53332622934048) (lf 116559507521576)) (node (lf 5838659603) (lf 35738356162593) (lf 132506789388489) (lf 139652339056726)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 7986798679) (lf 55528894275589)) (node (lf 11879686309) (lf 972894631594852500) (lf 3277083) (lf 11879686309)))) (node (node (node (lf 2483101701) (lf 62125695639569) (lf 123709622509781) (lf 3195205)) (node (lf 6493974569610265067656) (lf 105565532881064) (lf 130307497435301) (lf 139650057355316)) (node (lf 120407060603027) (lf 125908377215173) (lf 131407143362735) (lf 139654083887216)) (node (lf 56628540137479) (lf 14966972615) (lf 8389361724) (lf 56628540137479))) (node (node (lf 1543577607) (lf 3691421747) (lf 123709890978005) (lf 85771570872336)) (node (lf 14161240211) (lf 103916399665309) (lf 9076870068535266394310) (lf 125357211287616)) (node (lf 6375858199) (lf 1468229559387742214) (lf 64878971338802) (lf 6375858199)) (node (lf 1384489) (lf 123709085556937) (lf 140203773386943) (lf 1384489))) (node (node (lf 4899020807) (lf 522446697188851732) (lf 8523620447) (lf 117658213859356)) (node (lf 99516339626131) (lf 8523358271) (lf 7047258185) (lf 123159530176596)) (node (lf 4362346513) (lf 57729259986953) (lf 8389566565) (lf 4362346513)) (node (lf 101716168335497) (lf 14698569875) (lf 3187075) (lf 101716168335497))) (node (node (lf 900812294115631238) (lf 531458844581478422) (lf 123709890961617) (lf 126455112319016)) (node (lf 3691175943) (lf 35738289045536) (lf 1080992019110461608) (lf 131956428636256)) (node (lf 99517413531813) (lf 1695949) (lf 17114783959) (lf 99517413531813)) (node (lf 11611185293) (lf 65427317907527) (lf 3162407) (lf 11611185293)))) (node (node (node (lf 4630814725) (lf 106114751783081) (lf 119311374647496) (lf 3260743)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 1062975421309026468) (lf 117659958689846)) (node (lf 1286173) (lf 125907840311429) (lf 7584153648) (lf 1286173)) (node (lf 100617059377319) (lf 16040714383) (lf 16980484317) (lf 100617059377319))) (node (node (lf 4765048839) (lf 12282405043) (lf 139103053766813) (lf 116557896908816)) (node (lf 3556941843) (lf 106115557138589) (lf 9076870068535266164902) (lf 138551351017536)) (node (lf 270365) (lf 127008023060679) (lf 2023603) (lf 270365)) (node (lf 26940786663433) (lf 123709085524113) (lf 17114833089) (lf 26940786663433))) (node (node (lf 4899086345) (lf 101716973625493) (lf 123710025162959) (lf 1277980)) (node (lf 117108525670533) (lf 140200686117051) (lf 7584161833) (lf 131955623329876)) (node (lf 123705863938193) (lf 119310502125765) (lf 7852433461) (lf 123705863938193)) (node (lf 8560081976655523119240) (lf 522468140014780484) (lf 3260675) (lf 8560081976655523119240))) (node (node (lf 95118293082253) (lf 7010591510958326464662) (lf 15101272273) (lf 139649252048936)) (node (lf 5838921751) (lf 12953559225) (lf 139104127590605) (lf 1867876)) (node (lf 125906229469349) (lf 14027432133) (lf 16577650871) (lf 125906229469349)) (node (lf 15906218125) (lf 531476438915366934) (lf 3326247) (lf 15906218125))))) (node (node (node (node (lf 141838207991812) (lf 16040452263) (lf 122609976533143) (lf 3178813)) (node (lf 918828892453707908) (lf 9076653868811560468630) (lf 1876069) (lf 117659824472116)) (node (lf 117657878806662) (lf 55531042054213) (lf 140203907735783) (lf 131956831289446)) (node (lf 810742502202318980) (lf 15906480325) (lf 17114816699) (lf 810742502202318980))) (node (node (lf 11074117765) (lf 106114751766673) (lf 16846119067) (lf 3195219)) (node (lf 10134659219) (lf 35738221977629) (lf 64878166204454) (lf 131953610063926)) (node (lf 88521223397525) (lf 1630279) (lf 132507057660081) (lf 88521223397525)) (node (lf 127004935774343) (lf 62128917192721) (lf 8523792446) (lf 127004935774343))) (node (node (lf 13355835527) (lf 12550824083) (lf 139103053717709) (lf 138548129792016)) (node (lf 5704491029) (lf 139100905971885) (lf 57731273498665) (lf 125357748158536)) (node (lf 794657) (lf 127008023044231) (lf 1859763) (lf 794657)) (node (lf 468400752277372964) (lf 5839151123) (lf 16980517057) (lf 468400752277372964))) (node (node (lf 110512261111943) (lf 846776247694688404) (lf 53332690051153) (lf 100066832859176)) (node (lf 1237015) (lf 140200551833775) (lf 132506789404873) (lf 1753174)) (node (lf 1351717) (lf 119310502109321) (lf 8523800679) (lf 1351717)) (node (lf 1532077) (lf 121510330671253) (lf 3195149) (lf 1532077)))) (node (node (node (lf 9798992004) (lf 1450033) (lf 9076770979996205891734) (lf 3277119)) (node (lf 113261375774854) (lf 106115288703145) (lf 522474738158174244) (lf 1474612)) (node (lf 2147663880) (lf 1459221260487139332) (lf 140203907735727) (lf 2064508)) (node (lf 30239321546759) (lf 15906480269) (lf 8389558364) (lf 30239321546759))) (node (node (lf 13221798021) (lf 8855301943827497320616) (lf 53332555767837) (lf 3252619)) (node (lf 10403111059) (lf 1423205656064065564) (lf 131407277777063) (lf 116561118134336)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 974931) (lf 8117414157133615890572)) (node (lf 819750800968704134) (lf 123709085573321) (lf 17114587327) (lf 819750800968704134))) (node (node (lf 7305658333200028598407) (lf 270245118056103956) (lf 1826911) (lf 105563585773596)) (node (lf 46732801187861) (lf 1564735) (lf 57731273269289) (lf 138551887888456)) (node (lf 2214830097) (lf 1646665) (lf 958565) (lf 2214830097)) (node (lf 97318121824421) (lf 14295916691) (lf 139654084690112) (lf 97318121824421))) (node (node (lf 110512261177481) (lf 531458844581576742) (lf 53332622835744) (lf 117659019165736)) (node (lf 188423) (lf 35738221944865) (lf 132506789388457) (lf 125359358771296)) (node (lf 1315079681179164676) (lf 8560262138234951729288) (lf 7986798647) (lf 1315079681179164676)) (node (lf 12685025453) (lf 990909030104334484) (lf 3178789) (lf 12685025453)))) (node (node (node (lf 4630585349) (lf 62126769446929) (lf 119311441764553) (lf 3227973)) (node (lf 7674566190327676371080) (lf 12819341499) (lf 1062977070778040516) (lf 105565330604086)) (node (lf 119857237680274) (lf 117111478853765) (lf 1144046262788145326) (lf 139654889193596)) (node (lf 1324087979945549830) (lf 16040714439) (lf 68727262117948) (lf 1324087979945549830))) (node (node (lf 2617319431) (lf 3557187603) (lf 123709890977949) (lf 92368640737296)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 9076870068535266394278) (lf 126456722931776)) (node (lf 423372451980984334) (lf 118211393167559) (lf 2056439) (lf 423372451980984334)) (node (lf 26940786663461) (lf 132505178579145) (lf 9408965512754617893054) (lf 26940786663461))) (node (node (lf 2751537157) (lf 522450545680875540) (lf 8523604055) (lf 123155772080156)) (node (lf 117108525670547) (lf 8523341879) (lf 7047258153) (lf 125358553464916)) (node (lf 6509830161) (lf 468414498119122952) (lf 8389566549) (lf 6509830161)) (node (lf 101716168319113) (lf 981902380739747986) (lf 3195139) (lf 101716168319113))) (node (node (lf 900812294115631236) (lf 105015777091751) (lf 123709890961569) (lf 1376296)) (node (lf 5838659591) (lf 35738154827808) (lf 139104396091621) (lf 138553498501216)) (node (lf 95119098552453) (lf 1794253) (lf 17114783927) (lf 95119098552453)) (node (lf 15906218149) (lf 52232641372183) (lf 3211559) (lf 15906218149)))) (node (node (node (lf 9463472261) (lf 132503030849705) (lf 123159866687688) (lf 3342663)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 1062977070777794724) (lf 123157516910646)) (node (lf 51129505521685) (lf 125908377182341) (lf 62129386946608) (lf 51129505521685)) (node (lf 96218610196615) (lf 1712209) (lf 16980484285) (lf 96218610196615))) (node (node (lf 10134560903) (lf 12550840499) (lf 123709890928845) (lf 117657408552976)) (node (lf 5704425491) (lf 139101174472885) (lf 9076870067985174806694) (lf 139650862661696)) (node (lf 4362346525) (lf 118210990497927) (lf 2056419) (lf 4362346525)) (node (lf 57727112241161) (lf 132505178546321) (lf 17114734817) (lf 57727112241161))) (node (node (lf 4899282953) (lf 103915996881045) (lf 140202833862871) (lf 131951865233436)) (node (lf 117110136348821) (lf 106115691372719) (lf 7047028777) (lf 138552693194836)) (node (lf 123708011454621) (lf 110514274869385) (lf 1040503) (lf 123708011454621)) (node (lf 8560118005452542083208) (lf 522468140014780436) (lf 3293443) (lf 8560118005452542083208))) (node (node (lf 112710479126669) (lf 9076653869361651925158) (lf 123709622460577) (lf 100067638165556)) (node (lf 47832446984199) (lf 12953526449) (lf 139104127590573) (lf 131956697071716)) (node (lf 125905424130181) (lf 14832771277) (lf 17114833147) (lf 125905424130181)) (node (lf 12819243183) (lf 531472590289027094) (lf 3244337) (lf 12819243183))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 9076798002144061571270) (lf 3195197)) (node (lf 148435143614470) (lf 106115288719541) (lf 63778654560324) (lf 123157382692916)) (node (lf 1543675913) (lf 55531042021381) (lf 132507192058063) (lf 138553901154406)) (node (lf 1026915284316102788) (lf 13758931085) (lf 16846119099) (lf 1026915284316102788))) (node (node (lf 13221601413) (lf 106114751733905) (lf 9224371956933029675162) (lf 3277139)) (node (lf 10403094675) (lf 68723839311925) (lf 531481937547149350) (lf 138550679928886)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 8892402629997261095088) (lf 8117288054694580748428)) (node (lf 127005875364007) (lf 1513262256791027728) (lf 69826907979838) (lf 127005875364007))) (node (node (lf 11208417415) (lf 1482805) (lf 121510330736797) (lf 139647641436176)) (node (lf 3556941829) (lf 139100905971869) (lf 7584161895) (lf 126457259802696)) (node (lf 4362346513) (lf 963883583378350214) (lf 1728691) (lf 4362346513)) (node (lf 468396903785332744) (lf 1522263958689046546) (lf 16980385985) (lf 468396903785332744))) (node (node (lf 92918464454789) (lf 846777897163456660) (lf 53332690051105) (lf 105564391079976)) (node (lf 188435) (lf 1581121) (lf 132506789404841) (lf 131955757547606)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 8523800663) (lf 55528894308389)) (node (lf 1532079) (lf 990910679573217476) (lf 3211535) (lf 1532079)))) (node (node (node (lf 1089541) (lf 35737416572945) (lf 9076798002144061472918) (lf 3350935)) (node (lf 1187857) (lf 105565532897460) (lf 130307497681061) (lf 131953475846196)) (node (lf 2147647496) (lf 117111747322053) (lf 140203773452495) (lf 2080894)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 8389558332) (lf 56628540153895))) (node (node (lf 7231862348606289805445) (lf 8855301943827497320592) (lf 68725987057693) (lf 3187075)) (node (lf 12013723795) (lf 106115557187765) (lf 128108608413863) (lf 117660629778496)) (node (lf 6375612439) (lf 1468220762355195910) (lf 974899) (lf 6375612439)) (node (lf 1035923583082487942) (lf 132505178595529) (lf 140204578824415) (lf 1035923583082487942))) (node (node (lf 1122313) (lf 522450545680990244) (lf 69825498701911) (lf 109961632350236)) (node (lf 46732801122309) (lf 4362592311) (lf 7584161893) (lf 139651399532616)) (node (lf 4362346525) (lf 40136939708425) (lf 958549) (lf 4362346525)) (node (lf 101716168335525) (lf 14698602707) (lf 138554573062336) (lf 101716168335525))) (node (node (lf 756683911430455428) (lf 531458844581576726) (lf 53332488618016) (lf 123156577386536)) (node (lf 450583) (lf 35738289143856) (lf 128108474212521) (lf 126458870415456)) (node (lf 1315106069458231300) (lf 8560262142083443769480) (lf 7986667575) (lf 1315106069458231300)) (node (lf 15906250925) (lf 990910679573102740) (lf 3260709) (lf 15906250925)))) (node (node (node (lf 2483200005) (lf 1369155862660448272) (lf 123709622509769) (lf 3342661)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 1062977070778040484) (lf 109963377180726)) (node (lf 119859250954395) (lf 125907571875973) (lf 1974385) (lf 119859250954395)) (node (lf 1324114368224616454) (lf 13893165199) (lf 139105067180253) (lf 1324114368224616454))) (node (node (lf 4764803079) (lf 3691405331) (lf 139103053766869) (lf 105562780467216)) (node (lf 1220629) (lf 139100906021021) (lf 8781695141208057757862) (lf 1572928)) (node (lf 423372451980951566) (lf 127007486189767) (lf 2023651) (lf 423372451980951566)) (node (lf 22542605918217) (lf 123709085556881) (lf 17114833137) (lf 22542605918217))) (node (node (lf 4899020805) (lf 103916265447589) (lf 123710025195735) (lf 125354795368476)) (node (lf 117110136283283) (lf 1432213955031851062) (lf 57731139051561) (lf 126458065109076)) (node (lf 6510092321) (lf 468418346611163144) (lf 8389566517) (lf 6510092321)) (node (lf 6789194545579406164104) (lf 1744981) (lf 3227907) (lf 6789194545579406164104))) (node (node (lf 147335631970308) (lf 101717107859607) (lf 123709890896033) (lf 131952670539816)) (node (lf 5838921751) (lf 12953575613) (lf 132507057823949) (lf 139653010145376)) (node (lf 125905692598437) (lf 1794255) (lf 16577781975) (lf 125905692598437)) (node (lf 12684992653) (lf 531476438915366982) (lf 3260711) (lf 12684992653)))) (node (node (node (lf 10000343173) (lf 106114751783057) (lf 123159866671304) (lf 3211601)) (node (lf 1204243) (lf 16845856923) (lf 1892455) (lf 125356540198966)) (node (lf 51131384602653) (lf 954875284611965060) (lf 16175194349) (lf 51131384602653)) (node (lf 127005338443943) (lf 62128917192777) (lf 1139548160517701820) (lf 127005338443943))) (node (node (lf 11208302727) (lf 12148170899) (lf 139103322218709) (lf 123154966773776)) (node (lf 46732801122323) (lf 139101174472877) (lf 1908841) (lf 116561655005256)) (node (lf 6509830173) (lf 127007083520135) (lf 2056403) (lf 6509830173)) (node (lf 26940786647049) (lf 1728595) (lf 17114734785) (lf 26940786647049))) (node (node (lf 79791760605864921497911300) (lf 846777897163571364) (lf 140202699612375) (lf 138548935098396)) (node (lf 117110136283269) (lf 140200686117047) (lf 132506789404901) (lf 139652204838996)) (node (lf 123708011454609) (lf 119310502125705) (lf 974951) (lf 123708011454609)) (node (lf 8560118009301034123400) (lf 522464291522641940) (lf 3326211) (lf 8560118009301034123400))) (node (node (lf 112710479093893) (lf 9076653869361651925142) (lf 8302034753247350751392) (lf 105565196386356)) (node (lf 118209782145171) (lf 12953526433) (lf 130307497500845) (lf 138553766936676)) (node (lf 99517413499013) (lf 15906513101) (lf 16980599003) (lf 99517413499013)) (node (lf 11879702671) (lf 531476438915268630) (lf 3326257) (lf 11879702671))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5e09e82cf05e1 0x1c6635084c70d49 0x9ee13d853b0505 0x422141c45f06f1) (w 0x8ec13f471b8196 0x3640bc82668e3b 0x15a416a85a68e3f 0x1c8e1e083fa8e43)) (q (w 0xb6e16d82e103d1 0xfe2170c4e906d5 0x20a1fcc3ff0a5a 0x11441fc4083870e) (w 0x156c065825087ff 0x1184203452d8466 0x114c39047258ae6 0x14ec2a284b48e4f))) (q (q (w 0x1cae07b81088e53 0x9940bd81730a01 0x1cb62a383e3070a 0x49c09682970231) (w 0x14bc29883fa8e5f 0x3ec119826e8e63 0x1cd61e083dc8e67 0x1cde2b780fb07f9)) (q (w 0x14e420747398782 0x116c19a84098812 0x37c18a83ea881f 0x1cf606182508e77) (w 0x17da1ffc0f107fd 0x13d436a45f78c56 0x12e239fc6db0dba 0x1d0619d85770346)))) (q (q (q (w 0x10323a1c33b0971 0x8cc12947458676 0x1d2618783e68e8f 0x9823a5c55d0b49) (w 0x8840f4474d8a76 0x1d462a887468e9f 0xfba3a9c0130022 0xb341794755861e)) (q (w 0x954295824c8eaf 0x9562ae85a6849b 0x9823acc1a10501 0x323adc0d7047e) (w 0xb3413f475d867a 0x1d861e483e88ebf 0xf7a3b1c57504fd 0x11241f447658782))) (q (q (w 0x111c06a83ee8ecf 0x90c0064769861e 0x1db616382608ed7 0x7a23b7c19b04f5) (w 0x153c3b2477185c6 0x14e42a382808ecb 0x1dd629883de8ee7 0x1dde27481a503bd)) (q (w 0x15e419f876b0501 0x44c213476b8346 0x15ec140411387a6 0x1db611d876c8ef3) (w 0x1dee278822903bd 0x1df621782ab0b21 0x1d523bfc4210a91 0x13c1b84755888e))))) (q (q (q (q (w 0xc4c24c4781873a 0x1e162c385488f07 0x140a3c3c2d305e5 0x1e2624a849903ea) (w 0x140c0f781f503c1 0x1e3616281e88f17 0x1e323c7c42907d9 0xaa42c8478d856a)) (q (w 0x159c22783f68f23 0x1e4e27d849487ef 0x15223cac4fb092d 0x7a2122c2450b02) (w 0x122a15bc2b70592 0x17842ef479782ce 0x2d611f80b48bbf 0x7a22f0c2410a91))) (q (q (w 0x15bc39947998482 0x1e6e2c281e88e67 0x4323cec2a705e9 0x175c002479f81ca) (w 0x15542c845d78bb2 0x1e8626b83548bb3 0x1e823c2c3cf0f09 0xa9c2ec47a180ba)) (q (w 0x1e9607281088f47 0x7a23d3c23b04bd 0xb342d247a9833e 0x1d1e06587468f57) (w 0xd523d6c1810f4d 0xabc0f447af80ba 0xb0c15981e88f63 0x94a3dac64d0f67)))) (q (q (q (w 0x31432e47758eea 0x1ee60f882608f6f 0x9923ddc0ef0e35 0x16c31a47bd8462) (w 0x13f424b463580ba 0x1f0618183de8f7f 0x1f0e0ab81510c99 0x17462e985d10009)) (q (w 0x4322e9c30307b5 0x2dc08447c581e6 0x15bc16782728f8f 0x1f2e07b86a48f93) (w 0x9ae139852f04d5 0xfa2139c23304e1 0x9c2297c0b70852 0x12623e6c3fd0a62))) (q (q (w 0xa6416547cf863a 0x154c2c647d183f2 0x1f56063810e8fa7 0x15223ebc31d07dd) (w 0x1cd23ecc3cd0486 0x1f6e066855b085a 0x15223eec3c90815 0x16d214ec29f053a)) (q (w 0x79c2c281ad05c6 0xa7e10782f4835b 0xb2a171c2b90f61 0x154c2ca47b183e2) (w 0x1f8618183ee8fbf 0xbd23f1c3c907d5 0x169a3f2c2a9029e 0x17623f3c45505a6)))))) (q (q (q (q (q (w 0x1fa615585d98862 0xf723f5c0c50c95 0x120425c47ed8862 0x2400381048fdf) (w 0x1fce28881e88fe3 0x101a3fac45b080d 0x10323fbc3cf08ae 0x1fe62bd80ff07a2)) (q (w 0x1fee02e80590c71 0x187c309c6310c25 0x12402582808ffb 0x20060b282668fff) (w 0x12d2401c3950a29 0x62c25248058902 0x1c8622a8720900f 0xa02404c3250979))) (q (q (w 0x20360c5880b81ca 0x98c13082950f61 0x203e1d183588f63 0x1642408c3bf07f9) (w 0x9f2409c4290a96 0x1f7240ac57505be 0x152c1ee47dd8826 0x1b1a40bc4310782)) (q (w 0xff240cc4dd0996 0x10425c481b864e 0x1c8e2b08722903b 0x151412f481f88aa) (w 0x208e2a282629043 0x12412c38d0109 0x117420445df8bbe 0x137c2bb84b8904f)))) (q (q (q (w 0x135437e48298902 0xb74171482b89b6 0x1f9e2b387e6905b 0x98a3b8c2e50ee1) (w 0x81413e482f8306 0x1c741018280840b 0x15e438e42038476 0x1ee63dc82629063)) (q (w 0x1522400c2a31001 0xaa42ec48338532 0x20de3b8871c906b 0x20da41cc0250259) (w 0x15d438e48378aea 0xc4c0c3483b85be 0x1b2c1098638907b 0x210621f83e8907f))) (q (q (w 0x210e27b83110929 0xac615f82b103d1 0xafe2ad80cd0fd9 0x193a3f6c32506d1) (w 0x1b2a422c6cd0552 0x61a423c4dd09b6 0x20a424c02503e6 0x105c2074083804e)) (q (w 0x1f462cc87d0881f 0x1dda41dc2871075 0x156c3a3477780ca 0x1f2607d87c88e8f) (w 0x1240dc56b1035 0x175400245dd8bba 0x162ed80048bab 0x8e22edc6010471))))) (q (q (q (q (w 0x189c1e342398c06 0xf1e31283c68c03 0x17922f9c62f0be5 0x18c430345e58c62) (w 0x175631885d48c07 0x18521e3c631078d 0x18ac2f746078c5a 0x1856315861a8bdf)) (q (w 0x1772002c62b0009 0x183c2fd45dd8c52 0x17fe30785fe8bf7 0x1cca307c1670911) (w 0xc54006461b859e 0x10fc1f483ef079a 0xa94153865e8c4b 0x137426a86c48c4f))) (q (q (w 0x13ac18983708c53 0x15643cb462b8772 0x18be2ab858e8c5b 0x18c616780fb04dd) (w 0x12e23cbc5530b1d 0x21360d1884b8af2 0x622117c1fd045d 0x13a43bb81dd03d6)) (q (w 0xb2c130484f834a 0xb2e2a085850f72 0x21460bd823f04c5 0xbc23b1c7710ec5) (w 0x153436a485385a6 0x85417948558a9e 0x21660bc826290af 0x133c344485b8476)))) (q (q (q (w 0x133c389485d8d1e 0x133c352485f8e02 0x134c38048618d3e 0x136436248638d9e) (w 0x133c38846c5899e 0x133c38248658dfe 0x153437f48678986 0xb3c34b48698a96)) (q (w 0x15342a8868890d7 0x21be154871690db 0x21c628281a30969 0x21ce2ba84ed0902) (w 0x97a43ac0e50819 0x212409648778052 0x154c244487984ce 0x21f6062810e90f7))) (q (q (w 0x140243fc1650915 0x84428d488183ea 0x89410f81e89107 0x72c027809c843f) (w 0x8960d981651092 0x422442c0ef04dd 0x63c252488781de 0x222e069800c9113)) (q (w 0x99428085410b3d 0x4b4424807b00fa 0x306060810e911b 0x177a447c21105e9) (w 0x32405e889181e6 0x422449c10f021a 0x177a44ac0e9017a 0x2254449805500a2))))))) (q (q (q (q (q (q (w 0x225e11b826e9127 0x39c084489981d2 0x42244ec0bd1137 0x1e9a406c1c5101a) (w 0x136c28d489f850e 0x228e298826e9143 0x992452c55f0945 0x22a605b88a782ca)) (q (w 0xfb444681fb0105 0x112406e859f025a 0x4b442482648107 0x20a455c44901ba) (w 0x17a2041c8ab0a82 0x35c00645e9800a 0x3bc08648ab867a 0x12240b48308915b))) (q (q (w 0x2032457c54d090e 0x1e9c1308165016e 0x20362bd823b050e 0x32458c2cf05e5) (w 0x2e408448b381be 0x63c25348b581d2 0x21d643a8108916f 0x222245cc33906d1)) (q (w 0x3741f448bb8ad2 0x1c9245fc449117b 0x11143a44725866a 0x230e06f83e89183) (w 0x231602e830506b1 0x1a603c80690139 0x168a463c28704fd 0x9fa464c55d08a6)))) (q (q (q (w 0x2dc08480e50f56 0x15ec11d828704c2 0x1c023d5c55d0d46 0x424072883b0912) (w 0x1e9c1308165016e 0x1eac351823b050e 0x215426d82110d6e 0x3bc0df810c8f57)) (q (w 0x1eac26d86fb0912 0x1b940a288551142 0x1eac15e86b68f57 0x4323d5c8a10422) (w 0x5943d3485580ba 0x1a8c37d8489050e 0x84435b48cb89b6 0xc0c05b878e919b))) (q (q (w 0xe7c1ac810f08de 0xcec32c435980ba 0x2244086478f8c9e 0x22d40df81690c2e) (w 0x1bec32d8489115e 0x22461e4835907ae 0x15f4241823f0a91 0xcec19e87090206)) (q (w 0xf2420a84070816 0x233c2dd86ce919f 0x21d2467c2691112 0x1c241f4833b016e) (w 0x16ec3678889082a 0x233c226846b0852 0x222438448758792 0x21d643a85730aee))))) (q (q (q (q (w 0x145c04188911195 0x233426d83c90366 0x20c2a686fa8107 0x5143d588a10dca) (w 0x35c080800c8107 0x97c130840b0052 0x15ec11d8287082a 0x16ec1e486a90d9e)) (q (w 0xc0c2a6848c9123 0x105412f83e702ca 0x1aa4367823b050e 0x11ac21485bb0e02) (w 0xd644668891089a 0x224646484db0792 0x1aac20a88bf02c1 0x2324448856310ea))) (q (q (w 0x84423183c906b2 0x51404186e509b6 0x2332041c7ab1142 0x20e4508083057a) (w 0x1c323d5c42b0b19 0x1eac38648758b1e 0x224604186d910d2 0xc9419d88a50e0d)) (q (w 0x1a9c45d87069143 0x15cc2bd85770e2a 0x11ac29781089177 0x101c206844d01ca) (w 0x1b3420a88bb1142 0xf2426d814506b2 0xe1c01383208a5f 0x228606e812d07da)))) (q (q (q (w 0x10544508159107d 0xa8c1e480dd07d2 0x21a428b88750cb6 0x22fe20a83e89177) (w 0x193435588cb81ba 0x10bc45d88cd8792 0x21a4297858d0852 0x136c1e4814506b2)) (q (w 0x146c44880830422 0x22404d435989b6 0x7a4006836106ca 0x8fc45083e907da) (w 0x1ec1328547047a 0x564096884900f2 0x1b4432980dd0576 0x1634214842b085e))) (q (q (w 0x84c108863d0d5e 0x1ba428d81b3041a 0x20c26d886906b2 0x188c2ff82188107) (w 0x86617382138752 0x1a8a1acc2870ed9 0x43405b835901de 0x86610c8059021e)) (q (w 0x9941acc0b7021d 0x122411d8165037e 0xd8631188930d46 0xd841d4820f0d6d) (w 0x99411d82908a5f 0xe40e345ff84ce 0x14ba31ec051021a 0x11bc1a682c70432)))))) (q (q (q (q (q (w 0x866041854d028a 0x19721b0c2bd06c1 0x16408780c50b8a 0x48a1b0c3610752) (w 0x179432d8077018a 0x193203bc3a90c3e 0x164107810f018a 0x14bc15180768247)) (q (w 0x11bc10c83610246 0x121c183834d028a 0x1de386854d0106 0x153424383050d91) (w 0x5940e3407780ee 0x15dc19d84068247 0xb9c1a682128433 0xd8619a83788427))) (q (q (w 0x23041f48409086e 0x14be34c83c9082a 0x6418485df0c2d 0x8ec14382608bcb) (w 0x2124077852e9093 0x43c08680b701ca 0x113415e821300b2 0x22ba109c46f08d6)) (q (w 0x14be1d4861f0c26 0x184e1e484150815 0x184a448c34d0a5d 0x1ab435e80e50ae6) (w 0x224402c820f021a 0x1dc041821308a6 0x514235844d08de 0x22462e286a48427)))) (q (q (q (w 0x2dc087805d0a5d 0x224e15e88911092 0x224c297805d1159 0xe842e2883e8a5f) (w 0x23e237852f011e 0x14be36585b70d9d 0x20fe35c85b70d79 0x17fc449c1650911)) (q (w 0x20fc09982f10546 0x174087810d016e 0x153404181b30a5e 0x20c109808f08a6) (w 0x1de0a2846b00ee 0x404047c0ff0019 0x1de03b870c8427 0x342297c7fd0751))) (q (q (w 0x163403b40d18bd2 0x5942ff40778a9a 0x1ff60a2846a8bd3 0x22be02a80c9021d) (w 0x1aea45dc54d0911 0xaec32f483f907e 0xaf442448cf857a 0x17f62eb85fc91a3)) (q (w 0x1752469c78d04c9 0xaf43d340e781ce 0x224434a48d5850e 0xf2445f48918d4e) (w 0x235e1ec8486917f 0x1c3a46cc55d0b45 0x237635b88db8b76 0x16ec35c48df8e1a))))) (q (q (q (q (w 0x171438948e18b6e 0x342471c8e10d7a 0x16fc38a40ed81da 0x238e47187110d76) (w 0x99a466c8cd0d59 0x1b72472c287119e 0x12ca473c6cd117e 0x141427288e98676)) (q (w 0x23b61e483ec91d7 0x1c2c477c5b70e1d 0x2324041870d11e3 0x23d62af84a691e7) (w 0x232a47bc05d06ad 0x8ec46348cb8792 0x43c05080ec918f 0x10bc1238145021a))) (q (q (w 0x3b60b481bf0856 0x3247cc0a101a1 0x17408748fb805a 0x1a6445f869691fb) (w 0x23cc07688ba917f 0xfa203bc6fb00ee 0x3b6206873b1156 0x14431e88a9021d)) (q (w 0x22a602887c48c7b 0x72a455c017038d 0x1b22479c16900aa 0x17fc20a80b711fa) (w 0xf240b2830307ce 0x6cc36c8489090e 0xf2420a874491ff 0x24062af84a48e8b)))) (q (q (q (w 0xb9c214854d11fd 0x9c247fc2f50546 0x226c2e84903836e 0x8ec30283d90c7a) (w 0x91c35182ad090e 0x10ac47982a30a9a 0x1dc47f82f5085a 0x1430482ac8c0b)) (q (w 0x10b430288951152 0xbd447988ff0856 0x23e2302c077048e 0x724086810f0072) (w 0x1a6406e88be8073 0x59413146098c96 0x4240e280b70c7b 0x231c13e80e50316))) (q (q (w 0x1b3a0e2c2870476 0x1a6633086df1196 0xb7c34c845304a9 0x18242bd81c5059a) (w 0x23cc01c805d119a 0x7162148247085e 0xf2420a857b01d9 0x3b635686950d56)) (q (w 0x3b4448857b118d 0x1aac18a88ec81db 0x3fc468800d0d5a 0x1f1c45f88e70202) (w 0x3b602e80ed01ca 0x8ec142818b0391 0x72a12ac57b0f3e 0x2122304c5ff02ca)))))))) (q (q (q (q (q (q (q (w 0xb8c406435986b2 0xd62076c0ed05ba 0x3b412a82dd05c6 0x22440e284290d6e) (w 0x181403b8083038a 0x18e40ac88a081db 0xaec1e483e9082a 0x15cc28284ba838b)) (q (w 0xdac1c3832284ab 0x139419d812d00d2 0x1b5c0ac83bd0456 0x71436d86bf0c76) (w 0x34411b8271031e 0x22a41238109016e 0x221a0e2c0ef0576 0xf241f48323816e))) (q (q (w 0x7143278651082a 0x1744668059009e 0x91c2b188f30072 0x197a1acc42f0852) (w 0x23340e2865d0b8a 0xe4027805d00b2 0x1b2201cc8f3048e 0x7161e483e9082a)) (q (w 0x1a6636c805d0646 0x714181833306a9 0x72405b818f11da 0x186436c8699021e) (w 0xd6401c88b50baa 0x3b42b188a911e6 0x181421480770106 0x72c05b85e88073)))) (q (q (q (w 0x203444840ed821e 0x1dc04186b7119e 0xe4216842b0c0a 0x7a4044800c8667) (w 0x992044c23d047e 0x27403d80890646 0x8ac03482250136 0x197c3228159077a)) (q (w 0x16402788cf0e22 0x190c0ac888c80d3 0x1640d983230b8a 0x233c02e86c900d2) (w 0xccc35b88ad0cb6 0x181401c842b085a 0xe621480770106 0x1a61e480dd07d9))) (q (q (w 0x42201cc1450071 0x12c208407b8266 0x434099846a8113 0x3b2112c05d05e6) (w 0x180c15640ed8366 0xea435b861f05ea 0xb1c35d422b80b2 0x3b415182f50c9a)) (q (w 0xea2115c2470456 0x14402c85d70c42 0x3141ee810f0786 0x22bc23787d30456) (w 0x1c32115c54d0106 0x153424342ad8b1a 0xe42c64323860a 0x14bc18443338a9a))))) (q (q (q (q (w 0xc2443f85fe8613 0x3b40848059016e 0xbd417982a30266 0x20fc479854d0366) (w 0x11bc03b808308a6 0x3b6199803908d6 0xe407682250d6d 0x3bc13840ed80ee)) (q (w 0x1f4c22988e28267 0x20c07682e708d6 0xe0c22540ed8072 0xc8c115422587d6) (w 0x1de076803900ee 0x163422982e711c5 0xe42a6808308d6 0xe637d814500ee))) (q (q (w 0x1bea03bc54b0b19 0x10ac235408389aa 0xe6041803881db 0x20e28481a70969) (w 0x222201cc0390dc9 0x14f42da422b8ac6 0xcce1e484108613 0x21221acc5810b3d)) (q (w 0x8621e1c2bb01ba 0xc8210cc4150792 0x35c1f483eb0706 0x142425d452f8012) (w 0x17a621787908baf 0xa022b6c56d116d 0xe8423646038316 0x39419284108c0b)))) (q (q (q (w 0x10442a184b88c3f 0x1e461e4873a8d33 0xd9a3e9c0d71165 0xfaa406c36f0046) (w 0x21dc130483f81ae 0x21fe01e836890ef 0x222606e87b304c1 0xdba446c0c50ca5)) (q (w 0xe4428a4891864a 0x3bc167826e912b 0x22ce01d832e9137 0x14ca45ac04f03b5) (w 0x66c13e48b78462 0xcec0d18254917f 0x117c203425589e2 0x233e2b988ea919b))) (q (q (w 0xde2438c4e710e1 0x10141a348e78866 0x11aa202c0490726 0x2c41ea48eb88a2) (w 0x18160aa860491e7 0x26404d801d0109 0x23fe072827a803b 0xd2a2b2c5650b45)) (q (w 0x10fc1f743938726 0x207601f881c920b 0x19da483c45107f5 0x11b2484c671099e) (w 0x1dcc206490b873e 0x14761d2851c921b 0x19ca487c0fb0e45 0x20f2488c6690992)))))) (q (q (q (q (q (w 0x15841fd483d862a 0x1744308830a9227 0x13e40c084968c23 0x245e26c8676922b) (w 0x81248cc481092d 0xf242064205840e 0x20f641e83ee9237 0xf9a0d7c047035d)) (q (w 0xc4c1f3491d8792 0x106441e491f8832 0x1d862098760907b 0x1eb2407c05b101d) (w 0x36441749218586 0x130626084889247 0x1522445c0d91115 0xa9c31749258902))) (q (q (w 0xf9c01583e8924f 0x21f60a8887c9253 0x99c130823f11f5 0x24b606181089257) (w 0x55c084492f82a2 0x24ae49583ec9263 0x14ca499c0dd0576 0xc541f749358466)) (q (w 0x5ec132493781b6 0xcde19b84b29273 0x1c5a49dc5710a1e 0xeb423f493d854e) (w 0x13741aa493f88b6 0x250e0fa81849283 0x167a4a2c31307d5 0x131c25149478892)))) (q (q (q (w 0x226e119889a9293 0xfaa442c2331109 0xfa24a5c3e90706 0xb544424225844a) (w 0x12420545698ad2 0x52c1794885880e 0x125a4a7c2cf129b 0x16c086495189ea)) (q (w 0xf2420a88c092a7 0x25561d783709183 0x42203ec07d0e5d 0xb543a549578276) (w 0x256e0bd826292b3 0x1d92318c5630c61 0x164087495d816e 0x258618983ee92bf))) (q (q (w 0x140a4b1c3cd07d1 0xf344a2496583f6 0x25a6240849892cf 0x116622c8583084d) (w 0x140a137c2d104dd 0xf3c442496b83f2 0x8cc2a8873c92db 0x43c3c0846e8e7b)) (q (w 0x13ac18983668f03 0x7724b7c335075e 0x52c1784971834a 0x2476189891c92e7) (w 0x12524bac3cf0815 0x250c24a49778a86 0x7724a1c5430932 0x15ec14249798346))))) (q (q (q (q (w 0x25f616f827a92f7 0xf9a4bfc54704fd 0x68c1404981887e 0x2616214859e9307) (w 0x6124c3c23b04c5 0x62c254498983e6 0x263626484a29317 0x261a4c7c28904c1)) (q (w 0x9c24c8c28902f6 0x80428a49938e62 0x5ec11e825e932b 0x1d3e10d874e932f) (w 0x26660cf821d03bd 0xff24cdc57904f9 0x1041a5499d8782 0x267e1b38371072a))) (q (q (w 0x1d124d0c5710965 0x15e42f047458aee 0x14142b884ba8bc3 0x269601681849347) (w 0xd624d3c4811099 0x16421acc1e9056e 0x35c05a49a98856 0xecc1bc49ab879a)) (q (w 0x136438243ad875a 0x4ec49649ad8992 0x111c21c8378925b 0x15cc1e788cc935f) (w 0x26c607883fa919b 0x1fba4d9c3c10ac2 0x20ac26587050676 0x126a3f7c4bf108e)))) (q (q (q (w 0x138c4d349b589fe 0x1d2621e8748934f 0x3f4138803b07f9 0x216606f8858936f) (w 0x4223acc1010eb1 0x10543c8413d827a 0x26e606288168f23 0x214a402c1a71009)) (q (w 0x50c08448538286 0x26164c283da9377 0x4224dec54f0e69 0x120446749bf828a) (w 0x270607d8270919f 0x25124e1c1810f7d 0x14724e2c3c9082a 0x12044744215842a))) (q (q (w 0x23a60b981d88a3b 0xc7a4e3c2010e51 0x113c2d149c9870a 0x273621587349397) (w 0x265a2ebc19f0bad 0x43a4cbc28d055e 0xe541a3414d829a 0xc4c1f649cf896a)) (q (w 0x273e4e7884c93a3 0x12e2475c14511d5 0x27560d289d3867e 0x9f24ebc37f0929) (w 0x10a42e949d98482 0x1f8605b87e093b7 0x20124eec14508d9 0xc941ff48058af2))))))) (q (q (q (q (q (q (w 0x23d626188f493bf 0x9c23a0c4810e81 0xe344b249e18ac6 0x247620a891c92cb) (w 0x216a315c4190c55 0x130c480485b8512 0x21c62b888709203 0x1d6249fc417127d)) (q (w 0x139c4cc47598af6 0x25be20a896e9333 0x1d022ebc4e70bad 0x1064312474189c6) (w 0xb2e2be82ca8c4b 0x1fba45dc4c31175 0x155c3be47ef89b6 0x213e003884e8efb))) (q (q (w 0x164226bc4d71189 0x15ac25145298a52 0x23162b0899c8b23 0x183a4cec56f136d) (w 0x15bc4c945598ab2 0x26de2b385a29327 0x1ce039800700e9 0x1d625b85370975)) (q (w 0x14ba25bc4c50455 0x159c4e544bb879a 0x14be032884e898b 0x159e26584d50df1) (w 0x2442427c17311a9 0x63c13849119032 0x27962fe821693c7 0x252c01684910641)))) (q (q (q (w 0x279e19384a2805b 0x15224f4c0f70215 0x6524f5c57d0aea 0x3ac1fd49ed806a) (w 0x27c626a867a93df 0x1f4c1f6835b07d1 0x15cc1e7841086b7 0x3e411b827093e7)) (q (w 0x264e07b899293eb 0x27de22984510dd5 0x1b1437e84d30d95 0x15842b1869a8d8b) (w 0x4fc0a486328d37 0x15c43f984bc827f 0x15cc22e84108fe7 0x2606209898093f3))) (q (q (w 0x27ee14581a31029 0x12ea4c7c23b131d 0x102225dc0d710a2 0x1fda4fec0470096) (w 0x26da3fbc5770676 0x187419849ff88aa 0x280e2a183ec9403 0x3c4502c1430219)) (q (w 0x17742fc8196940f 0x1476270851c9413 0x282e2ee85f90329 0x12040d184e30969) (w 0xa040cd81e8941b 0x283e29a85410b02 0x7ae0fa81eb0a4d 0x17e02f85d10bc5))))) (q (q (q (q (w 0x5bc293c5dd0be1 0x15ec07f840a8bc7 0x840ec45f187a2 0x13a425a4a1183be) (w 0x178a509c5450a76 0x5e1278251002e 0x422127c24b0919 0x285e0a18a1581e2)) (q (w 0x12e250cc2890f4d 0x66c3cc4a1b868a 0x16d23ccc27b0ec6 0x15e44c14a1d8ee2) (w 0x216614488589307 0x2832404c18b1011 0x137c25a4a1f8af2 0x288e02e89e89443))) (q (q (w 0x9aa0a4c14908dd 0x432512c18f01de 0x32c0854a278282 0x9f40d7827e9453) (w 0x28062ef8a00835f 0x1252515c0f70f99 0x14ca4d2c497134a 0x3e41fd4a2d878a)) (q (w 0xac053800c945f 0x1e1e0a187869463 0x281a519c3050f41 0x228c39b4a3580ba) (w 0x260251bc0f71147 0xf2449449818792 0x50c1794a39887e 0x28f63b9840a9477)))) (q (q (q (w 0xd224edc9db0b3d 0x8ec13e4349882e 0x28ee1668a3a947f 0xa12520c2d30e95) (w 0x129a521c2cd01ca 0x14ec12f44a7865a 0x72e02e81ca948b 0x1e8a47fc2cd11fd)) (q (w 0x17742fc47a38856 0x29260b2824c948f 0x6120dac1b50949 0x185c1864a4b8052) (w 0xa9c429430d8bbe 0x3ac05e810a949b 0x5a4183848a949f 0x64419688f482d3))) (q (q (w 0x15c02985fc8917 0x8443c34217842e 0x1e1e1dd847e8bfb 0x177a47ac73104a5) (w 0x1c72528c0eb01ea 0xc0c3b2471d8512 0xdc01a87cc94a7 0xb341784a5581ee)) (q (w 0x1f5e06d87d694af 0x4b252cc43107b5 0x1cc43184a5b804e 0x129a318c45101f6) (w 0x39448344a78326 0x14407a810a920f 0xdc01d81c894bb 0x2312530c33114bf)))))) (q (q (q (q (q (w 0x64419681c90066 0x177411c85328067 0xf042b0854f0323 0xce01980bd0192) (w 0x22ea2edc5db0a65 0x6420dac561036a 0x6dc2524a638782 0xcc50b4a658912)) (q (w 0x1c2a533c1b5048e 0x297c1fe4a698422 0xff252fca510bbe 0x29841fe4a6b8662) (w 0x17d40cc4a618782 0x41c07a81c90baa 0x158452f861d14c2 0x297e05e80c90782))) (q (q (w 0x297c530c305090d 0x3c45354a5f8a9e 0xf042b085df0c3a 0x281a535c0bd0192) (w 0x642535ca6b00a2 0x188c1d5419181ea 0xc143d083290bbe 0x2f40648a6b09ae)) (q (w 0x83e52f820f0a2e 0xf042b0854f0321 0x83c5348a5e8323 0xca107ca1714ce) (w 0x1745004033836a 0x6441fe810d00a2 0xcc0ab83c10ac2 0x2f40648247041e)))) (q (q (q (w 0x1f9c33d4033942e 0x6d601b8a068323 0x1222019c0330ce9 0x12dc50089f5036e) (w 0x27a4182830714aa 0xf0439b854f07be 0x298450041b78ac2 0x722107c0bd0192)) (q (w 0x634028826b05d6 0x6dc25b820f1152 0x3dc1e087370a9e 0x71a019c0330cea) (w 0x110c1bc418d8332 0x29945274199886a 0x122c123856114c6 0x23520b4c54f02d2))) (q (q (w 0x1adc24486a302ca 0xb343a542eb8a9e 0x6ac40a899b0e1e 0x99c06c80d3001a) (w 0xa1c40b865b0576 0x1c3438181650476 0x1adc2a784890d46 0xec0e342eb85d6)) (q (w 0xc1e07a805107fa 0xff42fa81070319 0xf04183820f0baa 0x1ada0c6c0bd0192) (w 0x114434e420f8066 0x1a9a1d5c8d10b8e 0x235c2c6443591ca 0x2dc0b283ab086a))))) (q (q (q (q (w 0x158417580c5031a 0x26cc0b4820f0a9e 0xaec3de41698066 0x1adc32d853302ca) (w 0x6dc05b80c50912 0xf042b0854f02d2 0x1c4a019c6750066 0x1c2a0b4c6f70b86)) (q (w 0xe9c275818d8a32 0x181c1dd862106d6 0x1bec36486f10c82 0x15402c84670616) (w 0x424192804f00ba 0xc0c07883fd0216 0x15842a783dd07be 0x6de4d980330782))) (q (q (w 0x17bc0028171060d 0x32405e854f0bb6 0x83e2b083c1048e 0x22a402e8a251401) (w 0x1adc0a18a07059e 0x2f407883fd041e 0xf0401981b70192 0x5a438a40338ac2)) (q (w 0x4e423f86f082d3 0x5c40e341b7873a 0x83e2e0870e82e3 0xcc22884550de2) (w 0xd3c30840339366 0xcc33a42eb802a 0x15e42ba87088067 0xa9412643078502)))) (q (q (q (w 0xeae50b867e874f 0xbac21ac2350a65 0x43a221c3fd0216 0x17447b841b036e) (w 0x3ac1fa8611069a 0x110c52e844d07e2 0x10a452e83d70d1a 0x3ae1e083dd07be)) (q (w 0x153c07585590d19 0x3ae4d980330ac2 0x1a320dbc5dd0471 0xcc07582398196) (w 0x3ae097810a8067 0xcc0648055115e 0x11444d940339366 0x285c33340338066))) (q (q (w 0xce0198674825f 0x110e38a883b0d4d 0x7a2245c1ab0971 0x9fc25bc2d905ba) (w 0x181e00888aa89af 0x1bea310c4e51345 0x15d414247a1890e 0x13d4275849c9157)) (q (w 0x239616f829291af 0xde247bc5bb0de9 0x171435849b38afe 0x944c449f58b86) (w 0x1bda4c4c49b004b 0x16e43584a258b8e 0x289435e4a4f8b76 0x14145104a4f949e))))))))) (q (q (q (q (q (q (q (q (w 0x19fa510c5710902 0x1c2a52fc6930b76 0x137c24a4a639442 0x3e607c889694cb) (w 0x1bec3878a630e05 0x298e27e8184912f 0x486090811d05e1 0x2992533c18b1441)) (q (w 0x6cc0194a658902 0x26f621589bc94d3 0x1652535c20d0601 0xd9a2cac87b1002) (w 0x16fc379480189d2 0x8cc4ce4a6d8b82 0x5dc27c8496933b 0x13e424e4a6f89da))) (q (q (w 0xca538c4ed02ee 0x138c4b440338512 0x29ce065868692d3 0x1a3a194c32907f9) (w 0x32c3444a758196 0xca607e83288d13 0x285a53bc17b12d1 0x1dc445f4a79816e)) (q (w 0x87411181e8917f 0x29f6078892c94f7 0xde253fc0f112ad 0x2fc00b445988b2) (w 0x2a060bd8a18802f 0x1a42541c0cb142d 0x1dc43cc44438886 0x1d5e10687568d23)))) (q (q (q (w 0x1e662dc85bd0e21 0x260a542c20d03ad 0x15144264a878476 0x2a2e27489831513) (w 0x1bd2546c1a31335 0x207a547c69d11a2 0xa840f4481f81f6 0x13bc3a781e09523)) (q (w 0x177a549c17b132e 0x195a54ac0bd0192 0x99237fc6ff0eda 0x7f40eb4a978f66) (w 0x200c5064a998f1a 0x2a2a506c579134e 0x29ac28d476b8ed6 0x1bec4d3870294d7))) (q (q (w 0xff42448325065a 0x2a7622a85a29537 0x68c54fc4a50e05 0x298437d4aa18316) (w 0x153c4f38703134e 0x2a8e53486750ac2 0x18540ca84a50661 0x28c50b45f78bee)) (q (w 0xc9455185f70bb6 0xa0435b80e507fa 0xf042998aa1102a 0x29a433a85610a9e) (w 0x8ec4ff870f0aea 0x28e34686a30066 0xa040b680e51535 0x42ed8aa10bde))))) (q (q (q (q (w 0x153c1e080a30006 0x15d453486750ac2 0xcc11d89ff0e1e 0xa02000c68d0d46) (w 0x158439180e51542 0x1bea001ca690cea 0x279c381830514ee 0xc0c53486750ac2)) (q (w 0x1bec05b895a8067 0x1842051c48707be 0x2dc00c82631126 0xcc0008237142e) (w 0x19d429982310146 0x15842a783c114d2 0xec3e440338d1a 0x401980fd07fa))) (q (q (w 0x1bc2000c5610782 0x163421580338b82 0x176e2dd870c8147 0x435b80a311bd) (w 0x64ff870f0a9e 0xf6424389390df5 0x16341518a17016e 0x1a3414686b70b1e)) (q (w 0x14cc1188a690cea 0x153c1e085610002 0x5ec24486fa8147 0xb1c32d45ef82ca) (w 0x285c05b80c504ca 0xa3435b80a30e1a 0xf042b085330462 0x19d434680010bde)))) (q (q (q (w 0x29aa000c54f14d2 0x17242d2870b059a 0x1bc440a815d0e1e 0xa8c153842b0d6e) (w 0xafc2c7858d0cb6 0xafe06580008147 0x285c2fbc5c70d6d 0x1c3415f84510de2)) (q (w 0x29a433a8aa10146 0x14cc11882330d46 0xf042a785610002 0xc2ba870e8147) (w 0x1a8c11880a30b46 0xf042b085330466 0x1ada001c0010a9e 0xc14580a39506))) (q (q (w 0xf0429982330d46 0x29a433a85610a9e 0xc0c1b540018002 0xbe4b2802e8007) (w 0x9f40eb81ed0ee1 0x31433042bf8aea 0x9ec10388028c23 0x68c54589831426)) (q (w 0x1c8e52389ec8c2b 0x1dc2449c25d1531 0x5dc3df48df82e6 0x24e628484b48f7f) (w 0x256e10e819d03bd 0x259627a84ed092d 0x25c24c1c383063d 0x564180497189d2)))))) (q (q (q (q (q (w 0x291e4e484969427 0x2722534c03b1401 0x272624c84970056 0x175a4b8c06512e1) (w 0x7a21afc99906be 0x984133823d02e6 0x2146428800c9333 0x254a535c0351411)) (q (w 0x12044b24a8382a6 0x5f418b849c92cb 0xc5c0178a8b89de 0x14dc24c402f82fa) (w 0x2a6e0be83171533 0xf041fe8a6904e1 0x2a963ff800c9547 0x25f2553c18b04e1))) (q (q (w 0xbe44ec497d8516 0x50c38d42f98e9e 0x2834103827a9553 0x25e2555c1a3143e) (w 0x13bc54d497989d2 0x2ab6009824c9537 0x2abe0b2830312d1 0x26fa066c0cd0cc1)) (q (w 0xa8c1264ab181e2 0x15ae2b589e69567 0x126249ac55b1269 0x1262531c49514c6) (w 0x242255ac3170306 0x211c334482b9056 0x192426d865c9213 0x2ae63a781de956f)))) (q (q (q (w 0x1c4a4f8c9f10e01 0x1bb255dc67b09b6 0x12d255ec6f3099e 0x136c3314abf8a22) (w 0x5ec4b246638d1e 0x1d3c3d481d892cb 0x12044cb817b0f7e 0x19cc26d87049583)) (q (w 0xc5c0be89688ce7 0x213c25b899a9587 0x213e146823b0346 0x1d1a562c0590299) (w 0x24d4346416f82de 0x24d626d870a8e8f 0x171c4db844f0de1 0x1bf426386f8936f))) (q (q (w 0x26de4db88da8df3 0x2abe3b28aaf0ea1 0x2afa4dbc9b70d6d 0x2afe2b881e90f52) (w 0xde43c9c3110f25 0x14f43df8a0e958f 0xcde2838336941f 0x167a564c14f0ca9)) (q (w 0x7a221dc57f0876 0x2b2e29e85810106 0x8b248cc4df1231 0x25604e809503fe) (w 0x126a028c0510219 0x1444402409d83e2 0x2cc21183d483ff 0x9042f082a10167))))) (q (q (q (q (w 0x1fde20b87f68847 0x21624f9c45f13e5 0x15dc28e48598476 0x28e62098a388a3b) (w 0x3e2543c289150d 0x136c44140f98ade 0x20e2bc80829107 0x287219bc4e5066d)) (q (w 0x15dc34c4a1d8aea 0x28f62bd8a3c8d33 0x1232549c28d1525 0x15bc194448d8aa6) (w 0xbe035802e8653 0x129a2a9c56f146d 0xbf417c44a78ade 0x28de0778aa885f3))) (q (q (w 0x2952554c4e31581 0x9644494a558ade 0x16562a685949127 0xd941b1895b0a01) (w 0x7a41f483850642 0x1c0fa8187047a 0x151c1f684931256 0x112413085410b3e)) (q (w 0xc8616380dd04ce 0x2aa2175c03705d5 0x133c2ca4363851a 0x14062b78aa28927) (w 0x5b22cac3bb06dd 0x1504142416d8a4e 0x14f42cf45278a6a 0x224602788909257)))) (q (q (q (w 0xdaa4adc23d157d 0x2872551c10d009e 0x138414284bd080a 0x7a40ff81a70a22) (w 0x1dc42ba84810846 0x3360668692880b 0x3dc39b8a6904d5 0x29a607c83c10192)) (q (w 0x2dc352876d0f6d 0x2aa606286588f6f 0x1e3453d819b03bd 0x2662560c98f056a) (w 0x9042024acd8f1a 0x256e4ad8264959f 0xde41ef843b0c21 0xcdc3c982570606))) (q (q (w 0x13d42408919092a 0x135438487010af2 0xf0433d86cf0996 0xa4400084bf0a9e) (w 0xf7e4db82e70526 0x26da308c6290cd1 0x132c3774ad18fce 0x2b2c4ed4ad38cde)) (q (w 0x24644e1849504ae 0x276e27a85790902 0xf7e2db8ad107bd 0x2b5626384cb0ced) (w 0x15f40ff878d0809 0x12044e1823b1576 0x12fc4158ad50ce6 0x19bc26d86f2880b))))))) (q (q (q (q (q (q (w 0xf7c20289cb15af 0x42b083d707e2 0x26dc17382910526 0x19c44ed867687bf) (w 0x136426984dd1222 0x153c1e083df069a 0xa441498001097e 0x19c21efc9b705ce)) (q (w 0x1846314861109a6 0x18a633d84cb0e11 0x24221efc5c307bd 0x1012338c847122e) (w 0xa4c14883df0fce 0x26dc17383d707e2 0x3343b243df8002 0xcdc3c983790876))) (q (q (w 0xc0c33d84dd0d9e 0x12fc4d281f1092a 0x13d448c84810002 0x120419b8ac6819b) (w 0x244619b83789213 0x261248bc5350afe 0x7a24c2c4f50a9e 0x10ec1bc49db959e)) (q (w 0x15f415b89db09fa 0x16e456b42b783fe 0x24ec15b8ab70fb6 0x12043c983d707e2) (w 0x19cc41584bf0ce2 0xade000866315aa 0x1a923edc9350ce9 0x1f22332c66509b6)))) (q (q (q (w 0x231419284b90316 0x15c407d8001097e 0x19cc2408abb0f93 0x19944db882b15aa) (w 0x16dc3f389f0926b 0x26124edc9b70002 0xc0c4e1878d1596 0x20c2bc84f5092a)) (q (w 0x16dc06649f18902 0x7c429a8984819b 0x24641e089a5019a 0x13d424084950606) (w 0x33600084bf13b6 0x1bda563c4dd0d85 0x1e4c48b4acf8b6e 0x137416386cf130a))) (q (q (w 0x10b42db867b0cc2 0xc0c0668acf07b6 0x153c1e08481092a 0x276c27a8001097e) (w 0x3342db8628819b 0x242456340cd8002 0x131429a857f0cde 0xc0c48c81f1130a)) (q (w 0x276c27a8481092a 0x3341e08001097e 0x10ec3a6890883e3 0xb440908655058e) (w 0xf6c1ef84c50d3a 0xc0c3b280b70a9e 0x26944f880cd092a 0x276c27a848103e2))))) (q (q (q (q (w 0xf0400084bf136e 0x1314563866e8243 0x48606680010242 0x7c629b854504fd) (w 0x409089cb15a5 0x3362e18561019a 0x198c15b861b0cc9 0x4860668001136e)) (q (w 0x26dc09087e71575 0x24d2090c0cd0002 0xfc41eb8121080a 0x26dc3f38001019a) (w 0x48619288c4819b 0xade38084c30e11 0x23ba1efc4511361 0x2954500440595a2))) (q (q (w 0x55c07b8737021a 0x10b61e080bd0192 0x1d2a21dc14f0cc1 0x133c37f462985a2) (w 0x217437fc2890f6e 0x2dc06580c510c2 0x162c24f8a17085a 0x1b141a680cd136e)) (q (w 0x1be23a6c4050002 0x285c4db46f990ce 0x162c13486fe8f6f 0x32c42e80c5016e) (w 0xb442dc885e8dff 0x1edc37f886114d2 0x3344db874d157a 0x1be424f86c5069a)))) (q (q (q (w 0x197237fc001080a 0x2afa3a6c657099e 0x1dc44cd85450482 0x81c50649098346) (w 0x1c0c263870a922f 0x1a3c263868a926b 0x1a2c30d87188d17 0xc9407888c48c37)) (q (w 0x1bfc0668985934e 0x1a2c06587b6934b 0x26962028001134a 0x26940668aaf0d45) (w 0x1a4a4d8c0cb0dfe 0x26c433e881f0f92 0x26dc4d286ff0902 0x269420280010c36))) (q (q (w 0x294c53b461b936e 0x19f606686ff0c36 0x2a040bd859d0939 0x207e202870a8b3b) (w 0x256a4d2c4c70e05 0x13143f586a9058e 0x2dc4c8817b0d3a 0x33424087bf0c36)) (q (w 0x256e00084bf0dfe 0x26dc20282e70b99 0x1bfc240895b0f92 0x1bba3e4c9b70f6e) (w 0x26b438584c7085a 0x26443e487190002 0x44db87b7016e 0x33437f861b080a)))))) (q (q (q (q (q (w 0x343d489d2885b 0x2b0c29d823d047e 0x1364163869704ca 0x1efc0bd86a50fd6) (w 0x2dc4c884bf0902 0x5a4118826e8f93 0x197416385b904ca 0x15842c580f7018a)) (q (w 0x2dc4db846302f6 0x101437f861b0f92 0x29a20b4c001019a 0x10143e4849f059e) (w 0x186c4db816909b2 0x10b433e80cd0dfe 0x1ef428041698002 0x2f407b80c9058e))) (q (q (w 0x5ec40f84c71552 0x2dc4c88719135a 0x33437f861b0f6e 0x33620281690002) (w 0x5a636584c70d8d 0x2412137c35108d9 0x1e0c20c8a630052 0x101624084e10626)) (q (w 0x10b621b844506f1 0xc743e7802907dd 0x186e0d381e88a03 0x156233ec5c3159d) (w 0x285c35646c789aa 0x113447a46ff819a 0xeec359847f02ce 0x18dc21f8419080a)))) (q (q (q (w 0x4b2202c6b10d56 0xff203cc07901b6 0x1ede29882351402 0x154437f8a170809) (w 0x17450a81391562 0xeac078810b00b2 0x146c39f412f825e 0x1b5424084e1092e)) (q (w 0x5940b381c1037e 0x1543db86bf04a6 0x2974078810b00ba 0x162c341866b0aa2) (w 0x6fe066849f0ac2 0x70624084e10f05 0xeae27d83190935 0x5940b381c10dd9))) (q (q (w 0x1543db86c304a6 0x297424f810b00ba 0x19bc343855101e2 0x171c55881bf0ac2) (w 0x26540ed412f825e 0x10160fe81e8837f 0x13ee0d18579139d 0x53c09e8a4305e1)) (q (w 0x43c10688b48dab 0x10a447546ff85ea 0x1bfe52486fe8e7f 0x1ede240817d0f9d) (w 0x1ef650b8ab10d61 0x21340b28395037d 0x8c42a2872904a6 0x1ac00641bf8346))))) (q (q (q (q (w 0x6fc40e84fb0f93 0x6fe2bc85450486 0x1af23f5c917143d 0x285c2dc881f93fe) (w 0x27dc37847bd8f7a 0x75c0b282530e62 0x42c02785bb05f2 0x15e4078828b07e2)) (q (w 0x242a426c5c70346 0x1a3c34088b5828a 0x171c426868708a2 0x138c43684e909ce) (w 0x6fc405810a909b 0x16ec17c81df009e 0x68c2bc85510b8a 0x272c34941bf8516))) (q (q (w 0x15841f881bf0d0e 0x1ef442685bb0b8e 0xa12097c6a3025e 0x28220dfc7710482) (w 0x27a40098a55145a 0x8cc3a8855104e2 0x32343c0f70ade 0x16ec34947bd81aa)) (q (w 0x1d4448186869017 0x213607b856f0466 0x285c33f87211015 0x4bc24f89e9109a) (w 0x9c401d83f8825f 0x146207ec56f01fa 0x10644b0467f89b2 0x213618c83789017)))) (q (q (q (w 0x2802436c7e713e9 0x3d402848f5806e 0x240e2dc870e80a3 0x295a48bc3510a31) (w 0x16e4379495b8286 0x240c37849618e26 0x27fc387490393fe 0x26de1cf85189363)) (q (w 0xf7a4e7c0c30cb5 0x10743b383bf0ac2 0x2dc23183f1069a 0xf7e0978903139e) (w 0x20424e7c50f1099 0x23d40864811864a 0x2ec063814507fe 0x240c1ef849f01e2))) (q (q (w 0x4be06686d9025e 0xf1451743df8d1a 0xdec1c8837891eb 0x18b43f0824c9207) (w 0x25dc4a2462d82ce 0x1f8627a831309d6 0x25de21b83cb07cd 0x24024e9c23313c5)) (q (w 0x45415046038c06 0x276e0a287c6822b 0x278e146817304bd 0xfda4f8c3cb0a91) (w 0x2a9c25c49f58a62 0x15662ac86fa941b 0x28be24d8a4b07d9 0x28ae0c783271455)))))))) (q (q (q (q (q (q (q (w 0x144c0d483430979 0x5a64d681689487 0x28aa524c0a501c1 0x4ec0864a2b8ade) (w 0x15844e5870e9497 0x295e3f386f694a7 0x2742307c60f0df5 0x7b41164a5d816e)) (q (w 0x29a60d5899a94c7 0x1592521ca4306f1 0x1c845474aa788aa 0x2aa602a8a50951f) (w 0x302557c5a30e1d 0x1543ea40c180aa 0x2ac62dd86b680ab 0x1adc2b085a311b5))) (q (q (w 0x220c38548db88a2 0x2b1e2b08aae9587 0x2b0c1f885b713ee 0x2a8a46dc67511b6) (w 0xde2551c32507ea 0xfd45064acf8796 0x2ec2ef43f5864a 0x18c455845df818e)) (q (w 0x22dc455463194a6 0xc4c1b548b78316 0x22fc3c64a0d89de 0x15d411d8289058a) (w 0x294e1448320917f 0x4341e280c700bd 0xfe419689130212 0x242c1d2891381e2)))) (q (q (q (w 0x236c0d9846d11c2 0x1c0c56385a114be 0x18c435148e187be 0x1f2603287c894bf) (w 0x244a568c5b70e15 0x15844f38ad1042a 0x1a3447088db0366 0x11441ef8703158e)) (q (w 0x9f446f87a691c3 0x22fc2ba82890476 0x236c2b086a31542 0x18c656388e10c62) (w 0x18c245fc4ef0f05 0x1b3a318c14508a2 0x136434b48df89b2 0x133c37d46978d4a))) (q (q (w 0x8f4396854891c3 0x15f42b88abf056a 0x1964263865c8e5b 0x237e46f87129227) (w 0x279e32784d90cb9 0xada563c5c50d6d 0x18c42b085b71396 0x1c2426486ce856f)) (q (w 0x18c42db84c515a7 0x1a4c06183a695af 0x1bfa1d3c1650fce 0x280c0cd82a3016e) (w 0x55c2248359128e 0xd6629e86930cc2 0x280c2cf80b71565 0x1f9c1ac46ff8a7a))))) (q (q (q (q (w 0x235c24a85b7074e 0x12fc56b831314e2 0x13d45638a5f0c62 0x7621acc8db056e) (w 0xad43c68a7b0336 0xd64144817b1502 0x18c425f88db056e 0xd661ef82b794be)) (q (w 0xf403a852103bd 0xa24543800d0092 0x107425d83a78346 0xfaa25dc8590512) (w 0x2b341af85d706ba 0xe9c1e680d71582 0x12ec42c82890af2 0x12fc23183f106b2))) (q (q (w 0x236c52f82b70c62 0x1ae426386b4856f 0xd76497891286b3 0x13f42a287f109ad) (w 0x2a6c0be8a8b117e 0xd7e14586f902d2 0x14e44e880a701c1 0x90426b82a10b36)) (q (w 0x1dbc50782b103d2 0x544061810901ca 0xa2c189859d0236 0x2742053c4fd096e) (w 0x135c1508539024a 0x7a40e682410602 0x1dbc13d8a0f117e 0x112425b828b03e2)))) (q (q (q (w 0x27dc1fd411b8582 0x3941f889d1077e 0x112408d80e513b6 0x16ec27e80a71226) (w 0x1674345856106be 0x12fc37c81690626 0x236c3188a5f056e 0x11241ae40a787e2)) (q (w 0x5dc26b86ff01ca 0x127429b854502ca 0xc4c2ce868b092a 0xa2c25f86f902d2) (w 0xadc3188a5f014e 0x3d42f140a791b6 0x944084824d046a 0x46e2a882a50186))) (q (q (w 0x244c22480db1405 0x3c0be88bf0236 0x167434588670366 0x297c37c81690626) (w 0x29c1ac8157097e 0x49646d8631056e 0x30c08d8aad021d 0x2974129411b854a)) (q (w 0x241a150c2310a8e 0x1dc42a488ab077e 0x1734152c57d0aea 0x22fc0b281cf0542) (w 0x11242a8856108c6 0xd640ab811b1226 0xc4c2ce868b014e 0x219c25f8a5f02d2)))))) (q (q (q (q (q (w 0x1be427e88db0366 0x76a158c2b70c62 0x13c0d082850eae 0x424087800d01ca) (w 0x123c50180b701aa 0x1732160c5370a8a 0xac427e84630d22 0x46c48984490582)) (q (w 0x55c09281b310ce 0x167434580a706b2 0x5a425f8a5f0626 0x236c15b86310df2) (w 0x68415289f68563 0xefc1e6800d07f6 0x39408480b713a2 0x22fc0b282a10562))) (q (q (w 0x15442b084fd0582 0x46c4898449024a 0x1a2c053835902ae 0x1be40b483130b3a) (w 0x219c1f884bf14be 0x18c415b88db0366 0x12740b286fe824b 0x244c2248125092a)) (q (w 0x29c1ac81570236 0x219c189859d0d16 0x236c0d986f902d2 0xadc52f8631097e) (w 0x1ae426786b2814f 0x236c1ef884f0237 0xadc31880a714be 0x7640fe878c824b)))) (q (q (q (w 0x217a0fec2891432 0x7f40b989090fce 0xf7c144823b1336 0xadc31884bf024a) (w 0x236c52f80a70346 0x7040bd83de824b 0x12454383de83fb 0x269c1ca81fd068e)) (q (w 0x297c0538125143e 0x1eba053c3f111b6 0x21b433e4125864e 0x27451742a1814e) (w 0x29c5538a4e813b 0x19bc2e38666854b 0x16e40c842b1814e 0xac4053866f056f))) (q (q (w 0xb064ff8a4e8563 0xb021acc0a70de1 0x1041b342c1814e 0x10ec17a435d86e2) (w 0xb021afc2a3058e 0xac615882a11586 0x1304243801b02d9 0xebc1da83788037)) (q (w 0x6600c835482db 0x1294251832d1415 0x3d419683f886ab 0xe9e1e289ee81eb) (w 0xb021e2c0a712c1 0x2ec50b443b859e 0x6cc260816b06aa 0xb042b0854d0562))))) (q (q (q (q (w 0x1c2c21d82a10df2 0x18f424443558542 0x8ec2a68a17016e 0x16e435486930512) (w 0xac41ac843b06aa 0xd5616082a10df2 0x285c178824b0911 0xa8437c854d0286)) (q (w 0xf12125c3550582 0x2264253854d0036 0x56c3c3401b8ac2 0xa8c53c898e878b) (w 0x294c330814f05e2 0x6c2dc86a90d26 0x6cc1ac83550496 0xa8437c82c10562))) (q (q (w 0x6e16087e70df6 0x92e38785b906b1 0x2dc2dc880b0d9d 0xd642b5843f142e) (w 0xa96152801b0fce 0xf343e483ad06e1 0x1064189891f12ee 0x170c15284bf02d2)) (q (w 0xac400d8359087e 0x3c4525401b8e06 0x6a158c05d054b 0x13a44ea435587be) (w 0x99221dc5430a72 0x1e32253c59f1102 0x193225dc6251486 0x53c47e44c194fe)))) (q (q (q (w 0x14862dc867a89af 0x84402e835f0c11 0x14842dc87130d9e 0x13062e384c086bf) (w 0xd5453c82e706bd 0x1f9c15082c106b2 0x12ec253435f8582 0x151c2a183cb061e)) (q (w 0x210448285390a7e 0x1302253c419087e 0xa8425380b701ba 0xd641af83550036) (w 0xa8453c84a68977 0xd641af83550036 0x18a4125435f8976 0x15e451f424b8582))) (q (q (w 0x16e435444a78512 0xb1415a87a9094e 0x1aa225dc2a312b6 0x1f9c25d85b9131e) (w 0xd541ac801b0496 0x129a125c2c106be 0x29e4125435f8346 0x10ec312424b8582)) (q (w 0x1b12160c4191082 0x10ee12583590b86 0x1caa253c5c31055 0x171c08d814f016e) (w 0xb0406e82a10e9a 0xd5421d824b094e 0x8ba25dc01b06b2 0xcfc03281730b2a))))))) (q (q (q (q (q (q (w 0xd7c00689710eee 0x171c25d88610512 0xb0406b80df0542 0x10ec20c8355094e) (w 0x6c1ac824b097e 0x293c2c58a8e845f 0x92e05383550d62 0x37432a813b11f9)) (q (w 0xd54337824b016e 0x19bc51a80a70d86 0xf7a125c0a70d86 0x8bc00d86b106c6) (w 0x1cb452b42a1814e 0x25940bd8a77092e 0x138c3df82a106aa 0x8bc24080a70496))) (q (q (w 0xc7424d40a78036 0xa862fb80a68497 0xada125c1830495 0xade05382a1146a) (w 0x16e4160c7e70d9d 0xade05382a1056e 0x2074394820103b5 0x8f400687a903d2)) (q (w 0x1c3a100c53b047e 0x26441b1c6a30c52 0x170c24b872d0542 0xd540bd8a77014e) (w 0x120415b84e30f7e 0x152221dc01b045e 0x125c2cc83630af2 0x138c3df817b0402)))) (q (q (q (w 0x4f433042018902 0x1a8c05b80f70c52 0x3741f182011502 0x1edc2e1872d0876) (w 0x5ec24b8a770f7e 0xadc1aa84e30902 0xa8400d822f014e 0xeb419f8366814f)) (q (w 0x20f44bb80d7001a 0x60c1ac843f0832 0x12540fe84fd06aa 0x29c0e0831309c2) (w 0x6e00d822f0902 0x1c2c36482550dc9 0x19d4351870f0e06 0x117420b8406814f))) (q (q (w 0x1b243a086fa83fb 0x1c2c3ed84d9099e 0x27ea117c5bf0403 0xe437842559512) (w 0x59c1b3868d082e 0x121424384890606 0x247436c42a18dca 0x1c3415684290856)) (q (w 0x170437888dd056f 0x95433a82a10df6 0x6341ce82e70676 0x1a8c372870f045e) (w 0xa861cf803284ab 0x59c1aac0390d19 0x1bc433a86fb0912 0x9542e084e909c2))))) (q (q (q (q (w 0x1c2c0c682a10d92 0x1b943878703045e 0x299c0e3422f8d46 0x1b240b2805d0072) (w 0x232c06e86750bfe 0x1a3432d86d906be 0xa8c15484290856 0x1c3443a82ad124e)) (q (w 0x1c0c38786e511de 0x1eb434642558d6e 0x16dc13a870d124e 0xbc415187711442) (w 0x1b22150c2cd0296 0x21cc28e867509ba 0x1b621acc2010a0a 0x121c181830500d2))) (q (q (w 0x10ee2de870e86c7 0x12262f7828903b1 0x249c253c5b90e19 0x138c244868d0977) (w 0x10ec56144898346 0x14762df822e8983 0x28e436c45218e1e 0x112402981c48a77)) (q (w 0x196c38686d90bba 0x249c05b80cb0176 0x50c084810d125a 0x5e414481d6838b) (w 0x146c33a820d0346 0x10ec027870b1586 0x99a2cac703021a 0x68c0bc8289057e)))) (q (q (q (w 0xa8401c42bf8476 0x13043788ac304aa 0x20ec54386b70cea 0x183a2cdc70f0e06) (w 0x1bc456182550542 0x1c3c38186b70982 0x956351870f0a3a 0xa86385839f0319)) (q (w 0x130634c85b300e9 0x26fa28ec54f0db1 0x1e9a2cec0b701ca 0x152c0c0870d058a) (w 0xd642ce859b0ec6 0x8ec372870f0e06 0x19d40ab88fc8b67 0x16cc14382890d6e))) (q (q (w 0x152c38645b3816e 0x2b0c07285b70b36 0x1adc0ab805d021a 0x23a2ebc70f050e) (w 0x20bc3b8883714d2 0x264433a85d70f72 0x1c3c38183590b66 0x196a047c23b0dca)) (q (w 0x20bc06c80b712ae 0x39407f8101001a 0x1f7428e45b38476 0x1c3c22e857b0b36) (w 0x220c44b451d8dca 0xa2413b86b70cea 0xd6428e85b3050e 0x1b9438787030df6)))))) (q (q (q (q (q (w 0x20ec44186b68a3b 0x12e40d5800d01fe 0x13843858675156a 0x1b2419d88cf0e82) (w 0x15ec28e86f1011e 0x1c3c38186fb0902 0x1224378408f8dca 0x146428d839f041a)) (q (w 0x225c11786c90d6e 0x19d40d188710e82 0x23c346855104aa 0x1c0c37d848106b2) (w 0x23e35186e50e1e 0x1b2419d84171001 0xe744c086d9060a 0x10ec493818d0e1a))) (q (q (w 0x8be24383030e06 0xc16047854d0a41 0xb82117c54d045d 0x1b24320833b00da) (w 0x6341ce839f074a 0x249c38685b70e16 0xc1435b822f0de2 0x95433a84870606)) (q (w 0x23c2a686e50e1e 0x134c053422f8e06 0x29e04784cf09aa 0x13c01c82bf0ce9) (w 0x165408680b70de2 0x40400681430212 0x166c35b80e501fe 0x29c117868d0a42)))) (q (q (q (w 0x1a8c04784850a9a 0x23e381870f0dca 0x1dc2053c4cb1149 0x19d4508870b0446) (w 0x6f425f84c704fa 0x43425484a30316 0x252438541bd8abe 0x101c192855f0b7a)) (q (w 0x28f2117c45d0af6 0x157c19284031316 0xdc0db425588ba 0x2274084810d0196) (w 0x3400781bd0a66 0x95441380e50202 0x1b6435b854f0286 0x151c1df83c90b82))) (q (q (w 0x1a8c2bd85f1045e 0x1dca0dec45d0abe 0x174391422f8802 0x42408680c904ab) (w 0x2274117841101ca 0xc94195818b0286 0x1a8c2bd84a3094a 0x1a3215fc4c90abe)) (q (w 0x170435b430585c6 0x105c36c86c9057e 0x6f622e81bd0826 0x43419580bb04a9) (w 0x132425184a50212 0x105449986c90d1a 0x10ac21786d90cb6 0x1c342a582ad0852))))) (q (q (q (q (w 0x3942af86b71562 0x6f437881450802 0x3fc080800d001e 0x17436442558d46) (w 0x17e436c89ed082a 0x43408481c50196 0x5fc54241c5828a 0xb343b8867505e6)) (q (w 0x8ec2d9827d0072 0x12940c581c50d1a 0x404006800f0af6 0x157c086804f01fe) (w 0x1bc4351814501ca 0x1c3c0478255037a 0x16dc15b417f8dca 0x132438586fb0d92))) (q (q (w 0x1bc40bf84c70986 0x1b94387808f037a 0x95606f882e82ff 0x1b6434686fb0476) (w 0x5fc2a785510a9a 0x1a8c07f8101001a 0xb14410417f8dca 0x8ec41b81810a92)) (q (w 0x1a3437d857d0792 0x15442a6870d0db2 0xafe2bd854b0a9e 0x1e9c2f482c50e19) (w 0x1adc49081810cb6 0x9ea179c83b106e 0x1b2416f84c9100e 0x1c3449382b70d6e)))) (q (q (q (w 0x2b421acc2bf0abe 0x16b42084401898e 0xc940c5822f04f6 0xd6420084a3094a) (w 0x157c2bd82f30d1a 0x712117c70f057e 0x65435b85f501ce 0x2404550803b12fa)) (q (w 0x5ac0b386750946 0x1bc42af86a31176 0x180a073c4c3037a 0x39c346816b8476) (w 0x15ec0bf822f0df6 0x23c0de86f10d46 0x2432073c6e50e1e 0x19d42518aa1064a))) (w 0x5ac34688bb02ce 0x5ae2af857b0986 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,8560226109437932273733),(2,220453289377796),(11,2353007127723338360050846808580102),(12,3837251568588701106181),(13,16980287575),(14,515044718053547161499015979150),(18,98967322140813),(22,576945348160505239364827390100),(23,76171182104311845520310405),(25,17114341472),(28,1026920227353051177),(40,47831507533831),(42,29139809861637),(47,21762140573662811898560516),(52,8117535783463230546077),(57,109962438246537),(58,1071984270166769830),(59,1024092),(60,66498779238544706290983045),(61,52231030439956),(62,544759511306622050728527675537),(65,8892375605650314944687),(68,74357129229057801099329671),(71,69276078358582),(74,4868293345967529398097962876371080),(78,39216871107069651019518920144669016232),(81,105558955434037),(83,6912786473),(89,117661972979867),(90,7748447747163028619411),(96,22542136090629),(102,16979255381),(104,25389360799403214108672004),(115,977382282665574454),(117,52229017075720),(118,563003286044188704),(122,56631157776391),(124,47832917008403),(126,423386197420032007),(137,9224371956933029240979),(138,619035913110468662295442718866),(141,1080989267780247616),(144,109407246131222),(145,743151115872550920),(146,3837386685926861209641),(151,1139537711398051893),(153,64874877435942),(158,35736074240020),(159,85771571437601),(164,53332488618001),(166,15944260919304),(180,131956832010345),(181,65289927187904617358614629),(182,132505782591689),(183,88255274563518880117227524),(184,722988418703555085364703068164),(198,16106979408),(200,1144006670167842856),(204,123709890871453),(214,631423777755100320911433457798),(215,609136019573626447386241253544),(218,47833521070087),(219,1992482575180009357316),(222,9408852905717878546486),(223,77078097640790622163222678),(224,1040457422299799716),(229,468414496642506788),(245,8892402627796626940069),(248,1022421581367271574),(254,77078097811945002739769542),(255,9408884439714383716527),(256,1080990918591832169),(257,9076626847213997645974),(258,9076874545743393079471),(263,15101075582),(265,118209782145156),(266,508963939007602705),(267,33852616394542751668109321),(268,1040453574143418569),(271,106115355779217),(274,623989487689483388551901184148),(277,57181517307945),(284,12080291861),(290,9335160511064274591891),(293,8707894651364685815941),(294,32988905898004),(295,35062686146492527507054613),(298,8449568153646822473861),(309,34088551759894),(311,3579091728801565245449),(313,531454996156563478),(317,855785096552431766),(321,1148540514956067020),(334,1108009767241474203),(335,292766963879641105),(336,131948375449673),(338,5838708744),(342,16912384092),(344,47833655091229),(347,9298190455675271676001),(351,9408807852679107887221),(352,1144024262353944641),(357,77078282130749907755303060),(365,140200686117036),(368,69823140833611887920095368),(369,106115557138606),(373,450399000030494729),(377,631418637827942955091598671969),(380,9076667379610375495846),(386,106115557081140),(387,55617340012335922936791142),(388,9408947493957323702462),(390,3689727155044968611844),(400,1139527816062607517),(401,57181383336009),(404,391858252457369607),(409,9076798001594171441302),(411,9076883578784056991945),(420,69521536640073677309272198),(426,1026874047126208553),(428,42374254099905838214490197302908297269),(429,66498779337646440900370566),(430,8560262142083443753095),(431,1040435979809628329),(432,981902929958609095),(433,544758603726800090876764528713),(457,1035950524204638342),(467,64877494984723),(469,9335083949870810767524),(470,123709689569481),(481,959372835784401053),(482,68010268698602296885616785),(483,1769961938194423826),(495,139103724535895),(506,40878466961410817091843827611260608562),(507,572010484829143110),(508,51682885550102),(511,6510272582),(512,140204711944295),(514,105015844151468),(516,999917878962077846),(519,1013428127551529110),(529,5071174397523272421231499501068471),(534,139103053717710),(538,531488533207490579),(541,16175079550),(545,76169447754543311553478708),(556,77077323026173159754268826),(581,74357498236005667501957255),(582,563007134804508708),(585,55617266090229096805867612),(595,17114603644),(603,106115691372716),(605,140202832568373),(608,631419546256445733528854118550),(610,8523620439),(619,328798509677649940),(637,574474002033391393988452622470),(640,70126147164368727669645445),(659,1130507972356915350),(660,68725651431484),(662,46733271162933),(663,69823878703367138647023751),(669,1139534415212355668),(681,47833453936695),(684,125351305322537),(690,8523669598),(691,126459138875433),(692,8523276341),(693,57181517570121),(694,468430990793433129),(712,57181517570118),(718,10134659169),(729,8449577160846211457175),(744,213856219611140),(745,887272904441110610),(746,216055242866692),(748,68725181480989),(749,17114341500),(751,224853684822022),(752,9224412492627606724791),(754,3099377301490935939078),(756,563013731605815325),(760,999917878961954963),(761,3186983),(763,16980385856),(765,3350823),(766,69826572197929),(767,7084396500551491420308),(768,1801487135586017298),(770,53332622778385),(771,468396903785209861),(776,125357748715625),(777,9076798001594171465878),(778,628946084029451144145503854742),(781,1040433780786299047),(783,9076798001593969074199),(784,9408924972109151125670),(787,1134992872366907445),(788,8523358263),(789,8892362091552025682056),(790,544758907138607916221928480809),(791,8389099573),(794,92368641007625),(817,1080962877890568244),(818,1080963977402196022),(824,131954818482281),(825,1080990365681262694),(831,7583957065),(835,3763527634444456624148),(836,1026919677798555669),(837,1080990366486569012),(843,1080973873946370102),(845,14362787959),(866,131956697792617),(867,6778429481),(874,609121814252442988052010475540),(892,131956832239721),(895,626468994877572400713564594212),(907,35738154885149),(908,1080990366620786742),(909,46732801212438),(910,9076653868811761819798),(911,6936804533563372576901),(912,8523538487),(914,9408812373322977894601),(915,8523620407),(917,47832447057940),(919,66498963579883003948712076),(920,51682885394454),(921,47832917008437),(922,522468140149022740),(923,47834259308599),(924,47834460635191),(925,7969952822025367494789),(926,32989040255005),(927,14831853655),(929,74357498236005668642955430),(930,1040449725718405270),(931,810712809817653303),(932,8302007727800893153481),(933,1040446),(934,1080989265364328476),(935,106115355779241),(936,30240126828564),(937,30240126607365),(938,7969952819276588228756),(940,7932928714643804070023),(941,959370087072440467),(942,968384434159108228),(943,9076626847213796114495),(944,1013430876867567764),(946,47834460618772),(947,9335025395928627650708),(948,7969952819276588228755),(949,69822882502625414171771012),(950,9334881264245931221140),(951,7010591510958125162646),(952,140200551833772),(953,950360688727212182),(954,4280027468455894876180),(955,8523301086745796616327),(956,7932928714643804045462),(957,72845197092194933510815880),(958,68725986730013),(959,9076816019291618558130),(960,574469467639149514019320365076),(961,8560320698775009566884),(962,9076816018191838306482),(964,76171182117838041390874820),(965,623994324093810174514053849224),(966,139100905971886),(967,7932996253789706584092),(968,968391031363379333),(969,9335097462319832735945),(970,9335097462319832735908),(971,8389435452),(972,140202833051760),(973,140204578291884),(974,562985691106377760),(975,10133700616),(976,125352111046724),(977,563003285440045109),(978,10133700628),(979,846777897297813668),(981,68727262158933),(984,623979815286658158755778363540),(985,103915996954781),(986,7084401004151520624668),(988,828761849185280148),(989,46732935602208),(990,959353042293014660),(992,887272903971323924),(993,105563586043937),(994,30238717313031),(995,9999482902),(997,1080963973643952151),(998,4353823453049633685526),(999,8560320698775009263749),(1000,1130533811484336284),(1001,117110136283270),(1002,29139205685253),(1003,8449599696438547423365),(1004,9224480046622218576019),(1005,16107503721),(1006,9076811516241478590614),(1007,68726255484988),(1008,76473450452711899523522708),(1009,972895731307806868),(1010,68723839205405),(1011,8523538497),(1012,68725181423645),(1013,76775645023141754001875113),(1014,7969930299079092404295),(1015,9076879066384309231657),(1016,14362534021),(1017,77077544414117043620905126),(1018,74357239914028594649227462),(1019,1040455223679312073),(1020,972895730301067411),(1021,109960826789897),(1022,6510329948),(1023,9076694401758298259591),(1025,1144046262788087982),(1026,8781695141208258961583),(1028,9076870067985173766183),(1029,8449622216635707891860),(1030,8560262142083443769477),(1031,508963937397014545),(1032,950368930701697046),(1033,14832083004),(1034,9408708773487305965734),(1035,562997787881611284),(1036,126457259827241),(1037,463918595878494230),(1039,139650862342208),(1041,1022418282630906004),(1042,1067447680156934276),(1043,9408852906269715513494),(1044,8892371100950437871782),(1045,131956697530473),(1046,869299744128032949),(1047,8449437547608159715461),(1048,8523251547150365401238),(1049,9076816013242291151026),(1050,68725181521949),(1052,66497856797758229383905413),(1053,1148524020133961878),(1055,7969952822025031950483),(1057,8892375604550803497161),(1058,9298059818841827450941),(1059,131954817966121),(1060,869298094457921684),(1061,8560329705973257527462),(1062,1031444175731146949),(1064,69217792390001096586739844),(1065,8523358268),(1066,40134926139414),(1067,508942496181780497),(1069,824258248953725061),(1070,1080989266974941236),(1071,1144046262049292393),(1072,1080989267109158966),(1073,1144039663100477545),(1074,1135039062794535017),(1076,16913301621),(1077,900819985864597567),(1079,68723839262749),(1082,16912384060),(1083,846777897163571333),(1084,4624934140076169162931527503552660),(1085,68726456885284),(1086,53332018438152),(1087,65289669010057028514799751),(1089,7583834153),(1090,9076798002144061571207),(1091,3691249684),(1092,7859141737249454276765),(1093,99516339626118),(1094,963856087936311317),(1095,508942496047636512),(1096,8560262142083442728969),(1097,626455393059973521956687487112),(1098,1144046262788169902),(1100,64875347238931),(1101,64875548565557),(1102,5704515603),(1103,869298094457921700),(1104,4624934147632914851794182187778205),(1105,4353823453050103586838),(1106,6980165702),(1107,846776247694557221),(1108,30239321489415),(1110,3691249672),(1111,46731995906053),(1112,35737819283488),(1113,1468220762355195943),(1114,62128917299273),(1115,631406850764159570885124702247),(1116,65289669037080275546341511),(1117,6913040420),(1118,8117540287063797440669),(1119,8449626716386238996644),(1120,1139528917520589001),(1121,8117540287063797440645),(1122,47834460635158),(1123,9076667383459068944534),(1124,1040481),(1126,1148538315999994054),(1128,1139516820879220884),(1129,9334867750697800335508),(1130,1139516820879220900),(1131,9335137994714801275044),(1132,1040478),(1135,1144046260170244201),(1136,15301746793),(1137,69277554966592),(1138,9408699766837807055016),(1139,1013431426489106636),(1140,70124486754715918436475046),(1141,6510313559),(1142,990910129817288852),(1144,16979574896),(1145,981902380739747991),(1146,531476438915145747),(1147,1148541063234814048),(1148,25389360799404313821626372),(1149,108312969494662),(1150,40134926139412),(1151,828762947890700311),(1153,131406270963909),(1157,508960090515644448),(1158,609131789255658050814481842326),(1159,51682885673015),(1160,74357830277398995616235721),(1161,1080990364875956252),(1162,8892375604550803300525),(1163,508963937397039113),(1164,1085497268072390820),(1165,9076770979996407218326),(1166,1031445275377049801),(1167,8449622216635707965641),(1169,8449437547608159789189),(1170,9224480049372071608498),(1171,8389140533),(1172,990910679573217413),(1173,1139540463332327612),(1174,3557007382),(1175,53329870954518),(1176,53330676203540),(1178,16108011625),(1179,8117540287063193264261),(1180,74357830281905344559308966),(1181,9408884439714182586569),(1182,562985691240636445),(1183,8302025743298712903840),(1184,328801260268757000),(1185,70126147096801536703266948),(1186,8449581680390569533588),(1187,9335178530960543547549),(1189,972894631594926228),(1190,53330676531248),(1191,53330676473904),(1192,9335137996365948010660),(1193,40134322077713),(1194,72846340893922941463986312),(1196,1040439),(1198,81919455436868),(1199,22542136016913),(1201,990910679572709523),(1203,8449581680389965119635),(1204,1040457421158686884),(1205,1135039063399170237),(1206,9076798003793396162695),(1207,8892362086054467592393),(1209,53330676531260),(1210,9076798003793396162710),(1211,1139531116745236676),(1212,69822882502625414171885704),(1213,7932955736241568268438),(1215,9076748448252428738710),(1216,1139534415213011140),(1217,995412079304810628),(1218,8523427186985136742485),(1219,828762948898160788),(1220,71335072983970160288530573),(1222,64878098849862),(1224,1031424932129874068),(1225,51682885427238),(1226,1144046262788145329),(1227,1031430430090764457),(1228,6936804533563708219540),(1229,8523251547150365376678),(1230,391858251249393671),(1231,591805464962424588981524570308),(1232,9408911461862038323398),(1233,9408924972660920205478),(1234,15435964521),(1235,1040457421293019305),(1236,563013731605979196),(1237,959366236768223379),(1238,131956831232073),(1239,121510330744989),(1240,2080855),(1241,139105066926284),(1242,8449626711987856973988),(1243,62129387085897),(1244,68725315903517),(1245,4362256404),(1246,563003285574426644),(1247,6509740052),(1248,531472588476923942),(1249,9335097462319832539309),(1250,1031442526463664276),(1251,8560329680133324923046),(1252,70126147164364328548991125),(1253,69826908004439),(1254,4612208489316315996180),(1255,77077839584557265688633541),(1256,8449599694789079015572),(1257,4353895502397200211990),(1259,8560320698774741164228),(1260,9076653871010986516646),(1262,6510329936),(1263,13355458647),(1264,30239925518358),(1265,7121289988699581685929),(1266,33851730910282722201092100),(1267,1080973872201539612),(1268,47832446959624),(1269,9408979012556504359090),(1272,9224480046622621474994),(1273,1148538315932745878),(1274,572010484829044787),(1275,139652338819167),(1276,9408852905719624155286),(1278,999917878961823879),(1279,1040471),(1280,3763460089243790000132),(1281,1022438075987951764),(1282,4362256392),(1283,5839003656),(1284,3763315956463528099844),(1286,69218862422772157221511304),(1288,8560118009301034123397),(1289,58337681405931764137042065),(1290,5838733332),(1291,5839003668),(1293,74357498236005668642668679),(1294,9408965508355497320620),(1295,1071983720276615337),(1296,1148550411634647206),(1297,391853303446970388),(1298,1144053406526062688),(1299,1476534280),(1300,46732801130504),(1301,463918595274367017),(1302,531488533543010323),(1304,108312298430598),(1305,454910296508121129),(1306,47833655287849),(1307,46733606707253),(1309,12818325552),(1312,1040449),(1314,1112492474403037348),(1315,574473397570472579475550011524),(1316,810733704968315012),(1318,69827377504309),(1320,224855966539780),(1322,47832446869511),(1324,4612208482718910545949),(1325,66498188942734347585355909),(1328,522474738158313545),(1329,8855301950424768430248),(1330,1085497268072390852),(1332,8523251547150365376647),(1333,3763315956463528124420),(1334,140200685469792),(1335,1085493419445690537),(1336,1085493417432424617),(1337,1008905279020638229),(1338,1080962874132307989),(1339,1040457421158785193),(1342,5838905373),(1343,5838708756),(1344,1031427681043259561),(1345,40136536670225),(1347,1040432131384615062),(1349,1062975419631083653),(1350,8523251547150365376681),(1352,75564874335436931207626906),(1353,8449514115399096279176),(1354,224855832305670),(1355,6678523091085048389780),(1356,1112516666678870180),(1358,8523792471),(1359,126451756892198),(1361,574467049787510283661124100128),(1362,74356280539203979342659716),(1363,8523669591),(1364,1842020079101992969),(1365,628946084029577244935070228630),(1367,17046618206),(1368,17114832960),(1370,8560320698774204096645),(1371,1080956280015495196),(1372,70124818818631641123307656),(1373,1144046258022760553),(1374,1080989269927731296),(1375,77077581330138582339649705),(1377,16106659881),(1378,22541934690321),(1379,16980516928),(1380,1008892084880941089),(1381,626473529050466816413817823404),(1383,117112150016204),(1385,1144040762612105321),(1386,131952670482535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1294192818b1219 0x1a341ac84010946 0xafc0b586fb05e6 0x5ae2af870f0af6) (w 0xf243b384290559 0x32c32d86d90fae 0x514084892d016e 0x16cc346417f8aa2)) (q (w 0x40400680e502fe 0x216c33a417f81fe 0x40400680390b3a 0x179201cc6e501fe) (w 0x121c2518037069e 0x42406580bb021a 0x153426180390d1a 0x3940a2817f0df6))) (q (q (w 0x6f437880e702d6 0x1c3c37286a30abe 0xa2c33a4039811e 0x249c0b386b701cf) (w 0x121c18180690d1a 0x1a62a584c31176 0x5ae23485bf0319 0x92400286010a65)) (q (w 0x5ac08787d50176 0x1adc145867500ba 0x128c195858f124e 0x1bec15b86c90992) (w 0x1b64217865b00d2 0x152c15684290856 0x1a8c387855f0e1a 0x5ae04786e50072)))) (q (q (q (w 0x1dc408680e512f5 0x1adc0c0805d02ae 0xa1c06e82650cea 0x5ac346823b0512) (w 0x1b2426484a50316 0x196c03486fb056e 0x10ac21782a30db2 0x152c156858f0852)) (q (w 0x1c3c01c855f0e1a 0x1a604786a30dca 0x1a426485b70541 0x1a20b5c08f0e1e) (w 0x22da0bfc51711e2 0x2a5407280a1078e 0x1adc087810d05be 0x17ec0ca8ac30376))) (q (q (w 0xec19786190c3a 0x131c28d84a3094a 0x157c0b5817f0e16 0x28604786a30e1e) (w 0x2b0a0b5c4610505 0xa1c33a86b70b6e 0x2842a8868d0512 0x1a40a286a30072)) (q (w 0x22bc33a40698e1e 0x1a8c34681b70512 0x50c44e84bb0143 0xcac4fc83bf0a66) (w 0x153c26484a3064a 0x1adc20b86c90abe 0x15ec3ee86d90b82 0x5fe378845d0d46))))) (q (q (q (q (w 0x29e14480a70ce9 0x29e05389270d19 0x209c19285b90e1a 0x1bc42e086b702fe) (w 0xc94053417f8d46 0x101a053c5c10d6e 0x2820cac3c90826 0x2f408684a3006e)) (q (w 0x131c08485330196 0xefc2de855f0e16 0x1adc0a180e5080e 0x65436c85550b82) (w 0x1a8c2bd845d014e 0xa2402e8674806f 0x424065868d021a 0x1b6401b84170d92))) (q (q (w 0x11742bd80a7032a 0x170435b814301ca 0x1bc40bf84a70d46 0x1c3c372803900d2) (w 0x249c35b4037811e 0x1a64bf840a8073 0x23e35b82d30b49 0x2862ae844d0b45)) (q (w 0x196c1e484130ecd 0x2dc06580c30db2 0x171c52086b6814f 0x3ac47e417f806e) (w 0x19d436c80cb00ba 0xa1c14584130d1a 0x19040af830108fe 0xb341ce83a3041a)))) (q (q (q (w 0x19fc28d82a30852 0x163c15688d90b4a 0x3ae386854b0aba 0x10c449f815d0cb5) (w 0x65436c82ad0852 0x15ec07586c9066a 0x146a075c70d0a96 0x1adc2c785a505d2)) (q (w 0x1c342a5855d01d6 0x131c100870281d7 0x1ada075c51701d6 0x15742d285c905a6) (w 0xdc0bf80eb0e16 0x48a075c6a30dca 0x19d424c805d09ba 0xcec0d184af0d92))) (q (q (w 0xa140c584a90e06 0x102420583250a8e 0x2dc09641238af6 0x1fc35b810902ba) (w 0x40400682d30262 0xc6c006407f81ca 0x150c142812313fa 0x15ec03f840b0a8e)) (q (w 0x48e16685f10aba 0x1adc08482870471 0x57e07282d30262 0x68c3648a330ce9) (w 0x1bec25487030676 0xde414281230316 0x102c4ba83250a8e 0x10c432d815f0812)))))) (q (q (q (q (q (w 0xab446c82a30852 0x15ec3a582cd0b1e 0x48e386854b0aba 0x11041f783150d91) (w 0x43432d80b700ba 0x168a0bfc92d0212 0x19d4346817f0262 0xb4c35b828b050e)) (q (w 0x394006874b0aba 0x1b641e487dd110a 0x48e2f8857b0246 0x36c0ae8a5b07dd) (w 0x230c34682ab0cb6 0x248c43c417f8546 0x574346823b0e3e 0x42432d80b70196))) (q (q (w 0x1adc0bf86d90862 0x100c006813105a6 0x10a415180e50202 0x23642d282cd00d2) (w 0x15742bd858f055a 0x48c2f8870d0a96 0x10c403f865a80d3 0xab446c82a30852)) (q (w 0xf3c1bc874b0b1e 0x65420384090db2 0x1c342a5857b00d2 0xba40e440698be2) (w 0x1adc0c5805d09ba 0x1c7446382850cea 0x1ea03fc2cd0476 0x48e065807b8262)))) (q (q (q (w 0x1c7c37d861106c5 0x4040af800d1246 0x1a3411d807f01fe 0x10a4218865b0246) (w 0x163c15688d90546 0x1a8c372857b0e96 0x1b24386854b006e 0x1a420984170db2)) (q (w 0x3ac35186e5006e 0x2a1c1a4841080d3 0x15ec07f83d10be2 0x1fe144823b0eb2) (w 0x7c0cd889304f9 0x3443b885b0f1a 0x15ec144875900fe 0x70c54f407f8476))) (q (q (w 0x43c17a818b034e 0x1adc062814f0daa 0xb1c3c682bd0cb6 0x2b0a091c23b0546) (w 0xb3446386b70b86 0x57e2ae857b0b4a 0x3443b8287011d 0x23e11d855d01fe)) (q (w 0x23c00681230a75 0x40407f855d0af6 0x1fe03f867502be 0x29c2d2807b155d) (w 0x16842ae807f0d1a 0x1a435186e5006e 0x1a601b80a101d6 0xdc03488c90de1))))) (q (q (q (q (w 0x1ab400d86ae806f 0x43430f835680d3 0x23e145876e80ff 0x28635780c50279) (w 0x29e0a181410c6d 0x1b62075c04b0509 0x157437541238036 0x120430d84bc82bf)) (q (w 0x18d43fd866882ff 0x16602c8a26836f 0x7f20ddc23313c1 0x154434141bd8ae6) (w 0x14ac2c641c38a9e 0x143c1a089a0838b 0x7f6155873c8393 0x4608680110211))) (q (q (w 0x1732100c51b0e15 0x252a117c59f0afa 0x3743b042398a8e 0xa0e16789728493) (w 0x1a415bc0010d5d 0xafe052810480d3 0x1b4a14fc153053d 0xbba174c0cd0036)) (q (w 0x13d448c42ef854e 0xc5629483dc85e7 0x2195c14508dd 0x22cc251432f89b2) (w 0x10ac03b4335894a 0xd5e22e87dc8693 0x26ea18ac54f0629 0x1104124435981ca)))) (q (q (q (w 0x3940a2871a8493 0xe8e39f89d086c7 0x22121e3c2ab0b25 0x115c442440188b6) (w 0x152421283788807 0x25aa205c4810682 0xa1c2ff849909be 0x20bc18e81830496)) (q (w 0x116e24089910476 0x95c244c7d10935 0x26ac1e6829c8947 0x12a62c189f0894f) (w 0x205225dc9d70f11 0x8ec143883b008e 0x147605d85d489a7 0x3e607c873301a1))) (q (q (w 0x148613089c71331 0x250a016c02d07d5 0x13dc24a45298626 0x14a629489448a57) (w 0x2822177c21105dd 0x17403f453b8176 0x15dc1a087f48abb 0x1656155862e8b27)) (q (w 0x2a322cdc0530f89 0xa2c0d18ab90482 0x30c155824c8b3b 0x168e1e6883e849b) (w 0xec086813107f1 0xa8c40945ad94aa 0x50c08745b393a2 0x175e26e81ca8b9b))))))) (q (q (q (q (q (q (w 0x25d223fc41908fd 0x10e41f445dd88ae 0x11fe220847e8bc7 0x17be1e680d707d1) (w 0x322f8c2bd12d5 0x112a2fcc0290152 0x2322fdc37306ee 0x1c070408d8412)) (q (w 0x17fe27b8a648413 0x1a3a046c39b0119 0x1a0a300c68109b2 0x22fa301c6850002) (w 0x17d40cb460982fa 0x13e4532460f84e2 0x186e28f859e8c23 0x10a4312c4530ff9))) (q (q (w 0x114e22989dc8c5f 0x18c603283391419 0xc4c1e680d507d9 0x82600582088c7b) (w 0x109e1f38a31084d 0x23b22c7c54b0b1d 0x81c28a431d863a 0x9c1c3831e8cfb)) (q (w 0x1476063851c804f 0x29400f803d0019 0xa540f684048cff 0x1a063a987d4880b) (w 0x11342e088b50da5 0x1a0c22986de8d07 0xe7e36d86d3073e 0x57a229c989071d)))) (q (q (q (w 0x30c329415f8ac2 0x15e419f848a8d07 0x1a3e1e9877e8d0b 0x9d43b8867d0969) (w 0x8ec2bc842304c2 0x98413b80b48d23 0x81c14240b58476 0x15e40d388050d33)) (q (w 0xd1c42186908d53 0xa141ca829506f2 0x8ec24085791096 0xf3429f81e50016) (w 0xf4c05880ab07a2 0xa5413a82608d23 0x244428142758476 0x125c1c2831f052b))) (q (q (w 0x20c415a82570932 0x2424085790846 0xf441e6853f03ca 0x12d21e9c3d30162) (w 0x2ac1e982750d22 0xd1a13ac4810af2 0x200c07f83791086 0x212c25a8285072a)) (q (w 0x1e6c14d85870016 0x120411d82750a92 0xf4e0f281e70af2 0x126424b83850529) (w 0x294418825b1392 0xa6c1e980b501ae 0xa742c082990b0e 0x15e40f282750a92))))) (q (q (q (q (w 0x162205ac23b0902 0x172a13ac3771276 0x152413a83790b06 0x227c06b80ab1392) (w 0xe140fc84f904ca 0x6044e18499092e 0x12042bc81a703d2 0x19f213ac0b50476)) (q (w 0x96c2d8849709f2 0xa14140854903d2 0x8ec05280ab0d52 0x12d44258395016a) (w 0x2ae2bc848104ea 0x60424b81f904c9 0x172c3c989b2852b 0x3fc05883470a92))) (q (q (w 0x24e410286a9050e 0x2ac14a81e903fe 0x9d442584b5072a 0x12042bc800b016a) (w 0x1fec43e40ab8476 0x19b436886530dc2 0x7a41ea88328163 0x272427c837704ca)) (q (w 0x60c55a8497068e 0x260c24a40b5800e 0x1e3427a8acb0c36 0x1241a186a90a2a) (w 0x1a140d5884b096a 0x12044e1823b0af2 0x234a13ac0ab001a 0x2ad43f889c90d52)))) (q (q (q (w 0x8ec24082750306 0x19ec26e86ce84eb 0xd0e3f386ba853b 0x99428182b503d1) (w 0x125c4e4831b052a 0x60c55a80b50932 0x12cc40281ab001a 0x8ec2408579096a)) (q (w 0x1e3454840b58156 0x15f428887710166 0x12044e1827513d6 0xc7a059c0b50476) (w 0x125c0c188fb0d0a 0xf541ba85030f12 0x12042bc879b0a92 0x141405980ab0476))) (q (q (w 0x1a140064275816a 0xa5424c802b1392 0x2ac11d84810302 0xc7c28f849487a7) (w 0xa6c2a483d506ea 0x212c0248803050a 0x12042bc86850356 0x3405a80ab0476)) (q (w 0xf4c13a81e90156 0xc6c28f850284eb 0x9d40c18499092e 0xf4c05980b50902) (w 0x3455a83468167 0x144c354884b0092 0x8ec24080b3034e 0xde2059c0b50156)))))) (q (q (q (q (q (w 0x15241e5884d0a56 0xd1c02482850536 0x24540f4823b0962 0x15e405984810106) (w 0x60c00640838a0e 0x3213ac1ab016b 0x6ac13a84238f9e 0x2ac04184b904eb)) (q (w 0x20e2bc80b30902 0x108e00681830845 0x2ac24082750969 0x126213ac5790166) (w 0x15240c0829507c6 0xa1440185b10ee2 0x6ac42580490d52 0x2ac11d84810846))) (q (q (w 0x2ce13a85790166 0x20c3428ab50019 0x2ac24082750166 0x120405584228107) (w 0x9d602e89408167 0xa562bc83450915 0xde415a85070a05 0x23ec18d8265092e)) (q (w 0xf8e240800d0056 0x1e141f180b50931 0x12cc0d383d303d2 0x2ac11d85790972) (w 0x120404182950166 0x24e42cc850287c7 0xf3c0f48549034e 0xc6c13283790f0a)))) (q (q (q (w 0x60c24c84971392 0x8ec2bc83d3001a 0x120414a80b30156 0x20c1f183410676) (w 0x2ae4b5849a8107 0x18d4334888f0d55 0xfc401b40b3821a 0xa0218dc269052b)) (q (w 0x15e414387ff020a 0x28432943d38476 0x1dc42c4876d019a 0xa6c11d87b9096e) (w 0x21dc01584888143 0xf4c006818301b2 0x23cc2a480a1014a 0xa041a380e506ee))) (q (q (w 0x8ec240899b0ffe 0x15e404184af09c2 0x135c329402b8636 0x433686af0d82) (w 0x412050c001111a 0xb1c05543e38092 0x72c36040ab84ae 0x1abc10880010cda)) (q (w 0x138425f80010cda 0x2ac251448989c6 0xc7c244816504ca 0x15241f18009014a) (w 0xd1c1b9837711e6 0x138411d84810092 0xc6c2bc808309be 0x2ae36c802b050e))))) (q (q (q (q (w 0x1b041a3c05d0b99 0x433686af07c7 0x1b640158287016e 0x12fc27084e30636) (w 0x17f4375448b8106 0x1dc4000866d0d5e 0x28424582650586 0xc6c27184e1097e)) (q (w 0xa1436c802b050e 0x15e404184af0156 0x59424440a18476 0x1b6401582870142) (w 0x1b9a015c31b0106 0xc6c01586db0002 0xae04184df097e 0x1b2c2718a350ced))) (q (q (w 0x28604184e109be 0xf4c3ad882d1335 0x1ae2055c23b050e 0xac05586e70142) (w 0x28604184df095e 0x20c27182110ce9 0x21404a40a18142 0x12fc050820087a7)) (q (w 0x2ac35b808309be 0x2860158083095e 0x92c210838906f1 0x111c08b40ab863a) (w 0x1094245c31907da 0x3fc4d584a70816 0x1f4c2a480ab001a 0x2841a283410792)))) (q (q (q (w 0x8ec24085790056 0x10941e4848a8057 0x2344224822e8143 0x162408b82c909fa) (w 0xde41cc846102fe 0x104421284130142 0x3fc4d584a70ff2 0x1524015808309be)) (q (w 0x15e4240823b0792 0x165c1c4896a8143 0xc740c1824b04ca 0xe642d7867c8157) (w 0x6ac20884bd12f6 0x2aa07fc5790202 0x35c05040ab81be 0x152407f80ab001a))) (q (q (w 0x8ec24085790792 0x286015808309be 0x2ae0c082c504c9 0x7a40bf81a70d31) (w 0x3fe015823b0af2 0x19dc35c829f0c85 0x9941618116834f 0x129c21280ff0302)) (q (w 0x1f6406b823b1356 0x43208bc4810af2 0x2cc0d3422f8c6a 0x8140bf40b3814e) (w 0x1ee415782e3034f 0x8ec2bc82871092 0x69c0f4429f8056 0x1d6c3dc82c58532)))))))) (q (q (q (q (q (q (q (w 0x1f6406b802b0476 0xde2164c4810af2 0x19b218ec57f0756 0x207c35741918322) (w 0x144c18e85ca8683 0x9dc25e81e90fe6 0x45c06b829f0056 0x1f6414c808309be)) (q (w 0xb2412b84810af2 0x58423b845884af 0x24c18c88950722 0x7b40fb84a3012e) (w 0xf3412b81e30586 0x2403880ad0fb2 0xb2413b84bd011a 0x2c01584810af2))) (q (q (w 0x39406b829f0166 0x138426f84e3022e 0x11cc1e9408d8106 0x107423a843d0882) (w 0x12440c0802d07da 0x8ec059808d04ca 0x3941e680a109be 0x2c271811700e2)) (q (w 0xa7c004808309c2 0x6dc086408d81ae 0x11cc0428095014e 0x107423a843d0882) (w 0x12440c0802d07da 0x8ec04682a304ca 0x3941e680a109be 0x2c271811700e2)))) (q (q (q (w 0xa7c004808309c2 0x16143f9407181ae 0x99415287b4810b 0x1abc11d81e30302) (w 0x1384355805d0142 0x23604184e30cce 0x2340bf84ad0109 0x20c24085790b0a)) (q (w 0x284357881f0056 0x15e4240823b0a92 0x16241bb8514811b 0x2542c189ce812b) (w 0x92c00681ab097a 0x99416181f90946 0x15e40f181e50302 0x20c26f823b0902))) (q (q (w 0x1b0204ac0710056 0x1740c841178582 0x3fc0728a05022e 0x23405084e309c2) (w 0x8bc42241178106 0x110400e80b3014e 0x3941f6841d08ea 0xdcc1cd8491005a)) (q (w 0x145444a8265050a 0x79c14c829b045a 0x138425e8085022e 0xac04184df09c6) (w 0x120411d85490142 0x99200ec08d0af2 0x6ac0bf8299016a 0x20c04a801d095a))))) (q (q (q (q (w 0x8ec2a480710056 0xfb200ec5790902 0x144c4268379088a 0x1604055817f03d2) (w 0x1524015801d0afe 0x762bc84810476 0x743dc82c504c1 0x8ec24085790a92)) (q (w 0x27fc357401d8056 0x7a4288870f1482 0x284015857902fe 0x19dc51a86ca805b) (w 0x245c1fe40858dce 0x19b42b08a0701e2 0x12fc0428ac30cd2 0x20c26f84e309c2))) (q (q (w 0x21600e83bf0142 0x1ac4326819900f9 0x4e40a280a70276 0x1aac078805d021a) (w 0x138404286af0cce 0x1c4050808309c6 0x761b9801d0796 0x7203ec1811369)) (q (w 0x96408a401d853e 0x14542c2877104fa 0x6ac11d857903ce 0x25c0538108810b) (w 0x96c24d837f071a 0xf40218205050e 0x3fc0f4899501ca 0x6ac25e80850fe6)))) (q (q (q (w 0x2dc06f80dd001a 0x137c11d8579003a 0xdcc038802b0106 0x120418c807d06ea) (w 0xb8c0c0889e803b 0x12a433e4043896e 0x6c2e5408586f2 0x57c2d2808d8dd6)) (q (w 0x10c042850f012b 0x137c11d82cd040e 0x15e40d584bd003a 0x20c050802b0902) (w 0x2341698094810b 0xa1c04180a109be 0x15e40d5808504fa 0xa1c05083410476))) (q (q (w 0x6ac11d808504fa 0x12a41bc40858af2 0x6ac25e80850a1e 0x120411d801d0056) (w 0xad401640858af2 0x116c14f826509fa 0x3406f81830496 0x8ec240801d010a)) (q (w 0x814021401d80e2 0x12f411d828714d2 0xac24085790356 0x20c41018042805b) (w 0x69a038c2870af2 0x21dc15782e30572 0xb403880a5001a 0x8ec2bc8287053e)))))) (q (q (q (q (q (w 0x2dc1a3402d8056 0x20c26f870a80e3 0x23602e8a04810b 0x99415982c301fd) (w 0x6b422e85ce812b 0x1dc44bd84ad0356 0x138c11d857901fe 0x286016808309be)) (q (w 0x9a4055c001006d 0x1afa059c083097e 0x7433584e1011a 0x236072808309c6) (w 0x72c32881650129 0x1b74108808d0fca 0x8ec059866b0d7e 0x21400e84e1097e))) (q (q (w 0xc52046c08309c6 0xa1204ac4310552 0x36400681ab1476 0x1b343f2864f01a6) (w 0x84411d857900e2 0x1f41df87c080e3 0x143c2d883790a92 0x1d2c33d89f30142)) (q (w 0x6ac25e8285059a 0x19b404a86491116 0x19ac33c854f0002 0x8ec240857900e2) (w 0x7401584e1097e 0x2dc04184e3010a 0x23405b8359011a 0x1c62ec864c8057)))) (q (q (q (w 0xae015802d0d6d 0x8442eb82c7114d 0x31437386c10ca6 0x1b4203ec0b7019a) (w 0x19b2042c6bf146a 0xf8a046c66b019a 0x8ec04280cd00fa 0xac18d808d00d2)) (q (w 0x138426f801d005a 0x7604184e3097e 0x126c012847b071d 0x106c20e884d087a) (w 0x269c1bc801d0202 0x12042bc84b909c2 0x22c026402b8356 0x10f41c783b700e6))) (q (q (w 0xf242d48410805b 0x12e4270802d083a 0x6ac2bc84bd0a22 0x74240849b004a) (w 0x16c41424025934e 0x51c31f402d8a92 0xde44268024809b 0x107a012c00d0056)) (q (w 0xa142a3841b13f2 0x1dcc4fc406985be 0x1ce20d841f0526 0x19b437482ef0d5d) (w 0x1a4039407d8dce 0x269c00e802b004a 0x12042bc84b909c2 0x1072012c00d0356))))) (q (q (q (q (w 0x9f408082930b82 0x7a43b88241050a 0x1384288802509fe 0x15e425c89a7097a) (w 0xde40d5801d0902 0x6fc0f44025801a 0x138c4b481ff02ee 0x11f41c7402b8af2)) (q (w 0x82404e80810256 0x1dc41f6811909fe 0x1ffc13d87730482 0x213421e802b0526) (w 0x7424085790836 0xd1419f80490b82 0x289a034c1ab06f2 0x19ac31d87fb01e2))) (q (q (w 0x34034802480e7 0x9419f8345083a 0xbbc36e4025801a 0x1a633586db0d5a) (w 0x1a6034800100f9 0x1b9a03ec6710c06 0xf7c0b286d10912 0x13fc03e84950936)) (q (w 0x120413d82cd0ee2 0xcfc1a281ab003a 0x1f600e82930092 0x2c2040c01d0525) (w 0x58c39785cf07be 0x180c2dc80688107 0x1a2041c0830ce2 0x20c04b8a630b3e)))) (q (q (q (w 0xb3417286710c06 0x2043ff827b0a82 0xdec1c28383070e 0xde40d5857900fa) (w 0x124020833f068a 0x74071800d008a 0x24c1c0809a80d3 0x114a03ec21f05fe)) (q (w 0xe2c1c683870702 0x144417e820a8103 0x2c400080728107 0xbfc2e082fb025a) (w 0xcfc33880e3068a 0x9ec240801d0102 0x3402481ab05be 0x32c1cf86be80e7))) (q (q (w 0x19c430181c304a6 0x12ac0b285b508e2 0x12041c184950936 0x20c0f484ff00e6) (w 0x9ec118824100fa 0x1a416f8527050a 0xde40d5801d0af2 0x124020833f068a)) (q (w 0x822034c00d008a 0x151c11c83e7088e 0xa144728aa480e7 0x15e4034884d00e6) (w 0x941bc81ab003a 0xaa012c00d0092 0x5dc55f4069909a 0xb41c28241092e))))))) (q (q (q (q (q (q (w 0x138c24085790056 0x9403483d5143e 0xde40d583450092 0x10e41044025801a) (w 0xae1e583eb07ce 0x532016c3130c21 0x8fc00640698186 0x1ce133818304c2)) (q (w 0x9ac008803b01f1 0xee07b85530e56 0x9c203ec57306ad 0x2b543394081832e) (w 0x21616e808e8107 0x23d2045c2b913c5 0x10643a4408d8ade 0x24e2af898c811f))) (q (q (w 0x10a04ac3cf0805 0x1334092404385ba 0x26e02d8a26812f 0x23a204ec3f307e9) (w 0xd7c16c84b70e9e 0x136c38840a18346 0xc3b240b18cf2 0x12fc05b85c1112a)) (q (w 0x148400680650002 0x2ae403a821b055e 0x1be419f81a50eee 0x12fc00680651526) (w 0xc02001c28d0002 0x26e4166874d02ba 0x4066886504d6 0xb8c13381cd01ee)))) (q (q (q (w 0x284430818b033e 0x425f828d0df2 0x1704390885e8167 0x214437c80a110c2) (w 0x2c1468001097e 0x26e43a640a18006 0x2d600080cd10ca 0x1c62062c4c70e0d)) (q (w 0x764042819f13d2 0x22c3a781e9009e 0x2d40bd89971526 0x28405b80a501a6) (w 0x425f8003047e 0x222c0594003851a 0x1ac0ee8a93016a 0xa34001800702f2))) (q (q (w 0x32001c001097e 0x185405282f91422 0x1a1c43081a30af2 0x1be442e849f0a5e) (w 0x170405b81b3097e 0x2944090836a810b 0xc2c3c586170766 0x334007806b1516)) (q (w 0xc0c1a68001097e 0xbac462400f890a 0x3c4045c7650216 0x1d9400780e3013e) (w 0xf5c0428485016e 0x1a8a007c0010006 0xf042b080858e8e 0x3e001800f0516))))) (q (q (q (q (w 0xf042b080030109 0x34057899a810b 0x2aac0d187eb0d0a 0x32c345409f8902) (w 0x133c344802f013e 0xa2c25f8a750b82 0x3c421a808a8143 0x12142a783c10ac2)) (q (w 0x2052059c0010d16 0x27c342800d015e 0xa2c240876b0346 0x21405084bf0166) (w 0x40668003001e 0x57417b8128813f 0x3405680af1336 0x14bc3b581a30e9a))) (q (q (w 0x27c43286f9102e 0x2841ee84290516 0x334001800f010a 0xe2a783c10002) (w 0x25e42ce8175096d 0xc035802f0df2 0x12fc06680850516 0x1a1a001c00f0002)) (q (w 0x8cc13887510372 0x3dc00085610196 0x400187da801f 0x1ae426d86668007) (w 0x98405b808a805f 0x2743d98231046e 0x2aec4d085710a22 0x243c39b8629064a)))) (q (q (q (w 0x74148866501ee 0x26e455b89270cc6 0x33405884bf0782 0x20ac0418481090a) (w 0xbe0018001005e 0x1c32041c0c50e21 0xc0514085819a 0x3dc54388608117)) (q (w 0x190204ec6f901ca 0x13c0a982e10776 0x1d94181810b0212 0x231419286f90236) (w 0xbc045885d013a 0x280204fc0030002 0x27c06480bd036a 0x217424f809d118a))) (q (q (w 0xd34000811b0df2 0xe0458003005e 0x25a4132830312b9 0x5ec15182310e06) (w 0x1a3443a8533098e 0xbc04580030e16 0x153c06680010ac2 0xc442ff40038782)) (q (w 0x22e22a8aae805f 0xe00189ff0875 0x9204ec77113b1 0x269c27d800b000e) (w 0x961ba83730902 0x27e36684d90e21 0x127c53b800f0c01 0x1b140b480250d2e)))))) (q (q (q (q (q (w 0x16f41f884bf0ce2 0x215a007c0010006 0x4e40ad863910d6 0x8cc4ce80168143) (w 0xa5c55f82c30c02 0x284093812d0546 0x10c44f385c10d56 0x1b2c3b280b707b6)) (q (w 0x19c425f83c10a9e 0x1b142408485108e 0x1a5c066809f02d2 0x28600080030b7a) (w 0xb0c3008233002d 0x4b41518297157e 0x211c33884bf024e 0x5a43628481090a))) (q (q (w 0x254a00bc0b70d2e 0x4e40ad86430f96 0x153c3b28329002e 0xc2de86970782) (w 0x5e00080a109b2 0xe0c00b8a5913cd 0xf5c0078303004e 0x33404f83c10a9e)) (q (w 0x19c43628169004a 0x425f80030b7a 0x174c53b400f87e2 0x1b1433887e90c02) (w 0x1e2200bc43102d2 0x120427d8007063e 0x1a5c1928738804b 0x1b140b4800f004a)))) (q (q (q (w 0xf5c06684bf0ce2 0x400185bd07e2 0x5ec4458a96804f 0x19c411882330c02) (w 0x6940cf89c10d8a 0x1a5c01384b90316 0x3c00b89e7004a 0x5a42408571013e)) (q (w 0xfc42de86710d8a 0x153c06683d70ac2 0xc00084bf0782 0x29dc0bd8a46801f) (w 0x2a7446f40178902 0x1a8a012c0010ac2 0x6cc3434027930a 0x17d407d8080813f))) (q (q (w 0x27c06780bf0baa 0x127c2b080270466 0x1a4a013c1b30062 0x158400b8027153a) (w 0x3c00084bf07ae 0xa7200bc0070006 0xc000801713fe 0x2a744314017801e)) (q (w 0x42b08017004f 0x9a00bc00f0006 0x15840018001001e 0x3c04586ce804f) (w 0x1a8a018c5610006 0x12fc1f8867509f6 0x22e00084dd0902 0x18a404fc5c90d6d))))) (q (q (q (q (w 0x5c00780250116 0x1c3c0188003004e 0x2a745694017801e 0x4001800f002e) (w 0x12dc13e40038ac2 0xc357400f850e 0xc5c24c40178d5a 0x13843a1402589c2)) (q (w 0x2212013c5770902 0x258a018c57308ba 0x6c36b408b81aa 0x7a2050c6e3019a) (w 0x9040f8876f14de 0x113c07640a384fe 0x23604680d0815b 0x2be1e58433123d))) (q (q (w 0x82a058c4511325 0x137c0d48075008a 0x2d61d6880c8167 0x121a05ec23b0ef1) (w 0x43a05fc54d0986 0x9d2062c1091552 0xc0c24640cf8606 0x3b62b788a281c7)) (q (w 0x150c4a180210f05 0x3fe19d84c081f3 0x4560f4879b0bc1 0x45e20884b10b69) (w 0x206a08cc42f0b19 0x1b4506412581e2 0x63c0584127877a 0x4a60fd88248163)))) (q (q (q (w 0x1a32095c9f70b4d 0x6c3864147857a 0x1740a288ac829b 0x4ec45641538d9a) (w 0x254200837882b7 0x586165868c812b 0x58e2ad80cb1399 0x160c22f81130eb9)) (q (w 0x282422880fc8227 0x9c434380bb018e 0x3f62b1823301ee 0x1f7a0bfc0ef137d) (w 0xce41b341838852 0x65e143868c8323 0x1b7a0ccc2351459 0x1c320d3c6eb0006))) (q (q (w 0xf413d41a980ee 0x9a401b41ab807e 0x1b8c00186d6835b 0x6de145877a836b) (w 0x1a320dcc5c90e15 0xf0c36c41bf8786 0x1894215842f0cb6 0x6e4378870d0d1a)) (q (w 0x72e53686f68387 0x1c2c0e185bf0e1d 0x1b820e1c70b0b8a 0x7fc08a41cd85d2) (w 0x59e0b3887a822b 0x18b20f3c9270c99 0x3bc04d41838306 0x8fc06b82648137))))))))) (q (q (q (q (q (q (q (q (w 0x1d4481836e83db 0x1344530407586da 0x7ee1e585e283ef 0x11e01e804700e9) (w 0x1aba03ac0ef1409 0x1eea066c6ad019a 0x23341bc4205828a 0x87e0c589a2840f)) (q (w 0x15fc21b842707d1 0x8be15d868c845b 0x8d60c082b904bd 0x42a11cc8770d19) (w 0x1e202bc057018e 0x9243464079888e 0x37606e868c8493 0x1c3211fc23f0d19))) (q (q (w 0x13242c841238246 0x4c087424b864e 0x76c12d81de84af 0x5ce0b9868c84b3) (w 0x1a3212dc25f0d19 0x984346425f84c6 0x98e15c868c84c3 0x1a32132c2650d19)) (q (w 0x91c070426784ce 0x36606c868c81c3 0x1a32069c0d30d19 0x37c34640d781ae) (w 0x9de146868c81bf 0x1a320bcc1790d19 0x8ec346427f8512 0x8f611e868c8477)))) (q (q (q (w 0x1a320bdc17b0d19 0x91c14941818302 0xa26123828e850f 0x6220c2c2470309) (w 0x9743464189848e 0xa2e163868c84bb 0x1a32146c7a70d19 0x20ec346428f8f66)) (q (w 0xa4e3d8868c8523 0x1a3214bc78d0d19 0x208c34642038406 0xa6e46a868c8533) (w 0x1a3214ec8a10d19 0x2224346429f8e76 0xace3e9868c855f 0x250a15ac9230d19))) (q (q (w 0x1e4434642b9848e 0xaf64c3868c8577 0x1a32160c35b0d19 0x124c34642c3948a) (w 0xb1e1238a72858b 0x1a32164ca810d19 0x2ad434642cb8642 0x4be123812e85a7)) (q (w 0x1a3216cc2471491 0x17c434642dd8bde 0xb8e2d1868c85c3 0x1a32174c75b0d19) (w 0x10c34642eb89a6 0xbbe211868c8087 0x822015c2470055 0x1cc3464209848e))))) (q (q (q (q (w 0x95612a868c80e7 0x1a3200ec01d0d19 0x2f4346400f801e 0x3e612380f8817b) (w 0x14a20f6c1ed0d19 0x22f43464247848e 0x8d611a868c85ef 0x1dd212cc2590d19)) (q (w 0x9200ac0150026 0x59424640258902 0xbee151879685f3 0xacc17785431289) (w 0xb8c1b383710082 0xa6614c849885fb 0x1c9217fc5730665 0x1ef2180c3c9082a))) (q (q (w 0x1fdc381430b926e 0x1c244ac86a0862b 0xf2420b83010b26 0xc541bc43178636) (w 0xc561e4808f062e 0x40a18bc87f1235 0xf24047431d814a 0xc7618e87dc811f)) (q (w 0xb64207842706f1 0xf2420b85351252 0x25643804321811e 0x2fc34f4327817e) (w 0x3401883270653 0xaec1f382dd0606 0xc6c48e83c9082e 0xc8418e4327862a)))) (q (q (q (w 0xc6c22683270412 0x17741b0840c863b 0x25620b80950206 0x2542b985650e1d) (w 0x23c18a831b0792 0xc844ba431d863a 0x294207837908ae 0x23c20b800b05ba)) (q (w 0x2fc380400b863a 0xf9c18183290ad2 0x2c12485730792 0x105c48e831b062a) (w 0xf2400580d5012a 0x105c1f4808f0636 0x256401b400b8792 0xc041f8870f011f))) (q (q (w 0x2c219843d06f2 0x25639086d08017 0x1252004c0090205 0x2fe18884f709d6) (w 0xb76277817b0939 0x5b6275816d06e1 0x194a18ac23104bd 0x112a18ec6e90efa)) (q (w 0xec445c432186fa 0xca609f846e864f 0x19120a4c1490c65 0x1a431f433380d2) (w 0x1df419940698caa 0x10dc0348149009e 0xee41de83af06f2 0xd9c027839d06fa)))))) (q (q (q (q (q (w 0x10a4275831306da 0x5263be864a80d3 0x24942bc87510d4e 0x10844a280b70bf2) (w 0xbc0b2844b0796 0x6c2fd834b0382 0xbe231806907e2 0x1982199c7510d4d)) (q (w 0x249c326862f0b7e 0xce64b7842d0cbe 0xc4c460897706f1 0x5443c0433f92de) (w 0x271405b83390683 0xce621484eb0626 0xce434183410ca5 0x10a42758313005e))) (q (q (w 0xce621f81cc805f 0xd2c0e081650499 0x1a437a86550bf6 0x43a126c02f0672) (w 0x1b42e48339814e 0x840fa80b7030a 0x14e454c8495128a 0x13c27583130a6e)) (q (w 0x120448843418c56 0x192c0a78694868b 0x7441408751021e 0x5940f5818503aa) (w 0x1b419c41d1809e 0x11e404c41d5809e 0x4a40ea806f0a46 0x2a405b81d1093a)))) (q (q (q (w 0x267c0068967014a 0x172418984eb0772 0xd041a2834b072e 0x93431580af087a) (w 0x3e44a2406980d2 0x1be189806b003e 0x13ac126862b00d2 0xcfc2ca86f480d3)) (q (w 0xbc034800b0caa 0x2fc315844a805f 0x1f84123854300ca 0x1c104802b128a) (w 0xae2758313005e 0x150c1e6850101c1 0xc4c01583e707de 0x25541bc402b89d6))) (q (q (w 0xae400680bf00ca 0x1f5c04585430796 0xac275831307ce 0x341d78630805f) (w 0xc4c1e683790572 0xebc0c8406989d6 0x1ef44a2408b86f2 0x111c21c808b00d2)) (q (w 0xc4c275802b005e 0x264037816c8133 0xc4c015802f0872 0xb4c006402b89d6) (w 0x25140fd85430116 0xb8c27580dd0eaa 0x32017c3130056 0x1be189802b05c6))))) (q (q (q (q (w 0x22e04583b506b9 0x2661698543053d 0x264189808b00dd 0x19ba037c4eb0056) (w 0xca432a863f158a 0x2dc057802f073a 0xd741de8429128a 0xb8c2758099001a)) (q (w 0xf2c189802b07ce 0x149412c408b80de 0x104025808b05ba 0xb8c04c800d06ba) (w 0xac03783cb128a 0x18fa020c31309d6 0x43c025c141027e 0xef405b80af005e))) (q (q (w 0x13c1e5894506ba 0x1bc006804106da 0xac17184eb0132 0x2854372402b8626) (w 0x10a41e589d1016e 0x10541ce832b028a 0xebc1da83790056 0xbe01584190de2)) (q (w 0x10601584190de1 0xdac01f803d0509 0x12602480ea80df 0x1272045c23f0a91) (w 0x10204cc4f90302 0x119c55140a58e4e 0x9c429881c50e6e 0x19d2054c0f71326)))) (q (q (q (w 0x158c0548703031e 0xbc27583130e1a 0x2a2070c01b0082 0x1c343878a210316) (w 0xbc275831301c2 0x6c05285630082 0x2a629b8308814b 0xac20a80a50dc9)) (q (w 0xac20a86e4814b 0x2dc2148a0281c3 0x3ec0a2846b0212 0x10407084510626) (w 0x1a61e5806881d7 0x1043a880b70745 0x1e0c0bd806902ca 0x2fc052860909d6))) (q (q (w 0x1b92052c0e101d6 0x10420a842911d6 0xa1c0d740e18056 0x1a8a075c5bf0b56) (w 0x142c05440a5814a 0x3ac0f540f98726 0x13e424a849d0a8a 0xc4c0f18a71005a)) (q (w 0x2942ba802f09d6 0x126024806e805b 0x194105804506d5 0x614286821d0336) (w 0x1514120878303d2 0xbc27583130092 0x29401687710aea 0x73c2fc8284808b))))))) (q (q (q (q (q (q (w 0x1dc42ba81850146 0x11415f80a5005a 0xd2a037c02b082a 0x16fc14340a381f2) (w 0xa14051836b03a6 0x1bc3c1854503e2 0x13ac1898045057e 0x15d4017802b082a)) (q (w 0x116052802d0ee2 0x7c3c180a306d5 0xc4c02280070052 0xbc015841509d6) (w 0x116052802d0ee2 0xb402284810229 0xac1f080a509d6 0x15444fa8252805b))) (q (q (w 0x1be18e8325008b 0x49c027813f021d 0xbc06a806f06d6 0x5940158415016e) (w 0x104016870f09ea 0xc4c24a84f9030a 0x3427587830052 0x1be27587830052)) (q (w 0x1ba449381b70d5d 0x1941b58325008a 0x13e40c2806f0342 0x594014870f09ea) (w 0x13ac1898783092a 0x2dc0528041005e 0x1160158415005a 0x3402482cd0255)))) (q (q (q (w 0xbc275831d01aa 0xa42a28537014a 0x57c020870f0dfe 0x5940158415005a) (w 0x11424780e10626 0xac20a815f1396 0xa6020802d0e1e 0x1be3be84c50cc1)) (q (w 0x28e06d831d0e1a 0xb3425b812b0d79 0x354037831c81b7 0x249c06d8049001a) (w 0x127427c80a30e1a 0x14dc2a2802911ae 0xc4c016815f008a 0xbc015841509d6))) (q (q (w 0x1b92014c0a50082 0xe5450e870f07ee 0x841b583250726 0x1a427c8337000e) (w 0x14e429f83bf159e 0x27443c18495017e 0x13ac18980291406 0x104017802b082a)) (q (w 0x1c3a003c0a501c2 0x12416687710e96 0xb4c29c83cd001a 0x3840178a0313a2) (w 0x8ec18984eb0132 0x122010c0a5000e 0x1f9c38a85750ee2 0x105437482b30d76))))) (q (q (q (q (w 0x13ac04c802f0056 0x8ec28b81c30626 0xa601080a5000e 0x235c24a825d1255) (w 0x384275831309ea 0x196a015c021000e 0x374016c077085e 0xa400380410042)) (q (w 0x18c19340078056 0x10c0cb827a8043 0xae06b800c8053 0x177a017c9c50576) (w 0xf12020c0c500a2 0xc8c37d40458832 0xa9c3cb40498d92 0x1a6164867480c7))) (q (q (w 0x1be07480f30ba1 0x9cc51480350101 0x5bc2f685f300de 0xcec0de40358ac6) (w 0xd611980348103 0x99a04cc1e10ce9 0x5ec33a40a3845e 0x10a407183ec814b)) (q (w 0x31622886d2817f 0x206ac4db0001 0x131c00040db8996 0x38e0ee867481c3) (w 0x12d4192818b0f99 0x87a075c0f70966 0xb342a9826b064a 0x141407b80eb0152)))) (q (q (q (w 0x8b41b040a98ae2 0x3ce19e83c91182 0x13207cc14b1591 0x13c433a404d8296) (w 0x456042812281f7 0x212091c1630109 0x110402240ad815a 0x3e11d800e808b)) (q (w 0x22c2059c5090165 0x15c408b41278286 0x4a62ab81f6822f 0x19d200ac0c90029) (w 0x88c33a40c98442 0x4fe0ba86748257 0x19d20a5c1730ce9 0x89c33a415f8436))) (q (q (w 0x5b6114867482c7 0x19d20b7c4ed0ce9 0x13bc33a417389c6 0x5ee273867482eb) (w 0x19d20c0c4e90ce9 0x87433a419184ee 0x1b60368674835f 0x19d2033c0670ce9)) (q (w 0x19433a406180c2 0x5e60bc867480cb 0x19d20dbc27f0ce9 0x67433a419b8336) (w 0x67e0cf8674833b 0x19d20d2c1a50ce9 0x5dc33a41a38346 0x5f60be867482ef)))))) (q (q (q (q (q (w 0x19d2035c06b0ce9 0x76433a41a18342 0x7160eb8674837b 0x19d20e7c1df0ce9) (w 0x6cc0d841d183b6 0x61e0d981868363 0x13ca0c2c1b30309 0x29424c41b38366)) (q (w 0x12540fa818483a7 0x68c25c41858932 0x4c12941d58af2 0x43a009c0c70216) (w 0x4fc25b404d809a 0x31e07380e31336 0x4ae09581af03d1 0x4fe0d180e71029))) (q (q (w 0x252051c0dd0145 0x4bc05040958006 0x26bc49b412f87e2 0x233421c8112835f) (w 0x1ac2089c301035e 0xa9c0c141d78b7e 0xc641f7418389aa 0x5f43e741d9888e)) (q (w 0x1bb20edc1730902 0x16920eec429123a 0x90406341df85aa 0x3240af818903d2) (w 0x6040d181cf01c6 0x32605282bc818f 0x6f204ec5750139 0x3a0c4c27d080a)))) (q (q (q (w 0x3e13183050336 0xfc0f4814b0131 0x54c353403f833a 0x5bc052849c833b) (w 0x7860c88234839f 0xacc1f4894b11cd 0x1c1c0fe865883c7 0xfe01f81bc83d7)) (q (w 0x7c60bb84f91231 0x7de27e8177092d 0x7d60f781f50131 0x1b220fec75f05e1) (w 0x40405e42098542 0x1ab205ec1b70342 0x5a41044101856e 0x86e15382828417))) (q (q (w 0x1c32105c20b0de1 0x16dc105421d8072 0x87c1a4870c843f 0x88637886d9043f) (w 0xda111c5b90d4d 0x50c44342278006 0x24c1a880748453 0x5a40018037031a)) (q (w 0x1b2435b82210e06 0x24e11085bd0db2 0x1d404d8217024d 0x16dc38640759132) (w 0x1bc20b4c3490137 0x1b6404985c1043e 0x87e0c581c48127 0x154437287ab0109))))) (q (q (q (q (w 0x73449386f48443 0x1b92110c221045b 0x2a5411442358006 0x129419a81930c3a) (w 0x24c1a685630002 0x24e35b87030156 0xc441b281f50a05 0x2940ba81d3092e)) (q (w 0x8a64d280928157 0x90638683490de1 0x8a6114870b0b6e 0x8a404985bd1269) (w 0x9e420281c48127 0x24e04986d88453 0x91e37780e10dc1 0x262126c1631425))) (q (q (w 0x1a82129c16300da 0x93212cc55f0ac6 0x90212ec14b05b6 0x24c2e080930b76) (w 0x15d400780688127 0x24e04986d88483 0x4a131c0b702fd 0x9de119827381de)) (q (w 0x121413cc6c50091 0x127c2a78277006a 0x1b9213bc6a30126 0xa1e3d1827f810a) (w 0x1aac35c84d90201 0x9de18d82768203 0x1b0c370832f0de5 0x40613b8101050e)))) (q (q (q (w 0x146a13bc9270445 0xd4296868105da 0x1a5a13bc48504ee 0x9de24f8277146e) (w 0x9de13b8a370d49 0x28dc34f80630445 0x1adc080809304ee 0x18c00181ac80c7)) (q (w 0x5f401240638202 0x7a41e78245001a 0x6043c981f706f2 0x9c0cf81a50902) (w 0xd40ab8256804b 0x32c35386f50666 0x120449d8025124e 0x6042b8849f090a))) (q (q (w 0x13c036804c804f 0x2641068200809b 0x1a8c3a88165009a 0x1c2a026c0cb0302) (w 0x43c00a8035099e 0x1344308abd02ae 0x127c01382890196 0x3fc14240158a9e)) (q (w 0x50c06587a50ae2 0x540d181d50a8a 0x18c35b833b0302 0x9e11080158126) (w 0x1ac406683490d75 0x3200ac015004e 0x209c05a83d1008e 0x105c3fb833b0102)))))))) (q (q (q (q (q (q (w 0x18c0c08235004f 0xa5200ac0150126 0x8b2026c6b7146e 0x13400a809b0f46) (w 0x1ac409186ae80c7 0x542de804d00c6 0x68c1b1827a802b 0x24c35182df01ce)) (q (w 0x5447b804d802a 0x944151824c80c7 0x39408481410c7e 0x9ec1188655058e) (w 0x39c0d1813f0fd2 0x18c026869d05be 0x13600a854f0126 0x9cc01a4063840a))) (q (q (w 0x1b0c2dd86f50252 0x13411980630de6 0x542a78093093e 0x4fc2a281d4806b) (w 0x60419d86a3009b 0x8140498015006a 0x176c00a40358de2 0x39409081d480c7)) (q (w 0x413d8545097e 0xb7c07381a3027e 0x24c1a4869d0dc2 0x2060318035002a) (w 0xd2416386870dc1 0x127c01a80630102 0xd600a85bf0126 0xd2013c181004d)))) (q (q (q (w 0x9200ac0150b82 0x6042b884811276 0xd641a865c804b 0x1260b984bf0091) (w 0x117c4b6800912e9 0x7243ca8379063e 0x15c424080a50932 0x107c024826904f2)) (q (w 0x1c340498015052a 0x194035800c8013 0xc0c036836a8093 0x6342438641073a) (w 0xcec0c082150df6 0x153c0498009004a 0x24c004802511c2 0x1c3437886b70e16))) (q (q (w 0x1bc40b486f10692 0x26378834904fe 0x120400e80eb0d39 0x18e11d813e804b) (w 0x99a036c5db0011 0x12644e4838505c2 0x12040b980a5092e 0x97412940818322)) (q (w 0x24ec1c28206816b 0x29424b84990156 0x2ae19d81810902 0x1bb2065c34900d9) (w 0x1b0c04084d90646 0x242df80cb0de6 0x2d2075c093002a 0x99a05ac22f0322))))) (q (q (q (q (w 0x221c05b83d905f2 0x8bc05a863f0282 0x1dc0c884310caa 0x162c05586ed157a) (w 0x1a74075818100da 0x18c0c885bf0196 0x18e04980150012 0x7840fa823f0091)) (q (w 0x125c24c83850a06 0x6040c88481014a 0x7340008abd0102 0x5404980cb0dc2) (w 0x242df80630012 0x45a031c2270013 0x9b413882cd01ca 0x8c42a085470316))) (q (q (w 0xc7c011826503a2 0xe1428181ef03f2 0x29424b84991392 0x158c049848102e6) (w 0x8c01382788047 0x117401385b900c6 0x5600480150126 0x16f400a82350011)) (q (w 0x29aa004c6d90012 0x4cc008810d0176 0x158c0a2817f01de 0xe144b540158466) (w 0x8440a1879c8047 0x18e5618008804f 0x39420483250ad9 0x354372406d93a6)))) (q (q (q (w 0x18c55840818012 0x84409340638e1a 0x18e1a480628127 0x992055c4db0455) (w 0x1bc205ac0d91072 0x24c14a406380c6 0x18c2e086b70012 0x137410440098e16)) (q (w 0x240404063869a 0x5c2004c6d90e16 0x181c03781070bda 0xd2404d800880df) (w 0x2600485bd0de2 0x1b62040c5bf0d55 0x20241fc40098012 0x1e7c17f40939326))) (q (q (w 0x85a065c32506a2 0x19c00640d980b6 0x3cc203406180c2 0xf242b988c102d6) (w 0x1941b44067882a 0x26bc190875d001a 0xf2415d83e705c6 0x3ae1bc830f082a)) (q (w 0x2410580670b9d 0x24744d7891281e7 0x20e04186f90efa 0x6207fc93d0ca9) (w 0x43c03f88f90196 0xf242b983d7021a 0xb3c03a40198012 0x145c14a80758d92)))))) (q (q (q (q (q (w 0x872080c0f304b2 0x6a2083c0f30b72 0xf2420983e90852 0xc42dc81070566) (w 0x241e480f30826 0x45e0a4869c820f 0x41e08385c10415 0x44c081876906f1)) (q (w 0x40e0048301082a 0x40c072892f0cb5 0x184c1e48415110a 0x48608380090ae6) (w 0xaac1e3879703b9 0x40c09086f50caa 0x1054442861300ce 0x2400583c90ae6))) (q (q (w 0x24bc32f4103820e 0x40e18d81028243 0x1d742c184830115 0x40c15d80eb005e) (w 0xc040338885080e 0x15cc083800b082a 0x822045c0090792 0x1bc4004808b0432)) (q (w 0x127c00a829481d7 0x40e378808b002b 0xa542b1889b0d6d 0x78a081c1030b82) (w 0xf2420980310b26 0x49e0d28a1a820f 0x160c492823f001a 0x12040e48499109a)))) (q (q (q (w 0x12fc36281db014a 0x864081810701d6 0x241e485730116 0x3ae08086b68117) (w 0x44c3ae876906c1 0x4061808415035e 0x1aec32f86270e2d 0x86c32541038d4e)) (q (w 0x1ac2083c77d0c9a 0x40c083869d01fe 0x3ac20a84070202 0x22c2db83c90ae6) (w 0x1df432d40ff8012 0x22c2df80fe8207 0x3fc00a86f081ff 0x3fe3478224802b))) (q (q (w 0xacc08082c1047e 0x221420384830eba 0x15cc20a80070576 0x5407585b70792) (w 0x22c2df80090116 0x158c03a86b6802b 0x8642df8517052a 0x56004808b002a)) (q (w 0x253c44c80d90d91 0x514077810d059e 0x48437a40758ac6 0xfc40d6801481b3) (w 0x15b200ac08b0b7a 0x22e2b989d30c3e 0x3ae00a88190411 0x3ac34e808b0ddd))))) (q (q (q (w 0x96440c80090792 0x1b40f5408b802a 0x1fbc06c80eb822e 0x101c07281b10202) (w 0x10540338613110a 0xf242b982590116 0x822033c0150012 0x240338219108e)) (q (w 0x19e18d86f1002a 0x19c2db819d0029 0x22c2df80388117 0x1b4383408b80ce) (w 0x16dc12c80eb0d4e 0x159c080801500ce 0x105410c8007080e 0x541e485730116))) (q (q (w 0xfc40d6800900ce 0x195c0c1864c80cf 0x19c378406d8efa 0x26c031801480cf) (w 0x844435894c80c7 0x1b3435585b70d96 0xfc40d6801500c6 0x542dd815280c7)) (q (w 0x954109408b80c6 0x1a9c22181970476 0x18c1aa85bb0116 0x5400485a107e2) (w 0x6380ce 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,15100207189),(2,220453289377796),(3,132506520821961),(4,2089172),(5,123709488275657),(7,9076667382909312073768),(8,2147663877),(9,522446697188737029),(10,140202632470568),(11,1013427578131185728),(12,42373645592921855777125304437670215686),(13,16980287575),(14,127008962437172),(16,7969925795479465107591),(17,1135039063399112893),(18,40878588658345834333469815890594422836),(19,563012080190791721),(20,8449478081103512387636),(21,959348643239854132),(22,10470006881),(23,8449577176790337634356),(24,9408852906269715611783),(25,17114341472),(26,8855139785649448198209),(27,704566),(28,12885925941),(29,3210111805282712813596),(31,574460400068223070638363279400),(32,1842020079907446816),(33,1031430430359216180),(34,8302034749398053003409),(35,574474001738252496559116836999),(36,110510717607976),(37,123155772473377),(38,77077581330123189646712872),(40,47831507533831),(42,29139809861637),(43,40135731363845),(44,2751643665),(47,21762140573662811898560516),(48,80274080735272),(49,77077286141694959965667425),(50,110510113611816),(51,1148541065181716533),(52,1031427681042202664),(53,110510113595432),(54,4624924244111936287772305592328233),(55,257521753346225520739598131221),(56,7084252354571519131708),(57,8449455563653923258420),(58,7379202085972762615848),(59,1024092),(60,64382863906313925882421381),(61,6375858196),(62,1148541614467752086),(63,4990022472863264538348701790502920),(64,1148550409552986176),(65,41875550215047132090691709942350225461),(66,8322211925),(68,74357129229057801099329671),(70,1906761929699564263976769983397892),(71,1040470),(73,609138438938087792938748141590),(74,8301998720046311596087),(75,463918595274473513),(76,8560118009300698333224),(77,17114734716),(78,9408681751889541693606),(79,16175079488),(80,139103657705574),(81,7859182271294428389428),(82,125905154768936),(83,12886081569),(84,631422266376505425375194177591),(85,62129319632937),(86,572010484829167648),(87,1031448024424554697),(88,463924093772029993),(89,72846304058972241673969799),(90,66497856856305024539598900),(94,968374534258720808),(95,527425930801901018091530985508),(96,22542136090629),(98,1008922871139590228),(99,4685801179857093708947682840977448),(100,8449437548705657290792),(101,631416523351591815068607111200),(102,1139528367697559616),(103,108306794856489),(104,25389360799403214108672004),(105,86321663205428),(106,62128246136873),(107,117107988783156),(109,56630687997993),(110,117108525670452),(111,117107988668468),(112,62129319895125),(113,8560118003803140194344),(115,106115288719400),(118,391851654649405462),(121,9408920467961311584448),(122,56631157776391),(124,123155771826209),(125,132506789158952),(126,3763572688033050697768),(127,2810228770419143407191427064331020716750307475),(128,9408807868623234850973),(129,85770296369205),(138,1015895),(140,68727262158877),(141,1080989267780247616),(145,53332153114677),(146,56630687973449),(147,74357498236005668642414632),(149,132503634845736),(151,139095066730549),(153,64874877435942),(158,35736074240020),(159,9408879915220948369448),(163,139101174472756),(165,95118829191208),(166,14295203927),(173,3691225096),(175,106114751782952),(176,77078282130749906077515828),(177,106114751537192),(179,563007134804385833),(182,132504104607784),(183,132506789388328),(185,128108608659496),(186,128108474212392),(187,125905692565544),(188,90718635196456),(189,132506789404712),(192,128108608430120),(194,70126147164355527891656745),(195,1026915284114505769),(196,4990047223805073543605530114949160),(200,106115287646248),(202,9076811516241478590662),(203,106115288719412),(204,531488533543034899),(205,100617059360808),(208,100616522227752),(209,127005875298344),(210,127004801294376),(211,1144038014773264510),(213,855785096552194183),(214,1499222),(217,1080992019110461481),(218,1035951623716372582),(219,101717106917416),(220,15101075568),(221,30240126844950),(222,8560118009300832780328),(223,959372835784204340),(224,1040457422299799716),(225,106115153920052),(226,6789194543930004275240),(229,1008912427859705952),(231,8892393618947298459688),(232,8560081975006121230376),(233,8560320698773867495464),(235,1148550411163795520),(236,8449581680390233628820),(237,1040457422299242536),(239,8523792439),(243,864776898751143964),(246,959370085729984564),(248,1085494519158644776),(253,986407079945412756),(254,609122116668419422371508092960),(255,9408884439714383716527),(257,9076626847213594787892),(260,131954817957985),(263,15101075582),(265,118209782145156),(268,1040453574143418569),(271,6789194542828612812839),(276,472950223541218124266982146088),(279,106115556941876),(282,15101247573),(284,846777896961876020),(285,12282388532),(286,12550823988),(287,12013690932),(288,9408870908021692596264),(291,8486511197878252994645),(292,1013428127953821748),(293,6912925769),(295,35062686146492527507054613),(297,70125113998062017532010536),(298,8449568153646620778548),(301,846777896962129972),(303,828760198978109492),(304,846777896961998900),(305,10000015415),(306,846774597487591476),(307,846777896022474804),(309,34088551759894),(311,3579091728801565245449),(314,40136872591401),(317,855785096552431766),(321,53330676514871),(325,139100905775156),(326,846777897297674292),(327,103915527053364),(328,1148524020133707828),(329,623979815286658157105034461236),(330,1761334),(331,139100905914420),(332,70126147029240944149037108),(333,1139516820879081524),(334,4624934147632914851794180778467380),(336,131948375449673),(338,5838708744),(342,16912384092),(343,7859141735599918260276),(344,47833655091229),(345,117107988676660),(346,8449437545957482864692),(349,968391031362986036),(351,117657878831238),(352,66498779337646440899985460),(353,1112492474402897972),(354,55616048501530842670792756),(357,1139527816062410804),(364,702644564997996597),(369,972894630654926900),(372,959370087072161844),(373,1148524020133584948),(375,70126147164364874680680500),(377,1139543212379906212),(379,8117540287063797243956),(381,12684599397),(382,574473397201542205999301558324),(386,106115557081140),(387,55617340012335922936791142),(389,66498890031621679220957318),(390,3689727155044968611844),(394,828752501322186803),(395,4990007617582904262690735348285575),(397,1761463),(400,9298167940976811319452),(417,1135012667737473111),(426,1026874047126208553),(467,64877494984723),(470,123709689569481),(508,51682885550102),(511,6510272582),(514,12819341489),(541,16175079550),(575,68010268667072701447536797),(605,76171182117838041390915780),(610,8523620439),(654,216057591799814),(669,30829563935210284148375556),(684,125351305322537),(686,4990022472863264538348701790576672),(690,8523669598),(692,8523276341),(693,57181517570121),(711,1024060),(712,57181517570118),(717,40135865663495),(726,3210017225841173512199),(729,69218862431779355872100477),(746,216055242866692),(748,68725181480989),(754,3099377301490935939078),(756,563013731605815325),(763,16980385856),(770,53332622778385),(775,970580657874800283588296359942),(784,9408924972109151125670),(788,8523358263),(798,8449599694788474675347),(831,10134659209),(834,8560329705973458854023),(835,3763527634444456624148),(845,14362787959),(867,6778429481),(912,8523538487),(915,8523620407),(917,47832447057940),(920,51682885394454),(921,47832917008437),(922,522468140149022740),(923,47834259308599),(930,1040449725718405270),(933,1040446),(942,968384434159108228),(952,140200551833772),(958,68725986730013),(964,76171182117838041390874820),(967,7932996253789706584092),(971,8389435452),(972,140202833051760),(976,125352111046724),(993,105563586043937),(995,9999482902),(1004,9224480046622218576019),(1009,972895731307806868),(1011,8523538497),(1014,7969930299079092404295),(1028,9076870067985173766183),(1029,8449622216635707891860),(1031,508963937397014545),(1032,950368930701697046),(1036,126457259827241),(1044,8892371100950437871782),(1065,8523358268),(1066,40134926139414),(1076,16913301621),(1079,68723839262749),(1082,16912384060),(1089,7583834153),(1090,9076798002144061571207),(1091,3691249684),(1096,8560262142083442728969),(1106,6980165702),(1108,30239321489415),(1114,62128917299273),(1120,1139528917520589001),(1124,1040481),(1137,69277554966592),(1141,6510313559),(1150,40134926139412),(1151,828762947890700311),(1157,508960090515644448),(1166,1031445275377049801),(1167,8449622216635707965641),(1170,9224480049372071608498),(1171,8389140533),(1176,53330676203540),(1181,9408884439714182586569),(1186,8449581680390569533588),(1187,9335178530960543547549),(1189,972894631594926228),(1192,9335137996365948010660),(1196,1040439),(1199,22542136016913),(1211,1139531116745236676),(1216,1139534415213011140),(1225,51682885427238),(1229,8523251547150365376678),(1233,9408924972660920205478),(1236,563013731605979196),(1238,131956831232073),(1239,121510330744989),(1240,2080855),(1243,62129387085897),(1246,563003285574426644),(1247,6509740052),(1250,1031442526463664276),(1256,8449599694789079015572),(1263,13355458647),(1266,33851730910282722201092100),(1268,47832446959624),(1279,1040471),(1283,5839003656),(1284,3763315956463528099844),(1291,5839003668),(1297,391853303446970388),(1298,1144053406526062688),(1301,463918595274367017),(1302,531488533543010323),(1306,47833655287849),(1318,69827377504309),(1322,47832446869511),(1330,1085497268072390852),(1342,5838905373),(1343,5838708756),(1345,40136536670225),(1356,1112516666678870180),(1363,8523669591),(1377,16106659881),(1379,16980516928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1054442802f06a9 0xf242b983f100c6 0x18e03380150012 0x6413a80c10619) (w 0x215445480cb01d2 0xf241eb85730aba 0xd54242805d0012 0xa540a2801507e2)) (q (w 0x1b24033801509ba 0x8fc24180fe8033 0xbc08082b30582 0xaec44284070eba) (w 0xf242b984150432 0x24031858b0032 0x197a00cc6f100ce 0xfbc22085c103ce))) (q (q (w 0x260408580b70186 0x5413a805d0606 0xc9403e80e50826 0x242b98019032a) (w 0xc9406787e280c7 0x65401880630566 0x241e484130ae6 0x2c36480150032)) (q (w 0x1bc200ac0090032 0x1c2a00cc01508ba 0xc600a844d116a 0x145c1f88075006d) (w 0x1bc4018834d0d6e 0xc2031c01508ba 0x6600c80630b7e 0xfc442a80ef006d)))) (q (q (q (w 0x117437881450032 0xc63648019802a 0x3ca031c1a31345 0x13c3a2837101f6) (w 0x2dc084810f01ca 0x11b4214839d07de 0x105422e844d08d6 0x118422f8379061e)) (q (w 0xb62033c009002a 0x1ac1be83e90616 0x1d141b68367008e 0xc3c20a83c90676) (w 0x19e0338030808f 0x1034080806d0e19 0xfbc05b810901ca 0x15cc2358429123a))) (q (q (w 0x230420a844d0792 0xde40338031061e 0x2400a846108be 0x1df4452878e80cf) (w 0x103419281010e1a 0xfbc05b810901ca 0xf242b9846b0852 0x230420a8019089a)) (q (w 0x117c1bc8031061e 0x66004801508c2 0x12fc02385bf0105 0x2401888c10032) (w 0x54230845f06f2 0x40c04d401980ce 0x10341b881010366 0x43c072804f0e8a))))) (q (q (q (q (w 0x24741f780b70212 0x11ac2368429073a 0x6422683c90ae6 0xde4018830f082a) (w 0x2400a846108be 0x1d7418b800c8033 0xf9c17180dd0642 0xaec460830f1296)) (q (w 0x51400c8031082a 0x117400483c90ae6 0x54230845f06f2 0x5600a845d0de2) (w 0x18a401b40198e1e 0x11e0b984968063 0x19e388842b0db5 0x31a026c1810099))) (q (q (w 0x4fc12180e70092 0xfe4448810a8093 0x11e240804680d7 0x864bb802106f1) (w 0x1b636f81230ded 0x1d636780070e01 0x1f6302844d00fd 0x1fe15084d90e15)) (q (w 0x183a041c0a10e0d 0x1a1c07b859b0a3a 0x1bc2045c5610466 0x18a42fb407f80fe) (w 0x26e01b870f0e1a 0x1c3a050c5c70d5d 0x9f2060c0370ad2 0x28437440c38336)))) (q (q (q (w 0x30400a86e48143 0x302063c9b10183 0x170401c40cb822a 0x1fe06580c700fe) (w 0x1f60aa83a100f9 0x158c00a81df0e1d 0x33e01b86e5018f 0x36638a80150dd1)) (q (w 0xd0a074c569006d 0x4bc26286f50b92 0x238a075c0cf00fe 0x22e28b808b02ae) (w 0x22c35389df00c5 0xfc4041817b0e2a 0x18c3cc86f480c7 0x33c09780eb0e2a))) (q (q (w 0x20a2031c07f0a2e 0x71c13a818b064a 0xbcc53281650606 0x20e02e84dd09ea) (w 0x18c26e807f0ab2 0x18e38686e50e06 0x18e031812f0e19 0x6b42b488c90d39)) (q (w 0x22c04f807e8117 0x22e4ff8063149a 0x27e35e80150d5d 0x1b9202dc05b00f9) (w 0x1f604580198032 0x3ae37080150ded 0x11440a2826f0219 0x75a077c0f107fe)))))) (q (q (q (q (q (w 0x1fc38780ef0b7a 0x2792045c07d0116 0x2a0c02982f50176 0x281c0a18a1700ae) (w 0x145c04582a701e2 0x14e03e806300fe 0x1f40298a350115 0x14c12580c080a7)) (q (w 0x15e05086e080a7 0x36402b80151449 0x76c31e800c80af 0x1b9c00a871280c7) (w 0x1204342806280fb 0x18c49d89ae80c7 0x7a2031c1810902 0x39c024809d03fe))) (q (q (w 0xda03fc1a30302 0xc400c408b822a 0x28608a86e4813b 0x2ee35585c70d85) (w 0x27a04dc09b0de1 0x2c36f405780ae 0x36600a86cf0dee 0x39e36080150d9d)) (q (w 0x3ce33080150ca5 0x70207dc8c90031 0x12603f804902ee 0x13203fc0090dbd) (w 0xe4351870f064a 0x3f438183ff0d92 0x232407d80cb00a6 0x17944e887a0809b)))) (q (q (q (w 0xe9c21483bf016e 0x1b24299872b0942 0x5141ff845111d6 0x8cc07b81bb0326) (w 0x48c262807f0aa2 0x1cc400940fd8abe 0xb5c09b40ff8aa2 0x17c28e80910c16)) (q (w 0x42419683a708da 0xffc228810d0022 0x157c07e80f1028a 0x14c02680fb098a) (w 0x22026c0cb124e 0x1ac437b869d0092 0x1b3a024c6ef0d86 0x3ee35580918b82))) (q (q (w 0xfbc3cb8303049d 0x1aa080c551016e 0x29c1dd8045089a 0x46c35981010212) (w 0x19340c080630882 0x83c35a86bd0d2a 0x3ec001807f0832 0x1c02024c5170092)) (q (w 0x1984220880b0202 0x1aca031c0b70832 0x106405b81011016 0x3fc07a805e80d7) (w 0x29c022844d074e 0x1ac084810b0282 0x3ec107864d0882 0x3c4263856114fa))))) (q (q (q (q (w 0x12437880e100fe 0x1164ff8a7d01e2 0x1a1a024c0f10b59 0x110403540a78a76) (w 0x131c03185c10c9a 0x17a031c0e100fe 0x27a403d8141074e 0x1b2202fc5610e56)) (q (w 0x29c02f86f100c6 0x1ccc09980130092 0x3c42a880450466 0x4e4ff856114fa) (w 0x6e4022c5bd0d79 0x72c35840498e16 0x33c4ff80130092 0x249c02680cb00a6))) (q (q (w 0x1c9c37840138196 0x1364ff80e88093 0x17e38085bd0df9 0x1fc02f80070e15) (w 0x14c36486c70006 0x17e02680c10026 0x18e38085c10d65 0x1ae32685c10cc1)) (q (w 0x424226813908fd 0x202c1df80b707f6 0xeb40358441123e 0x9c53e8063015e) (w 0x158426d816701e2 0x4c065800300fe 0x1b2402f804d0182 0x188c1d4402780a6)))) (q (q (q (w 0x11440a2846d0082 0x14c07880590de2 0x10601380c10026 0x61202cc00900d9) (w 0x1384240878900f2 0xb5c09a405f8626 0x1c0c088808701fa 0x17c2f5860d0bce)) (q (w 0x1540ac80050baa 0x11a432d864100a2 0x66423282a3074a 0x220c28c85590efa) (w 0x1bc401c858d10ea 0x1584065858b00a6 0x30401380590aa2 0x10426d8517009a))) (q (q (w 0x1602986c90026 0x4e002828b128d 0x106427084bb05f9 0x9e00284810626) (w 0x13c4a2881106d1 0x1941b64039816e 0xbc20a8175067a 0x992020c0050626)) (q (w 0x104364404d87ca 0x7b42cc89248083 0x1342cf4053847e 0x3e4178404d800a) (w 0x1c9c358405585a2 0xa8c00985c300aa 0x14f42a2804d028e 0x13d40e7816f12a2))))))) (q (q (q (q (q (q (w 0x3aa009c005014a 0x51c009809f0506 0x14f42a2804d0546 0x13d40b78951039e) (w 0x14052801b0b86 0xc600d80308027 0xbba026c00500a5 0x1204023804d024e)) (q (w 0x29425f89ad0aee 0x62026c0050792 0x14e386801b0062 0x113407280890389) (w 0x242c084816300c2 0x37c0a88647001a 0x99c079805b016e 0x6440f682cb0586))) (q (q (w 0x27c03e8057028e 0x4c026805312b2 0x294386801b0082 0x4e00280150792) (w 0x2f406482550055 0xae002823b036e 0x4e05080130115 0xc4c0ba8a990311)) (q (w 0x1a40db823b014a 0x23fc0844041800a 0x2712026c19b05e2 0x1c9c073405384c6) (w 0x257a029c01b00a6 0x374010863f0096 0xc4c0178415016e 0x1400589c51182)))) (q (q (q (w 0x2c31480ba8017 0x1c341eb805301b2 0x2b1a005c08b0026 0x1bc42a40218062) (w 0x51400284dd11fa 0x12140108709031e 0x5438680830116 0xd3410480130016)) (q (w 0x26c009800b09ba 0x284386801b002a 0x10641d682fc8017 0x141898175015e) (w 0x11c01184988027 0x294005858b02e6 0x20241354021800a 0x35c12f402381da))) (q (q (w 0x644051402f847e 0x6602480188063 0x28b2018c0050061 0x4452a80d1046e) (w 0x55c2f48931021a 0x12e00386c88093 0x27a413880b70629 0x2640de804f0316)) (q (w 0x158c052816f02da 0x14e002819101ee 0x3dc2b1854b0091 0xf5c00586b7000a) (w 0x2dc0aa872a8093 0x5d412982990c66 0xc40c8864f0626 0xab202ac005014a))))) (q (q (q (q (w 0x152c08c4057885e 0x16402a804880b3 0x1bc400c80ef0016 0x6e404e86b68033) (w 0x4c36540498032 0xb3c01d40558096 0x16e437803b8286 0x7a202fc00b07ae)) (q (w 0x1932031c12b0166 0x2dc06e872b023e 0x34031823d04ca 0x1dc2c782a303da) (w 0x76c0f8874b059a 0x294005824b0d6a 0x14c02f8045000a 0x64024870b00aa))) (q (q (w 0x92401886ae808b 0x87c0994049800a 0x97c182823102be 0x221c02780b704ce) (w 0x6442b1813b02b6 0x23c079809f000a 0x14052809d0092 0xee1eb803a8093)) (q (w 0xaa443a40538092 0x2c2a5858b00a6 0x156390804880a7 0xfc03081910c6d) (w 0x7940f781a503a2 0xc0c28182ef101e 0x840e9838503da 0x162c2408173008e)))) (q (q (q (w 0x1428b80a50016 0x1c242e086b48043 0x3ec26c80210496 0x4c024805300aa) (w 0xba009c019008a 0x12c5614019800a 0x3dc086805d0043 0x1414012402f8286)) (q (w 0x1426f86f70ae2 0x4c017809c804b 0x1c0408074805f 0x3bc01fc4850e16) (w 0x116067802f12b2 0x1c2435a85bf0e09 0x1c2c21d8024808f 0xfc51580470ac6))) (q (q (w 0x33c0178013008a 0x44046402592b2 0x51422889bf1152 0x4c01fc00501ee) (w 0xf5c00580cf00b2 0x1ad42e086ee808b 0x9c36440478e12 0x145c2c580470de2)) (q (w 0xbc022800b0156 0x9e009802512b2 0x24a022c4db136d 0xde428780230262) (w 0x15c424081d903f6 0x1bdc3778655083a 0x28ac1a6895907e2 0x2dc07b805d021a)))))) (q (q (q (q (q (w 0x9401380451446 0x1ada011c013019e 0xbc4ac8023041e 0x8c08e858c8047) (w 0x9c02e8a23021a 0x2c2a580cf01ee 0x8e35180138026 0x963608a7f0c9d)) (q (w 0x6f407184050355 0x9e00281a1036e 0x1abc14080e50279 0x23c37582410aea) (w 0x6400681a10ca6 0x37411d8255014a 0x6dc01580c9016e 0x15ac32c402f800a))) (q (q (w 0x2dc012802f14fe 0x68402080c901ba 0x64006801d0056 0x29411d81b704aa) (w 0x3401384bf000a 0x6dc034801904aa 0x66002823b014a 0x62009c013006d)) (q (w 0x1adc01180218042 0x960028023037e 0x1642015c02d0015 0x95400681ab0fda) (w 0x10c0cb82e3075a 0x19341898419015e 0x7432786590caa 0x4a017c0050476)))) (q (q (q (w 0xf342d9403793fe 0xbac08282bf00e6 0x1ac437b81970522 0x29fa005c0050016) (w 0x158407882a50072 0x106405783ad0626 0x1b0a005c3f10016 0xdc00586ab0122)) (q (w 0x94010802b005e 0x3bc005c0130046 0xefc09240218026 0x25c220830307da) (w 0x6fc06e86b50d62 0x196a012c005003a 0x28d40108025054a 0x64009800b00ba))) (q (q (w 0x1c382400b8046 0x2c26d84cb1032 0x14011801d0032 0x1422082f6800f) (w 0x4e00386d88017 0x1c00487270e1d 0x1412d40198d46 0x8e002825e8043)) (q (w 0x65a012c00504c1 0x1406e402b800a 0xde00280d6805f 0x8ea01cc00501bd) (w 0x141464041800a 0x116002828e8087 0xa4a023c0050609 0x1414b4049800a))))) (q (q (q (q (w 0x14e00282028097 0xa6a02ac00502c1 0x1414e405d800a 0x18600280d080bf) (w 0xaba031c00506a9 0x1411c4065800a 0x1b600282b480d7 0xba2037c0050589)) (q (w 0x141754073800a 0x76002801c80eb 0x6fa03bc0050385 0x140694079800a) (w 0x206002822e80f7 0x292014c0050051 0x140c84083800a 0x2260028178810f))) (q (q (w 0x52a046c005036d 0x140344091800a 0x24e00280c880d3 0x2f204bc00504c9) (w 0x14007409b800a 0x1600280b4801f 0x1b9200cc0190de1 0x1c00481a7012a)) (q (w 0x1b9a00cc019018e 0x6435140038006 0x9604080248033 0x69a04ac0090dd5) (w 0x66c0c4409d8012 0x25440258537013f 0x1c36d86dd02de 0x1a404680830082)))) (q (q (q (w 0x27c02540a18032 0x3940fe409f82de 0x1a415180410212 0x50c0468093016e) (w 0x642bd80a38032 0x254429b80a2814b 0x294373870d02de 0x28604180a1010a)) (q (w 0x66c0b780450069 0xb34027827b0132 0x39410682f1021e 0xa8c041810905ea) (w 0x23404980b700d2 0x28400980190286 0x1b403d800c806b 0x6404680930082))) (q (q (w 0x11c0cd81bc808b 0x1ab40b7804f82da 0x23404180070db6 0x1b601a801900d2) (w 0x3c35c809f0d75 0x1a404680830082 0x1aba03dc0350032 0x1ec2bd870d00ba)) (q (w 0xd40418019010a 0x114038407b80da 0xa8c2bd809b001e 0x1b401a801900d2) (w 0x234027407180f6 0x2405686bc809f 0x11403680070f86 0x1ac403886af004e)))))))) (q (q (q (q (q (q (w 0x20c034816f009e 0x1cd2013c0350032 0x9c37986e700ce 0x23404980b7000e) (w 0x1ec2aa858b0032 0x5a013c07100da 0x20c003816f009e 0x1c401a801900d2)) (q (w 0x1c40138003004e 0x7c114400380da 0x1c34026804a802f 0x24c05b80690546) (w 0x7e00c8143011a 0xa8c00e89a9048d 0xc052801900d2 0x4e009801f0aaa))) (q (q (w 0xa8c00388530139 0x4c052801900d2 0x9f400b82128027 0x234020819b00a6) (w 0x176435d40178af6 0x1ab432680170096 0x15ec04d800f008a 0x2340498083000e)) (q (w 0x4c00c80690546 0x1c02e80cc801f 0x3c00980830032 0x71433f8028802f) (w 0x1ab4023815f0336 0x24c0348083000e 0x4e0098019011a 0x1b9407089bd0ddd)))) (q (q (q (w 0x23404980b7003a 0x5c38680030032 0x3c11a8013001e 0xc6c00c40038026) (w 0x4e0d68018801f 0x6400e80db0e11 0x24003807f0006 0x7e134808a802f)) (q (w 0x252013c7e70025 0x3c0038027002e 0x1b5c0628564801f 0x9e00c801d000e) (w 0x426580770d69 0x6400e802701aa 0xe009800f0006 0x6400e8aa70369))) (q (q (w 0x4c001800707e2 0xc00b80128007 0x1ac0064003800e 0xe4006400780e6) (w 0x224011400f806e 0xbc01240138072 0x6600186fa802f 0x61a00ec9ff011d)) (q (w 0x4b4002809703e6 0x17a002c003005e 0x142a3800b0832 0xc040844102ba) (w 0x2e08a80ce800b 0x16a012c0090e1d 0x2c35184c30002 0x1f62000c0cf0032))))) (q (q (q (q (w 0x2005c00d00aa 0xb94061400d803e 0x7e2ba808d0082 0x1c3a005c00f0015) (w 0x15d40054027803a 0x3943e380488017 0x2c0d0828104fa 0x9c2ba801f00ca)) (q (w 0xb9c009800d0b16 0x234020849f0906 0x9400180010286 0x8a40214001803a) (w 0x9f401e87710122 0x19400581a10502 0x15d404680410026 0xc94310400b803e))) (q (q (w 0x11344c983f90316 0x22006c0f70152 0x4e06780270076 0xcc41a9834f0f41) (w 0x186413885310e6e 0x2e452a85d51412 0x53c09e810d0022 0x1a6c00080f70026)) (q (w 0x33c00d8869002a 0x1a8c00180270012 0x1c2400580088027 0x2e001801d0906) (w 0x8c114803d001d 0x243b880910042 0x68c183899b004e 0x10400082e70016)))) (q (q (q (w 0x1adc00e8013011a 0x1c2c01385bf0003 0x59405f806e8017 0x5c018802f0a8e) (w 0x6401684cf010e 0x4067801b0e1a 0x2e00e800b00fe 0x3e00a80ef0dc9)) (q (w 0x2c01380330001 0x41eb80088003 0x2c43814001804e 0x403184e50017) (w 0x3400540138006 0x5434d80630026 0x9c35180030002 0x182005c70b0de2))) (q (q (w 0x114450b8011074e 0x40ab805101e2 0x40a68062801b 0x17a400640118006) (w 0x18c2b0801b10d2 0x1adc00880030002 0x1b24378800b00ee 0x9c2de870a8017)) (q (w 0x2e00e807f0016 0x740008a3501d5 0x340778062801b 0x3600080030016) (w 0x9c006800f03ad 0x33a006c70b0016 0x3e0058001146a 0x3c00685c90d79)))))) (q (q (q (w 0x4600685bd003a 0x1ae400282b10cb9 0x4436d807d001e 0x400e800b001a) (w 0x2e4418000800b 0x4001806301d5 0x2c002400d803a 0x2e08a800c800b)) (q (w 0x2007c0050d6d 0x600686f1007e 0x2c00080590de1 0x1e432b40018d46) (w 0x1a006c0030d66 0x198403a800785f6 0x74020802b00f2 0x1fc002800d001e))) (q (q (w 0x162c4348057003a 0xac003400d8006 0x1bdc37686b100ea 0x2c03f8005001a) (w 0x7400180010082 0x3c2e080268003 0x9a000c3d70002 0x10012)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h33 h44 h53 h60 h64 h76 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u97 := (R u53 Z4093 53)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1159 85),Z2200,Z3559⟩,⟨Z293,Z1391,(R u121 Z2516 121),Z4038⟩,⟨Z558,Z1653,(R Z2802 u117 117),Z4147⟩,⟨Z927,(R u101 Z1935 101),(R u121 Z3138 121),Z927⟩⟩,⟨⟨(R u65 Z64 65),Z1219,(R u101 Z2310 101),Z3691⟩,⟨(R u1 Z408 1),Z1496,Z2604,Z4058⟩,⟨Z690,(R Z1761 u97 97),(R u128 Z2894 128),Z690⟩,⟨Z970,Z2029,Z3211,Z970⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1274 121),Z2368,(R u53 Z3912 53)⟩,⟨(R u12 Z470 12),Z1542,Z2648,Z4104⟩,⟨(R u15 (R u12 Z782 12) 15),Z1808,(R u121 Z2941 121),(R u15 (R u12 Z782 12) 15)⟩,⟨Z1005,(R u57 Z2067 57),(R u128 Z3300 128),Z1005⟩⟩,⟨⟨Z173,(R Z1337 u122 122),Z2425,Z3960⟩,⟨(R Z506 u76 76),Z1588,Z2676,Z4124⟩,⟨(R (R Z826 u76 76) u79 79),Z1855,(R u60 (R u57 Z3002 57) 60),(R (R Z826 u76 76) u79 79)⟩,⟨Z1041,Z2147,Z3328,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),Z2218,Z3602⟩,⟨Z332,Z1422,(R (R (R Z2563 u49 49) u54 54) u178 178),Z4042⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R Z1734 u33 33) u38 38),Z2839,Z4153⟩,⟨(R Z934 u81 81),(R u101 Z1939 101),(R Z3155 u117 117),(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),Z1226,Z2329,Z3756⟩,⟨(R u65 Z440 65),Z1516,(R (R (R Z2620 u49 49) u55 55) u179 179),Z4064⟩,⟨Z720,Z1774,(R u57 Z2917 57),Z720⟩,⟨Z981,(R (R Z2034 u38 38) u39 39),(R u128 Z3245 128),Z981⟩⟩,⟨⟨(R u65 Z129 65),Z1294,Z2374,Z3943⟩,⟨(R u12 Z474 12),Z1546,(R u60 Z2655 60),(R u53 Z4108 53)⟩,⟨(R u15 Z786 15),(R Z1814 u97 97),(R (R u121 Z2945 121) u122 122),(R u15 Z786 15)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u121 Z2093 121),(R u128 Z3310 128),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z180,Z1341,Z2450,Z4022⟩,⟨(R u12 Z515 12),Z1608,Z2683,Z4131⟩,⟨Z899,Z1866,(R u57 Z3012 57),Z899⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2166 u122 122),Z3417,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1200,Z2222,Z3632⟩,⟨Z360,(R (R Z1445 u76 76) u124 124),Z2583,Z4048⟩,⟨(R (R (R Z643 u5 5) u29 29) u45 45),Z1750,Z2850,Z4163⟩,⟨Z946,(R u101 Z1987 101),(R (R (R Z3181 u61 61) u64 64) u190 190),Z946⟩⟩,⟨⟨Z88,Z1235,Z2348,Z3868⟩,⟨(R u65 Z447 65),Z1530,Z2639,Z4070⟩,⟨(R u15 Z734 15),(R (R Z1788 u33 33) u39 39),(R u57 Z2928 57),(R u15 Z734 15)⟩,⟨(R Z986 u81 81),Z2044,Z3252,(R Z986 u81 81)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1311 u28 28) u154 154),(R u15 Z2389 15),Z3950⟩,⟨Z484,Z1560,Z2659,Z4114⟩,⟨(R u12 Z790 12),Z1825,(R u60 (R u57 Z2950 57) 60),(R u12 Z790 12)⟩,⟨Z1018,(R u121 Z2106 121),Z3317,Z1018⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z1365 u28 28) u155 155),(R u128 Z2464 128),Z4026⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2692,(R u53 Z4135 53)⟩,⟨(R (R Z908 u17 17) u22 22),Z1870,(R u121 Z3036 121),(R (R Z908 u17 17) u22 22)⟩,⟨(R u85 Z1107 85),Z2170,Z3495,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1206 u22 22) u23 23),Z2260,Z3644⟩,⟨Z403,(R u85 Z1482 85),(R Z2591 u122 122),Z4054⟩,⟨(R (R Z670 u69 69) u79 79),Z1755,(R (R (R (R Z2880 u54 54) u55 55) u64 64) u184 184),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R Z962 u17 17) u23 23),(R u101 Z1998 101),Z3193,(R (R Z962 u17 17) u23 23)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1256 u17 17) u29 29),Z2362,Z3906⟩,⟨(R u12 Z460 12),Z1537,Z2644,Z4075⟩,⟨Z777,Z1798,(R u121 Z2937 121),Z777⟩,⟨Z993,Z2054,(R u128 Z3293 128),Z993⟩⟩,⟨⟨(R u12 Z158 12),Z1326,Z2411,Z3954⟩,⟨Z502,Z1580,(R u60 Z2664 60),(R u53 Z4118 53)⟩,⟨Z817,(R (R Z1844 u44 44) u164 164),(R u57 Z2955 57),Z817⟩,⟨Z1037,Z2135,Z3322,Z1037⟩⟩,⟨⟨Z284,Z1384,(R u128 Z2477 128),Z4032⟩,⟨Z528,(R u128 Z1641 128),Z2792,Z4141⟩,⟨Z923,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3040 121),Z923⟩,⟨(R u85 Z1111 85),(R (R Z2192 u44 44) u171 171),Z3505,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1166 85),Z2211,Z3560⟩,⟨(R Z296 u69 69),Z1392,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4039⟩,⟨(R (R Z559 u76 76) u79 79),Z1712,(R Z2803 u117 117),(R u53 Z4148 53)⟩,⟨Z929,(R u101 Z1936 101),(R u121 Z3143 121),Z929⟩⟩,⟨⟨(R u65 Z65 65),Z1221,(R u101 Z2320 101),Z3696⟩,⟨(R u1 Z414 1),Z1500,(R (R (R Z2615 u49 49) u55 55) u179 179),(R u53 Z4059 53)⟩,⟨(R Z697 u142 142),(R Z1763 u97 97),(R u128 Z2900 128),(R Z697 u142 142)⟩,⟨Z971,Z2030,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),Z971⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1277 121),Z2370,Z3914⟩,⟨(R u12 Z471 12),Z1543,(R u60 Z2649 60),Z4105⟩,⟨(R u15 (R u12 Z783 12) 15),Z1810,(R u121 Z2942 121),(R u15 (R u12 Z783 12) 15)⟩,⟨Z1008,(R u57 Z2074 57),(R u128 Z3304 128),Z1008⟩⟩,⟨⟨Z174,(R Z1338 u122 122),Z2435,Z4017⟩,⟨(R Z509 u76 76),Z1592,Z2677,Z4126⟩,⟨(R (R Z828 u76 76) u79 79),Z1858,(R u60 (R u57 Z3003 57) 60),(R (R Z828 u76 76) u79 79)⟩,⟨(R u85 Z1060 85),Z2152,Z3351,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1180,Z2219,Z3608⟩,⟨(R (R Z350 u69 69) u79 79),Z1425,(R (R Z2565 u49 49) u178 178),Z4043⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1735 u33 33) u38 38),Z2840,(R u53 Z4154 53)⟩,⟨Z936,(R u101 Z1940 101),Z3158,Z936⟩⟩,⟨⟨(R u65 Z70 65),Z1228,Z2341,Z3823⟩,⟨(R u65 Z441 65),Z1519,Z2626,Z4067⟩,⟨Z721,Z1775,(R u57 Z2918 57),Z721⟩,⟨Z982,(R (R Z2035 u38 38) u39 39),(R u128 Z3246 128),Z982⟩⟩,⟨⟨(R u65 Z130 65),Z1305,Z2379,Z3945⟩,⟨(R u12 Z475 12),Z1550,(R u60 Z2656 60),Z4110⟩,⟨(R u15 Z787 15),(R Z1817 u97 97),(R u60 (R u57 Z2947 57) 60),(R u15 Z787 15)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z2096 121),(R u128 (R Z3312 u124 124) 128),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z183,(R (R Z1362 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4023⟩,⟨(R u12 Z516 12),Z1614,Z2685,Z4132⟩,⟨Z903,Z1867,(R u57 Z3013 57),Z903⟩,⟨(R u85 Z1103 85),(R Z2167 u122 122),Z3446,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1201,Z2250,Z3633⟩,⟨Z400,(R (R Z1446 u76 76) u124 124),Z2586,Z4049⟩,⟨Z651,Z1752,Z2851,Z4164⟩,⟨Z956,(R u101 Z1995 101),(R (R (R (R Z3182 u54 54) u61 61) u64 64) u190 190),Z956⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1239 57),Z2356,Z3896⟩,⟨(R u65 Z450 65),Z1532,Z2641,Z4071⟩,⟨(R u15 Z743 15),(R (R Z1791 u33 33) u39 39),(R (R (R u57 (R Z2929 u49 49) 57) u61 61) u185 185),(R u15 Z743 15)⟩,⟨Z989,Z2048,Z3257,Z989⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z1312 u28 28) u154 154),(R u15 Z2392 15),Z3951⟩,⟨Z491,(R u15 Z1563 15),(R u60 Z2661 60),Z4115⟩,⟨(R u12 Z794 12),Z1828,(R u57 Z2951 57),(R u12 Z794 12)⟩,⟨Z1023,(R u121 Z2109 121),Z3318,Z1023⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z1366 u28 28) u155 155),Z2472,Z4027⟩,⟨(R u12 Z520 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2695 u124 124),Z4137⟩,⟨Z920,(R u101 Z1889 101),(R u121 Z3037 121),Z920⟩,⟨(R u85 Z1108 85),Z2187,Z3498,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1213,(R (R Z2273 u76 76) u124 124),Z3647⟩,⟨Z404,(R u85 Z1488 85),(R Z2592 u122 122),Z4055⟩,⟨Z671,Z1757,(R (R (R (R Z2881 u54 54) u55 55) u64 64) u184 184),Z671⟩,⟨Z967,(R u101 Z2000 101),(R u128 Z3198 128),Z967⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1265 121),Z2365,Z3907⟩,⟨(R u12 Z462 12),Z1538,Z2645,Z4077⟩,⟨(R u15 (R u12 Z778 12) 15),Z1799,(R u121 Z2938 121),(R u15 (R u12 Z778 12) 15)⟩,⟨Z995,Z2055,(R u128 Z3294 128),Z995⟩⟩,⟨⟨(R u12 Z159 12),Z1328,Z2413,(R u53 Z3955 53)⟩,⟨Z503,Z1583,(R u60 Z2665 60),Z4120⟩,⟨Z818,Z1846,(R u57 Z2956 57),Z818⟩,⟨Z1038,(R (R Z2138 u44 44) u170 170),Z3323,Z1038⟩⟩,⟨⟨Z287,Z1388,(R u128 Z2478 128),Z4033⟩,⟨(R u15 Z531 15),(R u128 Z1645 128),Z2796,(R u53 Z4142 53)⟩,⟨Z924,(R u101 Z1932 101),(R u121 Z3041 121),Z924⟩,⟨(R u85 Z1112 85),(R (R Z2193 u44 44) u171 171),Z3506,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1168 85),Z2214,Z3598⟩,⟨(R Z298 u69 69),Z1393,Z2541,Z4040⟩,⟨(R (R Z560 u76 76) u79 79),Z1726,Z2837,Z4150⟩,⟨(R Z930 u81 81),(R u101 Z1937 101),(R u121 Z3144 121),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z67 65),Z1222,(R u101 Z2322 101),Z3699⟩,⟨(R u65 Z434 65),Z1512,(R (R (R Z2616 u49 49) u55 55) u179 179),Z4061⟩,⟨Z698,Z1765,Z2901,Z698⟩,⟨Z972,Z2031,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),Z972⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1280 121),Z2372,Z3916⟩,⟨(R u12 Z472 12),Z1544,Z2651,Z4106⟩,⟨(R u15 (R u12 Z784 12) 15),Z1811,(R u121 Z2943 121),(R u15 (R u12 Z784 12) 15)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z2080 57),(R u128 Z3305 128),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z177,(R Z1339 u122 122),Z2437,Z4018⟩,⟨Z512,Z1597,Z2679,(R u53 Z4127 53)⟩,⟨Z883,Z1859,(R u57 Z3010 57),Z883⟩,⟨(R u85 Z1062 85),Z2161,Z3373,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1182,Z2220,Z3610⟩,⟨(R (R Z352 u69 69) u79 79),Z1431,(R (R Z2567 u54 54) u178 178),(R u53 Z4044 53)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R Z1737 u33 33) u38 38),Z2841,(R u53 Z4158 53)⟩,⟨Z944,(R u101 Z1941 101),(R (R (R (R Z3179 u54 54) u61 61) u64 64) u190 190),Z944⟩⟩,⟨⟨(R u65 Z71 65),Z1230,Z2342,Z3854⟩,⟨(R u65 Z443 65),(R (R Z1525 u22 22) u29 29),Z2627,Z4068⟩,⟨Z723,Z1785,(R u57 Z2921 57),Z723⟩,⟨(R Z983 u81 81),Z2042,(R u128 Z3247 128),(R Z983 u81 81)⟩⟩,⟨⟨Z139,(R (R Z1309 u28 28) u154 154),Z2382,Z3946⟩,⟨Z478,Z1553,Z2657,Z4112⟩,⟨(R u12 Z788 12),Z1818,(R u60 (R u57 Z2948 57) 60),(R u12 Z788 12)⟩,⟨Z1016,(R u121 Z2100 121),(R u128 (R Z3315 u124 124) 128),Z1016⟩⟩,⟨⟨Z186,(R (R Z1363 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4024⟩,⟨(R u15 (R u12 Z517 12) 15),Z1620,Z2686,Z4133⟩,⟨(R (R Z904 u17 17) u22 22),Z1868,(R u57 Z3014 57),(R (R Z904 u17 17) u22 22)⟩,⟨(R u85 Z1104 85),(R Z2168 u122 122),Z3488,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1202,Z2251,Z3635⟩,⟨Z401,(R u85 Z1475 85),(R Z2588 u122 122),Z4050⟩,⟨(R (R Z666 u69 69) u79 79),Z1753,(R Z2856 u117 117),Z4167⟩,⟨(R (R Z957 u17 17) u23 23),(R u101 Z1996 101),(R (R (R Z3184 u54 54) u64 64) u190 190),(R (R Z957 u17 17) u23 23)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1245 57),Z2359,Z3900⟩,⟨Z455,Z1533,Z2642,Z4072⟩,⟨(R (R u15 Z748 15) u143 143),Z1796,(R u121 Z2935 121),(R (R u15 Z748 15) u143 143)⟩,⟨Z990,Z2049,Z3263,Z990⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1314 u28 28) u154 154),(R u15 Z2401 15),Z3952⟩,⟨Z492,(R u15 Z1572 15),(R u60 Z2662 60),Z4116⟩,⟨(R u12 Z795 12),(R (R Z1842 u44 44) u164 164),(R u57 Z2952 57),(R u12 Z795 12)⟩,⟨Z1029,(R Z2112 u97 97),Z3319,Z1029⟩⟩,⟨⟨(R Z193 u76 76),Z1372,Z2474,(R u53 Z4028 53)⟩,⟨(R u12 Z521 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2790,Z4139⟩,⟨Z921,(R u101 Z1891 101),(R u121 Z3038 121),Z921⟩,⟨(R u85 Z1109 85),Z2188,Z3500,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1215,(R (R Z2274 u76 76) u124 124),Z3651⟩,⟨Z405,(R u85 Z1490 85),(R Z2593 u122 122),Z4056⟩,⟨Z684,Z1758,(R (R (R Z2885 u54 54) u64 64) u184 184),Z684⟩,⟨Z968,Z2011,(R u128 Z3199 128),Z968⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1268 121),Z2366,Z3908⟩,⟨(R u12 Z463 12),Z1539,Z2646,Z4078⟩,⟨(R u15 Z780 15),Z1800,(R u121 Z2939 121),(R u15 Z780 15)⟩,⟨Z999,Z2056,(R u128 Z3298 128),Z999⟩⟩,⟨⟨(R u12 Z161 12),Z1331,Z2414,Z3957⟩,⟨Z504,Z1584,(R u60 Z2667 60),Z4122⟩,⟨Z819,Z1848,(R u60 (R u57 Z3000 57) 60),Z819⟩,⟨Z1039,(R (R Z2140 u44 44) u170 170),Z3325,Z1039⟩⟩,⟨⟨Z288,Z1389,Z2479,Z4034⟩,⟨Z532,(R u128 Z1650 128),Z2797,Z4144⟩,⟨Z925,(R u101 Z1933 101),(R u121 Z3132 121),Z925⟩,⟨(R u85 Z1157 85),(R (R Z2194 u44 44) u171 171),Z3547,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2217,Z3599⟩,⟨(R (R (R Z323 u5 5) u23 23) u39 39),Z1421,(R (R (R Z2562 u49 49) u54 54) u178 178),Z4041⟩,⟨(R u12 Z567 12),Z1732,Z2838,Z4152⟩,⟨(R Z932 u81 81),(R u101 Z1938 101),(R u121 Z3150 121),(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z68 65),Z1225,Z2325,Z3703⟩,⟨(R u65 Z437 65),Z1513,(R (R Z2618 u49 49) u179 179),Z4063⟩,⟨Z719,Z1773,Z2908,Z719⟩,⟨Z980,(R (R Z2033 u38 38) u39 39),(R (R (R Z3234 u61 61) u64 64) u191 191),Z980⟩⟩,⟨⟨(R u65 Z128 65),Z1288,Z2373,Z3917⟩,⟨(R u12 Z473 12),Z1545,(R u60 Z2652 60),Z4107⟩,⟨(R u15 Z785 15),(R Z1813 u97 97),(R u121 Z2944 121),(R u15 Z785 15)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2086 u33 33) u45 45),(R u128 Z3306 128),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z179,(R Z1340 u122 122),Z2439,Z4019⟩,⟨(R u15 (R u12 Z513 12) 15),Z1606,Z2680,Z4129⟩,⟨Z898,Z1865,(R u57 Z3011 57),Z898⟩,⟨(R u85 Z1066 85),(R Z2164 u122 122),Z3384,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,Z1199,Z2221,Z3613⟩,⟨Z353,(R (R Z1443 u76 76) u124 124),Z2574,Z4046⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1749,Z2849,(R u53 Z4160 53)⟩,⟨Z945,Z1957,(R (R (R (R Z3180 u54 54) u61 61) u64 64) u190 190),Z945⟩⟩,⟨⟨Z87,Z1232,Z2345,Z3866⟩,⟨(R u65 Z446 65),Z1527,Z2630,Z4069⟩,⟨(R u15 Z731 15),(R (R Z1787 u33 33) u39 39),(R u57 Z2922 57),(R u15 Z731 15)⟩,⟨(R Z985 u81 81),Z2043,Z3251,(R Z985 u81 81)⟩⟩,⟨⟨Z141,(R (R Z1310 u28 28) u154 154),Z2388,Z3949⟩,⟨Z479,(R u15 Z1559 15),(R u60 Z2658 60),Z4113⟩,⟨(R u12 Z789 12),Z1822,(R u60 (R u57 Z2949 57) 60),(R u12 Z789 12)⟩,⟨Z1017,(R u121 Z2102 121),(R u128 (R Z3316 u124 124) 128),Z1017⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z1364 u28 28) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4025⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2689,Z4134⟩,⟨(R (R Z906 u17 17) u22 22),Z1869,(R u57 Z3015 57),(R (R Z906 u17 17) u22 22)⟩,⟨(R u85 Z1106 85),(R Z2169 u122 122),Z3493,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1205 u22 22) u23 23),Z2254,Z3641⟩,⟨Z402,(R u85 Z1481 85),(R Z2589 u122 122),Z4053⟩,⟨(R (R Z668 u69 69) u79 79),Z1754,Z2859,(R (R Z668 u69 69) u79 79)⟩,⟨(R (R Z959 u17 17) u23 23),(R u101 Z1997 101),Z3192,(R (R Z959 u17 17) u23 23)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1251 57),Z2361,Z3903⟩,⟨Z459,Z1536,Z2643,(R u53 Z4073 53)⟩,⟨(R (R u15 Z749 15) u143 143),Z1797,(R u121 Z2936 121),(R (R u15 Z749 15) u143 143)⟩,⟨Z992,Z2052,(R u128 Z3292 128),Z992⟩⟩,⟨⟨(R u12 Z156 12),Z1325,Z2409,Z3953⟩,⟨Z495,(R (R Z1575 u23 23) u29 29),Z2663,Z4117⟩,⟨(R u12 Z796 12),(R (R Z1843 u44 44) u164 164),(R u57 Z2953 57),(R u12 Z796 12)⟩,⟨Z1036,Z2117,Z3321,Z1036⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),Z1375,Z2476,Z4030⟩,⟨(R u12 Z522 12),(R u128 Z1636 128),Z2791,Z4140⟩,⟨Z922,(R u101 Z1895 101),(R u121 Z3039 121),Z922⟩,⟨(R u85 Z1110 85),(R (R Z2191 u44 44) u171 171),Z3503,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1216,(R (R Z2275 u76 76) u124 124),Z3690⟩,⟨Z406,(R u85 Z1493 85),Z2594,Z4057⟩,⟨Z687,(R Z1760 u97 97),(R u128 Z2887 128),Z687⟩,⟨Z969,Z2028,(R Z3209 u122 122),Z969⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1271 121),Z2367,Z3909⟩,⟨Z469,Z1541,Z2647,Z4103⟩,⟨(R u15 Z781 15),Z1801,(R u121 Z2940 121),(R u15 Z781 15)⟩,⟨Z1001,Z2064,(R u128 Z3299 128),Z1001⟩⟩,⟨⟨Z164,(R Z1336 u122 122),Z2420,Z3959⟩,⟨Z505,Z1586,Z2674,Z4123⟩,⟨Z823,Z1853,(R u60 (R u57 Z3001 57) 60),Z823⟩,⟨Z1040,(R (R Z2141 u44 44) u170 170),Z3327,Z1040⟩⟩,⟨⟨Z291,Z1390,Z2483,Z4035⟩,⟨Z554,(R u128 Z1651 128),Z2798,Z4146⟩,⟨Z926,(R u101 Z1934 101),(R u121 Z3137 121),Z926⟩,⟨(R u85 Z1158 85),(R (R Z2195 u44 44) u171 171),Z3551,(R u85 Z1158 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
