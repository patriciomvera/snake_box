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
private def s2703233 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 531458844581478422) (lf 64878098825254) (lf 131956697071716)) (node (lf 3556941843) (lf 106115288670369) (lf 132507057856721) (lf 3556941843)) (node (lf 794657) (lf 15906513101) (lf 3162407) (lf 794657)) (node (lf 6789194545579406164104) (lf 123709622493385) (lf 100067638165556) (lf 6789194545579406164104))) (node (node (lf 7231862348606289805445) (lf 12819341499) (lf 7047258153) (lf 7231862348606289805445)) (node (lf 954848892909928580) (lf 125908377215173) (lf 1745077) (lf 954848892909928580)) (node (lf 55528894308389) (lf 62128917192721) (lf 3342673) (lf 55528894308389)) (node (lf 15906349229) (lf 123709890977949) (lf 125356540198966) (lf 15906349229))) (node (node (lf 2751537157) (lf 106115557073053) (lf 1080992019110461640) (lf 2751537157)) (node (lf 118209782145171) (lf 127008023060679) (lf 1153060608667254972) (lf 118209782145171)) (node (lf 30239321546759) (lf 8265082710607389065360) (lf 125353990062096) (lf 30239321546759)) (node (lf 62126769446929) (lf 8523604055) (lf 116561655005256) (lf 62126769446929))) (node (node (lf 112710479093893) (lf 140200686117047) (lf 132507192058031) (lf 112710479093893)) (node (lf 6936696433977169445004) (lf 468418346611146760) (lf 141304358904001) (lf 6936696433977169445004)) (node (lf 1035923583082487942) (lf 52232641372183) (lf 131951865233436) (lf 1035923583082487942)) (node (lf 3691421747) (lf 9445746397716005191840) (lf 139652204838996) (lf 3691421747)))) (node (node (node (lf 9798992004) (lf 855785096552431766) (lf 1071984270166769830) (lf 131956831289446)) (node (lf 5704491029) (lf 9445602264933595545760) (lf 9445818464107209818288) (lf 5704491029)) (node (lf 2214830097) (lf 14832738445) (lf 3244337) (lf 2214830097)) (node (lf 8560118009301034123400) (lf 14832853147) (lf 123157382692916) (lf 8560118009301034123400))) (node (node (lf 4764803079) (lf 1548349) (lf 7047028777) (lf 4764803079)) (node (lf 1237015) (lf 125908377182341) (lf 974935) (lf 1237015)) (node (lf 95119098552453) (lf 132505178595529) (lf 3318163) (lf 95119098552453)) (node (lf 12819243183) (lf 123709890928845) (lf 138550679928886) (lf 12819243183))) (node (node (lf 4899282953) (lf 139100905906333) (lf 139104396091597) (lf 4899282953)) (node (lf 1543675913) (lf 127008023044231) (lf 69826907979838) (lf 1543675913)) (node (lf 1324087979945549830) (lf 5839151123) (lf 139647641436176) (lf 1324087979945549830)) (node (lf 106114751783057) (lf 140202833862871) (lf 126457259802696) (lf 106114751783057))) (node (node (lf 7674566190327676371080) (lf 864796144299327662) (lf 140203773452463) (lf 7674566190327676371080)) (node (lf 8117414155484147122316) (lf 128106595147913) (lf 141304224555201) (lf 8117414155484147122316)) (node (lf 26940786663461) (lf 531472590289027094) (lf 100066832859176) (lf 26940786663461)) (node (lf 1482805) (lf 1876069) (lf 1753174) (lf 1482805)))) (node (node (node (lf 4630585349) (lf 104465886920854) (lf 7047274597) (lf 2064508)) (node (lf 46732801187861) (lf 1613893) (lf 974899) (lf 46732801187861)) (node (lf 6510092321) (lf 16040730831) (lf 3350935) (lf 6510092321)) (node (lf 1532079) (lf 68725987057749) (lf 131953475846196) (lf 1532079))) (node (node (lf 13355786375) (lf 68723570810909) (lf 128108608659625) (lf 13355786375)) (node (lf 450583) (lf 56630687899719) (lf 8523800631) (lf 450583)) (node (lf 125905424130181) (lf 132505178579145) (lf 3219847) (lf 125905424130181)) (node (lf 11745419407) (lf 139103322218653) (lf 117660629778496) (lf 11745419407))) (node (node (lf 110512261111941) (lf 4362592311) (lf 139104127590573) (lf 110512261111941)) (node (lf 2147647496) (lf 1646665) (lf 140754603065534) (lf 2147647496)) (node (lf 127005338443943) (lf 50583239802948) (lf 105563585773596) (lf 127005338443943)) (node (lf 132503030833321) (lf 1008928926708973774) (lf 139651399532616) (lf 132503030833321))) (node (node (lf 7674638256168252833928) (lf 35738221944865) (lf 1144045712428351662) (lf 7674638256168252833928)) (node (lf 6375858209) (lf 8560262142083443769480) (lf 3195139) (lf 6375858209)) (node (lf 57727112241161) (lf 122060287959238) (lf 117659019165736) (lf 57727112241161)) (node (lf 29140413874196) (lf 57181383196708) (lf 125359358771296) (lf 29140413874196)))) (node (node (node (lf 11074084997) (lf 106115288703145) (lf 7047274569) (lf 139654889193596)) (node (lf 99516339626117) (lf 1459221259681832964) (lf 2072789) (lf 99516339626117)) (node (lf 123708011454609) (lf 16040714383) (lf 3211591) (lf 123708011454609)) (node (lf 15906250925) (lf 1567305453124878364) (lf 109963377180726) (lf 15906250925))) (node (node (lf 13356032135) (lf 139100906021021) (lf 132506789388489) (lf 13356032135)) (node (lf 5838921751) (lf 1468220762355195910) (lf 2072701) (lf 5838921751)) (node (lf 1026915284316102788) (lf 132506252353737) (lf 109960827043856) (lf 1026915284316102788)) (node (lf 1450033) (lf 1826911) (lf 1572928) (lf 1450033))) (node (node (lf 900812293645844612) (lf 1432213955031851062) (lf 1135039063399170220) (lf 900812293645844612)) (node (lf 119857237680274) (lf 44535120453641) (lf 141304359002353) (lf 119857237680274)) (node (lf 100617059360903) (lf 14832804037) (lf 123155772080156) (lf 100617059360903)) (node (lf 132504104607913) (lf 53332622835744) (lf 126458065109076) (lf 132504104607913))) (node (node (lf 10403094675) (lf 141300197744829) (lf 62129386946608) (lf 10403094675)) (node (lf 270365) (lf 1794255) (lf 3326211) (lf 270365)) (node (lf 97318121808009) (lf 122060220711062) (lf 1376296) (lf 97318121808009)) (node (lf 279253416822489110) (lf 57731273252903) (lf 138553498501216) (lf 279253416822489110))))) (node (node (node (node (lf 1106053) (lf 105015777091751) (lf 131407143297191) (lf 138553766936676)) (node (lf 5704425491) (lf 141300197695665) (lf 132507057660081) (lf 5704425491)) (node (lf 4362346513) (lf 14832738501) (lf 3211559) (lf 4362346513)) (node (lf 8560118009301034123428) (lf 119311374647496) (lf 109963242962996) (lf 8560118009301034123428))) (node (node (lf 1105927) (lf 12685107355) (lf 57731139051561) (lf 1105927)) (node (lf 954862087519248530) (lf 117111478853765) (lf 138553767657652) (lf 954862087519248530)) (node (lf 55528088969221) (lf 1513271052884049936) (lf 3195219) (lf 55528088969221)) (node (lf 15906218125) (lf 139103053766869) (lf 126456051843126) (lf 15906218125))) (node (node (lf 4899020805) (lf 139101174472877) (lf 139104396091621) (lf 4899020805)) (node (lf 118209782145159) (lf 118210990497927) (lf 2089087) (lf 118209782145159)) (node (lf 56628540153895) (lf 8855378520966094717072) (lf 126453501706256) (lf 56628540153895)) (node (lf 1369155862660448272) (lf 123710025195735) (lf 117661166649416) (lf 1369155862660448272))) (node (node (lf 918820095555379332) (lf 140200686117039) (lf 140203907735759) (lf 918820095555379332)) (node (lf 8117288054694580748428) (lf 114912455614661) (lf 141304358772929) (lf 8117288054694580748428)) (node (lf 1035927981128999046) (lf 531476438915366982) (lf 138548935098396) (lf 1035927981128999046)) (node (lf 3557187603) (lf 9445746397716005126304) (lf 123159664394326) (lf 3557187603)))) (node (node (node (lf 1089541) (lf 104465954168998) (lf 127558852591782) (lf 138553901154406)) (node (lf 3556941829) (lf 9445602264933595480224) (lf 9445818464106941382832) (lf 3556941829)) (node (lf 6509830173) (lf 15906480269) (lf 3195187) (lf 6509830173)) (node (lf 8560118009301034107016) (lf 14967070875) (lf 125356405981236) (lf 8560118009301034107016))) (node (node (lf 4765048839) (lf 35738221977629) (lf 108807456308923179341512744) (lf 4765048839)) (node (lf 188435) (lf 954875284611965060) (lf 974903) (lf 188435)) (node (lf 125905692598437) (lf 132506252353743) (lf 3211625) (lf 125905692598437)) (node (lf 11879702671) (lf 123709890928797) (lf 139650191573046) (lf 11879702671))) (node (node (lf 79791760605864921497911300) (lf 7084401006900703232156) (lf 139104396091565) (lf 79791760605864921497911300)) (node (lf 2147663892) (lf 963883583378350214) (lf 141304358887615) (lf 2147663892)) (node (lf 1324114368224616454) (lf 1522263958689046546) (lf 92369446043676) (lf 1324114368224616454)) (node (lf 132504104607919) (lf 140202833862863) (lf 1638472) (lf 132504104607919))) (node (node (lf 7674638247921714299016) (lf 1581121) (lf 131407143362735) (lf 7674638247921714299016)) (node (lf 8117414157133615890572) (lf 8560262142083443769540) (lf 141303419248833) (lf 8117414157133615890572)) (node (lf 22542605918217) (lf 531476438915268630) (lf 105564391079976) (lf 22542605918217)) (node (lf 33538661720085) (lf 57731139018789) (lf 131955757547606) (lf 33538661720085)))) (node (node (node (lf 4630683653) (lf 106115288719541) (lf 57731273498697) (lf 2080894)) (node (lf 46732801122309) (lf 55531042054213) (lf 679987) (lf 46732801122309)) (node (lf 106113677893777) (lf 14966972615) (lf 3178821) (lf 106113677893777)) (node (lf 12483674284) (lf 53332555767837) (lf 138550545711156) (lf 12483674284))) (node (node (lf 10134610055) (lf 106115557187765) (lf 132506789404873) (lf 10134610055)) (node (lf 712727) (lf 47833655336967) (lf 7986798679) (lf 712727)) (node (lf 125906229502117) (lf 132506252353741) (lf 85771570872336) (lf 125906229502117)) (node (lf 16040452263) (lf 121510330736797) (lf 123158187999296) (lf 16040452263))) (node (node (lf 110512261177481) (lf 69823350956087) (lf 130307497500845) (lf 110512261177481)) (node (lf 120407060603027) (lf 44535120453701) (lf 140754602934462) (lf 120407060603027)) (node (lf 100616656707719) (lf 50583239802900) (lf 109961632350236) (lf 100616656707719)) (node (lf 106114751766673) (lf 1144036915530088654) (lf 117661971955796) (lf 106114751766673))) (node (node (lf 1204243) (lf 35738289143840) (lf 1974385) (lf 1204243)) (node (lf 6375858199) (lf 8560262142083443753096) (lf 3227907) (lf 6375858199)) (node (lf 468400752277372964) (lf 999917878962077846) (lf 123156577386536) (lf 468400752277372964)) (node (lf 32988905898004) (lf 57181383196708) (lf 126458870415456) (lf 32988905898004)))) (node (node (node (lf 13221568645) (lf 105565532897460) (lf 7047274537) (lf 13221568645)) (node (lf 117108525670533) (lf 117111747322053) (lf 2072757) (lf 117108525670533)) (node (lf 105563922071696) (lf 1712209) (lf 3227975) (lf 105563922071696)) (node (lf 11611185293) (lf 1567320846287667228) (lf 116560447045686) (lf 11611185293))) (node (node (lf 1122313) (lf 106115557138605) (lf 132506789388457) (lf 1122313)) (node (lf 47832446984211) (lf 1468229558448218118) (lf 1024092) (lf 47832446984211)) (node (lf 1026919682362613892) (lf 123709085524113) (lf 116557896908816) (lf 1026919682362613892)) (node (lf 35737416572945) (lf 69825498701911) (lf 131954281152576) (lf 35737416572945))) (node (node (lf 86321394720901) (lf 106115691405495) (lf 1135037413527748780) (lf 86321394720901)) (node (lf 119859250946194) (lf 57729259986953) (lf 141304359002337) (lf 119859250946194)) (node (lf 127005875364007) (lf 14295802005) (lf 125354795368476) (lf 127005875364007)) (node (lf 132503030800529) (lf 53332488618016) (lf 1736788) (lf 132503030800529))) (node (node (lf 10403111059) (lf 106115691389089) (lf 62129386946608) (lf 10403111059)) (node (lf 6509830173) (lf 14631420108) (lf 3350935) (lf 6509830173)) (node (lf 101716168319113) (lf 123709622509781) (lf 131952670539816) (lf 101716168319113)) (node (lf 531458844581576742) (lf 64878166204486) (lf 139653010145376) (lf 531458844581576742))))) (node (node (node (node (lf 1204357) (lf 105015777091735) (lf 130857454854342) (lf 139653278580836)) (node (lf 46732801122323) (lf 7121298999747529801888) (lf 9445818464107210014928) (lf 46732801122323)) (node (lf 6509830161) (lf 13758931085) (lf 3309863) (lf 6509830161)) (node (lf 8560081976655523119240) (lf 123159866671304) (lf 116560312827956) (lf 8560081976655523119240))) (node (node (lf 1543577607) (lf 12819325083) (lf 7584161865) (lf 1543577607)) (node (lf 954862087049461892) (lf 125907571875973) (lf 1040503) (lf 954862087049461892)) (node (lf 1315106069458231300) (lf 1513271053890756624) (lf 3195229) (lf 1315106069458231300)) (node (lf 8707709976289488437388) (lf 121510733455517) (lf 1490998) (lf 8707709976289488437388))) (node (node (lf 2751602697) (lf 139101174472861) (lf 132507057823949) (lf 2751602697)) (node (lf 100065692762246) (lf 127007083520135) (lf 8523792478) (lf 100065692762246)) (node (lf 56627600613383) (lf 5839167571) (lf 1179664) (lf 56627600613383)) (node (lf 106114751783081) (lf 140202833862875) (lf 123158724870216) (lf 106114751783081))) (node (node (lf 113261375774854) (lf 140200551866551) (lf 140203907735727) (lf 113261375774854)) (node (lf 8117414157133615939732) (lf 119311039013063) (lf 141304224686305) (lf 8117414157133615939732)) (node (lf 1035927981531652230) (lf 423386199232135190) (lf 139648446742556) (lf 1035927981531652230)) (node (lf 3691405331) (lf 9445746397715736690848) (lf 125358687682646) (lf 3691405331)))) (node (node (node (lf 1409359877) (lf 104465954168982) (lf 1071984270166769830) (lf 139653412798566)) (node (lf 5704425477) (lf 9445602264933327044768) (lf 9445818463007429755056) (lf 5704425477)) (node (lf 4362346513) (lf 8707854109071898083468) (lf 3309875) (lf 4362346513)) (node (lf 1433773) (lf 122060556427418) (lf 126455917625396) (lf 1433773))) (node (node (lf 9597689991) (lf 68723839311925) (lf 132506789404901) (lf 9597689991)) (node (lf 3691175955) (lf 1026937276964839556) (lf 8523800679) (lf 3691175955)) (node (lf 99517145063557) (lf 123709085573265) (lf 3252619) (lf 99517145063557)) (node (lf 16040468655) (lf 139103322218701) (lf 109964048269376) (lf 16040468655))) (node (node (lf 110512261111943) (lf 9298023808194401697964) (lf 132507057627309) (lf 110512261111943)) (node (lf 1476558856) (lf 1035941177416278150) (lf 140203773386943) (lf 1476558856)) (node (lf 1324114369164140550) (lf 1744981) (lf 98966515908636) (lf 1324114369164140550)) (node (lf 106114751766697) (lf 140202699612375) (lf 131954818023496) (lf 106114751766697))) (node (node (lf 7674638256168252850316) (lf 35738356260913) (lf 1080995317645164718) (lf 7674638256168252850316)) (node (lf 4228128791) (lf 7969930299079227113608) (lf 3162371) (lf 4228128791)) (node (lf 57727112241189) (lf 122610110881943) (lf 109962437656616) (lf 57727112241189)) (node (lf 32988906012708) (lf 6980149316) (lf 138552827412566) (lf 32988906012708)))) (node (node (node (lf 4630814725) (lf 101717107974313) (lf 57731273498665) (lf 138554572243056)) (node (lf 99516339626131) (lf 55531042021381) (lf 7919517746) (lf 99516339626131)) (node (lf 123705863938193) (lf 16040714439) (lf 3195205) (lf 123705863938193)) (node (lf 11879686309) (lf 68725987057693) (lf 139650057355316) (lf 11879686309))) (node (node (lf 11208417415) (lf 106115557187741) (lf 132506789404841) (lf 11208417415)) (node (lf 3691175943) (lf 56629748359175) (lf 7986798647) (lf 3691175943)) (node (lf 810742502202318980) (lf 123709085556881) (lf 100065222246416) (lf 810742502202318980)) (node (lf 16040583343) (lf 139103053652125) (lf 125357211287616) (lf 16040583343))) (node (node (lf 756683911430455428) (lf 8523358271) (lf 139104127393965) (lf 756683911430455428)) (node (lf 120409073885339) (lf 57729259987013) (lf 1153061708313116862) (lf 120409073885339)) (node (lf 127005875314855) (lf 46734747664404) (lf 116558702215196) (lf 127005875314855)) (node (lf 132504104607917) (lf 1843297) (lf 123159530176596) (lf 132504104607917))) (node (node (lf 1543675923) (lf 35738289045536) (lf 7584153680) (lf 1543675923)) (node (lf 423372451980951566) (lf 1695949) (lf 3252619) (lf 423372451980951566)) (node (lf 468396903785332744) (lf 122060287959190) (lf 125355600674856) (lf 468396903785332744)) (node (lf 846777897163456660) (lf 1062977070777794724) (lf 1835104) (lf 846777897163456660)))) (node (node (node (lf 11074117765) (lf 101717040857256) (lf 7584161893) (lf 11074117765)) (node (lf 117110136283269) (lf 125907840344261) (lf 1876181) (lf 117110136283269)) (node (lf 123156108116112) (lf 62128917192777) (lf 3342663) (lf 123156108116112)) (node (lf 15906218149) (lf 123709890978005) (lf 117659958689846) (lf 15906218149))) (node (node (lf 2751537159) (lf 106115557138589) (lf 128108474212521) (lf 2751537159)) (node (lf 5838921751) (lf 118211393167559) (lf 1024060) (lf 5838921751)) (node (lf 1026919682631049348) (lf 132505178546321) (lf 117657408552976) (lf 1026919682631049348)) (node (lf 62126769446953) (lf 6510338135) (lf 138551351017536) (lf 62126769446953))) (node (node (lf 95118293082253) (lf 140200686117051) (lf 140203907735783) (lf 95118293082253)) (node (lf 88521223397525) (lf 468414498119122952) (lf 141304359002305) (lf 88521223397525)) (node (lf 127005875298439) (lf 990910679573102740) (lf 126454307012636) (lf 127005875298439)) (node (lf 132504104607889) (lf 9445746397716005191888) (lf 131955623329876) (lf 132504104607889))) (node (node (lf 84672462880915) (lf 106115691323553) (lf 132507192107241) (lf 84672462880915)) (node (lf 270353) (lf 14027432133) (lf 3178761) (lf 270353)) (node (lf 128105521160357) (lf 119311441764553) (lf 138549740404776) (lf 128105521160357)) (node (lf 531458844581576726) (lf 64878166204454) (lf 126459138850916) (lf 531458844581576726))))) (node (node (node (node (lf 1204359) (lf 101717107859607) (lf 130857454854310) (lf 1884262)) (node (lf 3557007381) (lf 9445602264933595545776) (lf 9445818464107210014896) (lf 3557007381)) (node (lf 6510092321) (lf 15906611405) (lf 3326247) (lf 6510092321)) (node (lf 8560118005452542083208) (lf 14967087323) (lf 117659824472116) (lf 8560118005452542083208))) (node (node (lf 2617319431) (lf 104466222637210) (lf 7584161833) (lf 2617319431)) (node (lf 954862087519248516) (lf 125908377247941) (lf 974951) (lf 954862087519248516)) (node (lf 99517413531813) (lf 123709085573321) (lf 3342685) (lf 99517413531813)) (node (lf 11879702695) (lf 139103053766813) (lf 131953610063926) (lf 11879702695))) (node (node (lf 4899086345) (lf 103915996946589) (lf 132507057823917) (lf 4899086345)) (node (lf 117657878806662) (lf 127008023109831) (lf 8523792446) (lf 117657878806662)) (node (lf 56628540137479) (lf 5704933395) (lf 138548129792016) (lf 56628540137479)) (node (lf 132503030849705) (lf 123710025162959) (lf 125357748158536) (lf 132503030849705))) (node (node (lf 44531361898505) (lf 140200551833775) (lf 140203773452495) (lf 44531361898505)) (node (lf 8117414157133615939724) (lf 114912455614601) (lf 141304224686273) (lf 8117414157133615939724)) (node (lf 1384489) (lf 531476438915366934) (lf 98967321215016) (lf 1384489)) (node (lf 1378131176279400466) (lf 9445746396616225063072) (lf 126458199326806) (lf 1378131176279400466)))) (node (node (node (lf 2483101701) (lf 101167352037526) (lf 1908841) (lf 1966192)) (node (lf 5704687637) (lf 9445602263833815416992) (lf 974931) (lf 5704687637)) (node (lf 6509830161) (lf 14027448519) (lf 3211583) (lf 6509830161)) (node (lf 1532077) (lf 1810525) (lf 1474612) (lf 1532077))) (node (node (lf 10134560903) (lf 68723839311901) (lf 128108608659657) (lf 10134560903)) (node (lf 5838659603) (lf 1630279) (lf 8523800663) (lf 5838659603)) (node (lf 125906229469349) (lf 123709085556937) (lf 3187075) (lf 125906229469349)) (node (lf 12819226791) (lf 123709890863261) (lf 116561118134336) (lf 12819226791))) (node (node (lf 110510650499205) (lf 1564735) (lf 139104127590605) (lf 110510650499205)) (node (lf 2147663880) (lf 1035945575865442438) (lf 140754603065566) (lf 2147663880)) (node (lf 100617059377319) (lf 51132995510293) (lf 100066027552796) (lf 100617059377319)) (node (lf 97318390276241) (lf 140202699579599) (lf 138551887888456) (lf 97318390276241))) (node (node (lf 7674638256168252850312) (lf 35738356162593) (lf 1144046262788145326) (lf 7674638256168252850312)) (node (lf 6375612439) (lf 8560226109437932765320) (lf 3187075) (lf 6375612439)) (node (lf 26940786663433) (lf 122609976533143) (lf 116559507521576) (lf 26940786663433)) (node (lf 32988906012692) (lf 6980149284) (lf 139652339056726) (lf 32988906012692)))) (node (node (node (lf 10000343173) (lf 106115288719529) (lf 7584161895) (lf 139654083887216)) (node (lf 117108525670547) (lf 1459212463588810756) (lf 2072805) (lf 117108525670547)) (node (lf 123708011454621) (lf 16040845519) (lf 3342661) (lf 123708011454621)) (node (lf 12685025453) (lf 68725718556701) (lf 105565330604086) (lf 12685025453))) (node (node (lf 13355901063) (lf 139101174472891) (lf 128108608430249) (lf 13355901063)) (node (lf 5838659591) (lf 56630687883271) (lf 7986667575) (lf 5838659591)) (node (lf 1026919682631073957) (lf 132505178579089) (lf 105562780467216) (lf 1026919682631073957)) (node (lf 16040452239) (lf 9298154428528259072156) (lf 126456722931776) (lf 16040452239))) (node (node (lf 900799099506311300) (lf 8523341879) (lf 1080994217999302828) (lf 900799099506311300)) (node (lf 102265051635858) (lf 40136939708425) (lf 140203706269886) (lf 102265051635858)) (node (lf 127004935774343) (lf 50583239688212) (lf 117658213859356) (lf 127004935774343)) (node (lf 106114751733905) (lf 53332622934048) (lf 125358553464916) (lf 106114751733905))) (node (node (lf 10134659219) (lf 35738154827808) (lf 7584153648) (lf 10134659219)) (node (lf 1318945) (lf 1794253) (lf 3293443) (lf 1318945)) (node (lf 468400752277372936) (lf 118761685827734) (lf 126455112319016) (lf 468400752277372936)) (node (lf 1499191) (lf 1892455) (lf 131956428636256) (lf 1499191)))) (node (node (node (lf 13221601413) (lf 105565532881064) (lf 7047258185) (lf 13221601413)) (node (lf 810733704834072708) (lf 112713432342661) (lf 1876149) (lf 810733704834072708)) (node (lf 1351717) (lf 62127843385361) (lf 3244369) (lf 1351717)) (node (lf 12684992653) (lf 139103322218715) (lf 123157516910646) (lf 12684992653))) (node (node (lf 4899020807) (lf 139101174472885) (lf 132506789159081) (lf 4899020807)) (node (lf 47832446984199) (lf 127007486189767) (lf 8389361724) (lf 47832446984199)) (node (lf 1368103) (lf 132506252353681) (lf 123154966773776) (lf 1368103)) (node (lf 62125695639569) (lf 8523620447) (lf 139650862661696) (lf 62125695639569))) (node (node (lf 112710479126669) (lf 106115691372719) (lf 132507192058063) (lf 112710479126669)) (node (lf 103914654638235) (lf 468418346611163144) (lf 141304358904033) (lf 103914654638235)) (node (lf 819750800968704134) (lf 1761367) (lf 1277980) (lf 819750800968704134)) (node (lf 8855234388183685070992) (lf 8302034753247350751392) (lf 138552693194836) (lf 8855234388183685070992))) (node (node (lf 1220629) (lf 141300197744817) (lf 132507192107217) (lf 1220629)) (node (lf 532513) (lf 14832771277) (lf 3178789) (lf 532513)) (node (lf 128105521160329) (lf 123709622509769) (lf 139649252048936) (lf 128105521160329)) (node (lf 531454995955236886) (lf 531481937547149350) (lf 1867876) (lf 531454995955236886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x186e2d184170b4d 0x7d230ec08f0195 0x132230fc099025a 0xd9a310c4b104ae) (w 0x98c0c94623868a 0x10dc177425d84ba 0xdac24783648c4b 0x7ba1b5c3bd06cb)) (q (w 0xdc2247c1e1011e 0xc0c0744627879e 0x2e406540e9860a 0x37403c80d68c53) (w 0x3ac11180da80f3 0x124c1b340dd81c6 0x7840fe462b8922 0xd4a317c0bd0c5b))) (q (q (w 0x2f41b44631868a 0x18d61a28633896e 0xdaa31bc08703dd 0x80c0b2436b8166) (w 0x110c2eb4203835e 0x102a31cc5dd0bbe 0x18f6160863b82aa 0xdda31fc2c10815)) (q (w 0x7840f846418582 0x191620885f08c87 0x64a323c4a5098d 0x9742f04649839a) (w 0x3c00686428c97 0x193e14d835c8c9b 0x9d2328c1d9051d 0x110c2604653849e)))) (q (q (q (w 0x130424c86388cab 0x126c24c85848c73 0x196625284c88caf 0xd5232dc2c30011) (w 0x1124260465d868a 0xd72330c3b50cbf 0x198e14d83b3012e 0x64a332c14f0411)) (q (w 0xeb41ee466784ca 0x19ae24983548cd3 0x19b621b81570311 0xe32337c155041d) (w 0x74424640d381a6 0x7640c446718896 0x8c425f4673887e 0x4840f94675872a))) (q (q (w 0x19e60e082768cef 0x62a33dc49303dd 0x19f622c8199033a 0x64a0fdc1e103f5) (w 0x13e211cc2390492 0x4840b944f989f6 0xe4c048835282e7 0x19fe12d828889f7)) (q (w 0x1a062da82930b59 0x1212341c2290515 0x18ba0ccc48b0332 0x66422d462f896e) (w 0x8b413b4685890a 0x1a2605480ce8d0f 0x2345c0890a99 0xd4a279c4f509e6))))) (q (q (q (q (w 0x116a27ac1f10926 0x1a36243848b0602 0x33a347c42305b9 0x1243474691808a) (w 0x1a4e11684be8d1f 0x166234ac0a90195 0x64a34bc5a10526 0x23c321415182a2)) (q (w 0x1a6e11981928d33 0x154a34ec66b03e1 0x23c0f8469f8112 0x1a8e058861c8d43) (w 0x692345c08f0d15 0x42c2a846a580ba 0x13b400046a78222 0xe4c1a944ed89de))) (q (q (w 0x1aa613084d089df 0x7e2355c0b5019d 0x7fa0fcc2010922 0x124c0ff420183c2) (w 0x22c068449186d2 0x1abe02e806c8d5b 0x7ba154c2a906b9 0x932358c2310122)) (q (w 0x8c42a846b38446 0x1a6e11d869a8d6b 0x13261e082550991 0x8c435bc397097d) (w 0x1aee1cb86308d73 0xc0424346bd8122 0x72434d43018916 0x97235fc28d0512)))) (q (q (q (w 0x1b06144828f03a6 0x31a361c39706a5 0x77a362c0050006 0xa3414481ad032e) (w 0x1b1e1e3837083bf 0xdda364c3c306e1 0xf2426946cb8182 0x64a367c2610d9b)) (q (w 0x1452368c2350482 0xe410745158a62 0xedc1ee46d3806e 0x11be18a846e876f) (w 0x188236ac13f07f9 0x72c14646d78782 0xa3c12f86d08db3 0x1b4433f46db851a))) (q (q (w 0x1b6c0ea81cb0326 0x1b7619783e68cff 0xf1c1f246df875a 0x7540c946e18656) (w 0xa24147825b04be 0x1b9612d81928dc7 0xdd2373c2610415 0x640fa46e986f6)) (q (w 0x138c36746eb802e 0x1bbe02a82f08ddb 0x1bc6214841b0b91 0xf04379c4a90c45) (w 0x10e419c848a8deb 0x13e627c80008def 0x1a6a37cc3c906e5 0xc7c23d46fb8396)))))) (q (q (q (q (q (w 0x109c21086008dfb 0xa3412f869a8dff 0x12bc2644701851e 0x99e13386668993) (w 0xdd2333c2af06c5 0x99c10647038792 0x1c1e130820c8e0b 0x28600380030141)) (q (w 0x1c2612182370325 0x154a385c0910d85 0x1732386c5cf045e 0x1b8a387c429084e) (w 0xa3a371c7010df6 0x185237dc23b03aa 0x4e2380c5610d86 0x1c1a09cc01d0336))) (q (q (w 0x13433647078426 0x18e625c86388cdb 0x227bc4f70001 0x142c0f3400189e2) (w 0x79e28681e689e3 0x14021a5c5230695 0x14c429245018a5e 0x629880008a17)) (q (w 0xd2a278c53109e1 0x14b428d434b8a62 0x13de29484f68a1b 0xfba283c5110a0d) (w 0x94431745118242 0x148e1e582fa8a37 0x149621484210b8d 0x10e419c82a505e5)))) (q (q (q (w 0x148e1e285228a53 0x19b40c381950279 0x7ba0abc157086e 0x954139452d83c2) (w 0x95412885aa8a5f 0x164420e858a8a63 0x181420e86168cdb 0x168420e85a68e23)) (q (w 0x174420f86048e27 0x107421285c68e2b 0x168420f85988e2f 0x175c20f85c08e33) (w 0x180c20e86148e37 0x175c20e85dc8e3b 0x104420e86088e3f 0x160c20f858a8e43))) (q (q (w 0x1bf621286fc8e47 0x1c9622e8155080d 0x4840f647278876 0x7240e986e483db) (w 0xa32372c28f0512 0x4e4075472984be 0x2241ab413983ea 0x19ae33581ee8e57)) (q (w 0x64a396c1bd08ed 0x7f20e9c1d30392 0x2c4065472f8162 0x1cce0a183fc8e63) (w 0x7f239ac0950011 0x32a39bc0ad03ca 0x1a52055c0830156 0x124c0fe473981ee))))) (q (q (q (q (w 0x1cf625383fa8e77 0x9d239fc0b1019d 0x50c1ff474184a2 0x1d1615e86268e87) (w 0xb823a3c31d08f5 0x1d2602482e18526 0x134a3a5c14103fd 0x84c106474d89ba)) (q (w 0x12941df84c48e9f 0x1d4e02480ce8ea3 0x1d562a982c10ab9 0x18423abc3910975) (w 0x18423acc229097a 0x126c2ed875b8eae 0x974269475d8942 0x1d8624d86108ebf))) (q (q (w 0x1d8e1f682930b95 0xbea3b2c2c106e1 0x13e428b4767857a 0xdd2009c013052e) (w 0x1364267429786fa 0x1dae26c84d28ed3 0x13843b6c26109a5 0x1dc606080088edf)) (q (w 0x12ec3b047738186 0x1dde08083d68eeb 0x1de6020808d01a1 0x1dee11f823d0ac5) (w 0x122a279c4f30a11 0x139c2d3450988ba 0xfb23bec5a90b2e 0x1294262477f869e)))) (q (q (q (w 0x136426e85ba8f03 0x16fc27386168f07 0x138430c47838f06 0x1e0e3c186150b7a) (w 0x1dee109877b03e9 0x10123c2c45d09a9 0x117421987878582 0xffe25383fe8f13)) (q (w 0x3423c5c04905bd 0xf4355478d8092 0x1e4625085da8f1f 0xff23c9c37d0c81) (w 0x11742064795894e 0x3ce07980ca881b 0xfb23cbc4bb0c21 0x77430b47998526))) (q (q (w 0x2c40ff479b8a92 0x10cc22e84068f3b 0x1e860ad84068f3f 0x12ac39947a388c2) (w 0xb0c06183768f4b 0x1ea613384d28f4f 0x13423d5c4e10ebd 0x1eb627081d504ba)) (q (w 0x1eb4219845d0601 0x1d923d7c4e108ba 0x12d43a147b186fa 0x1d0e09f820e896b) (w 0x1ece0ea81cb0325 0x1ed605482af06f1 0x11b23dbc29f05e5 0x11b626984cf036a))))))) (q (q (q (q (q (q (w 0xdca3dcc02f05d9 0x1a123ddc2c30186 0x119426847bd88c6 0xbc615782f08f7f) (w 0x1f06058825103f9 0x10323e1c02b0571 0x1f1621f82c102aa 0x1c923e3c3cd06e1)) (q (w 0xdbc1654725886a 0xf921b7c0370626 0x12b426247c9864e 0x1f2e18982ce895b) (w 0xb323d6c45d0f59 0x111424647cd8062 0x15d420e857a8f9f 0x6cc20181608fa3))) (q (q (w 0x137426844038072 0x1f5618e83d88fa7 0x1bec3ebc25d0511 0x1f6e05e86f28fb3) (w 0x1f762b684190aed 0x144e27685130531 0x15ea3efc391097d 0xa4c39547e1884a)) (q (w 0x56e0ad86e68e57 0x74e08981d3051d 0x58237ac0b30de9 0x1f9610487e3834e) (w 0x1caa3f3c3390919 0xa4c1ab472b872e 0x1cd604c87348fd3 0x1fae1bf833907c9)))) (q (q (q (w 0x7f2328c2190ca1 0x12f23f6c1e10956 0x21c06547ef845a 0x12523f9c10b0fe3) (w 0xdfc1ee47f583c2 0xa8c1ae47f78672 0xcfc1f147f98136 0x1ff615f84048ff7)) (q (w 0x3723ffc45d099d 0xc9c1ef406180c2 0xf2c26a4801878e 0xb72402c4631007) (w 0x93c0fe42dd8852 0x7843e048078162 0xdd418983768f83 0x1cbe0f0872e9013))) (q (q (w 0xf8a258c4b104ae 0xdc1ba480b822e 0x8b4247480d86e2 0x204602380ce901f) (w 0xf7a409c0f90195 0x95c3234815865e 0x94407f8272902f 0x206e02280d09033)) (q (w 0xa841ae481d8112 0x11660d184588543 0x1f0240fc3c30719 0x17c03848218956) (w 0x2096194848a9047 0xdc231bc1e10c6d 0xce41794827859a 0xd8e1de83629053))))) (q (q (q (q (w 0x1952415c155030d 0x984104465589ca 0x66e0cd8134905b 0xbb2417c41907f5) (w 0xcac3de4831809e 0x38a3dec4df05ea 0x1922419c3af00be 0xd141b44649838a)) (q (w 0xc5401882ce906b 0x207a41bc2eb05e6 0xcbc17d481f873e 0x10943044327864e) (w 0x99c26848398832 0x12dc31581fc9077 0x20fe07c87f0907b 0xece1d983a505f5))) (q (q (w 0x12a4420c0b306cd 0x18fc3044843868a 0x1826207870f0836 0x93231fc4310c75) (w 0x5d20c8c18d0322 0x2cc066424d808a 0x211e04486ba908b 0x89c0a9807b018d)) (q (w 0x3fc29748498416 0x212e08080ca8a5f 0x1342426c0bd03fd 0x49c0c1484f88ba) (w 0x214e1dd84c490a3 0x342318c3910c61 0x97436c41098212 0x1b663ec86fb0d36)))) (q (q (q (w 0x18ec20383150595 0x1f6623188248df7 0x1c22412c1290315 0xe041f3485588ca) (w 0xabc1b548578672 0xffe20883fe90b3 0x7ea42dc4ab03fd 0xccc246485d8956)) (q (w 0x914330485f8892 0x1166185845890c3 0x2182431c4d9109d 0x10443ca486189ce) (w 0x20061bf88008f2b 0x18f2419c1151065 0x10441f7463d8862 0x1826213860890cb))) (q (q (w 0x55a371c2130dc5 0x108c3a441578006 0x1b6627086d88e93 0x20d2259c4b307f5) (w 0x12bc26248358952 0x28c00280a690cf 0x29e20a87a48147 0x55a257c4af10a5)) (q (w 0x10842fe4157809a 0x1bc43ee48538836 0x21a626d84ce8fbb 0x7fa3fdc4df0ff5) (w 0xcec1f3486b8286 0x21be27981c290db 0xbea438c0b90199 0xf72439c39f075a)))))) (q (q (q (q (q (w 0x52243ac3390702 0x2bc1b34877804e 0xeac08b83e686cf 0x21e627583390702) (w 0x7fa43dc4210afd 0x17ba05dc0bb03ca 0x17320f2c3bf077a 0x1c5e38b8601083e)) (q (w 0x21f625484ab0b39 0x41607d81050a65 0xf8a43fc3c906f1 0x1b9a440c333075e) (w 0x1b22441c21702aa 0xa8c41848858582 0x221e1e088669063 0xbea444c51d0575))) (q (q (w 0x33a445c335065a 0x223e059888d81fe 0x224627b85050295 0x224e2d084110b45) (w 0x101a3c3c42f0f0d 0x13f244ac1550862 0xdd2025c04b09da 0x4840f844fd8182)) (q (w 0x215642a87d2912f 0x22660c480190305 0x155244dc0f90d45 0x227e047889d810e) (w 0x32a1f9c1eb07e5 0x228e07f88a18166 0xa8c1ae801705d9 0x229e01882ca914b)))) (q (q (q (w 0x21c2454c42d080d 0xee43ed48ab8092 0x11c07e80d0915b 0x22c607e8730915f) (w 0x332459c0fd019d 0x4641f348b5811e 0x222627c8888916f 0x188245cc3490929)) (q (w 0x12444748bb8772 0x2e439d8632917b 0x22fe07f82748e77 0xd42460c10d04e9) (w 0x23c33548c3871e 0x209e4068826918b 0x210a463c4df0909 0xe4434948c98772))) (q (q (w 0x141627b85048d27 0x14ba465c16907f9 0x20c066452f845a 0xa541f848cd815e) (w 0xadc1ff41238246 0xfc27943f1828a 0xf7a0e1c1c30086 0x2e431143ff8676)) (q (w 0x188e255872e89e7 0x233e05780b709f1 0x1242468c2150419 0x234e05c8029004e) (w 0x3aa154c09b0551 0xcfc24448d5803e 0xf405b80cc91af 0xa4015817691b3))))) (q (q (q (q (w 0x134a46ec2bb11b7 0x9441a48df89b6 0x5160a282b702ee 0x79e27b81e70929) (w 0x20c04683450952 0x232c4324145828a 0xd140f344f78952 0xfbc0b583fc9197)) (q (w 0x7a40a288a291c3 0x6f430748e389ee 0x13e446d836891cb 0xaec1b448db919e) (w 0xd1446e83688577 0x4281814c91bb 0x237406480b702ee 0xd1425488db0a3a))) (q (q (w 0x236e3cc8083011a 0x13e428e80b30575 0x20c04683450952 0xaec01e888e8577) (w 0x79e05b81e68577 0xacc27c85210649 0xaec3a482930d1e 0x6ec2398083011a)) (q (w 0x12a40f341bb91b6 0x239446d41e7868a 0x6ee45188e30376 0x22220a2c4f70289) (w 0xda4067803d0092 0x4441a284a903ce 0x2340f481bb028a 0x223a0a2c8a30106)))) (q (q (q (w 0x5142bc41bb8052 0x2ec0b583ee828b 0xa5446980a71112 0x18cc1aa88710526) (w 0x222205dc4a9068a 0x5ae041808d0f32 0xf40fc826f02ed 0x29c0b5878f0282)) (q (w 0x2e41a286330176 0x5d2053c1450af2 0xebc17d4141829a 0x238446641458742) (w 0xfc40f484a91196 0x93c32341238246 0x1b9c1058613029b 0x26404a800902ba))) (q (q (w 0x1aec2af823d03ea 0x1844303811f0426 0x126c2dc83ef0b4a 0xda40158174812b) (w 0x5020bac0b7007a 0x41b485030192 0x2341a2817502d6 0x29c2dc40c98106)) (q (w 0x5d63bd85a882d7 0x126c0ba877f0975 0x224064807f023e 0x48c0b584a9012a) (w 0xd3c3ba4095814e 0x15e404a80bb07da 0x29e23a860e812b 0x17d205dc49f0bfd)))))))) (q (q (q (q (q (q (q (w 0x32618d80f707be 0x144a04ac0950175 0x11ea091c01105ae 0x78c24a416b8382) (w 0xda4066812302eb 0xe0c06480d08383 0x144c16880490f16 0xee41af80af06c2)) (q (w 0xd342c781c111b2 0xd4c1aa838f11b2 0x14442c740af868a 0x210c04a84a9015e) (w 0x326047858e815f 0x33204ac095015e 0x234020877901de 0x210a04ac843012a))) (q (q (w 0x15e404a80af877a 0x10cc19c82ea812b 0x110c21c848c8383 0x9be0ae840a83cf) (w 0xa5612d825f0325 0xfb42ff42bb841a 0x5062818140864b 0xd86216845d0809)) (q (w 0xf7e2a782450b2d 0xd521f8c2670421 0x1d842c7447b8a26 0x17d41d8855e89ef) (w 0x7960f285fa8763 0x1d3200ec01d0335 0x16842da819b84c2 0x1a3e22e88a88a27)))) (q (q (q (w 0x17fc30986070c1e 0x1d3623382fa8e93 0x1b8a04ac1670129 0x6e4142477589d6) (w 0x1de621b82ea850b 0x1dee27184e10bed 0x194611e81170ca1 0xa3c3bfc23b04b9)) (q (w 0x1a6c3eb478f851a 0x1e3e3c781c5039a 0xa2414781cd04b9 0x4ac22383f49153) (w 0x192414648cb8876 0x96c32448cd84ba 0x1ca246cc28f0512 0x236411b87090c92))) (q (q (w 0x1c1442481928e53 0xda615983689093 0x162a46dc08f0b21 0x2fc1b448dd811e) (w 0x238621f87e686d3 0x1e3a471c3a705f5 0x8643c7c4e3022e 0x8d412088cc91cb)) (q (w 0x85c11ac4e31152 0x2336059883e9153 0x15aa409c0b31025 0x239e2be85690336) (w 0x85c08b824511b1 0x23ae04788a291d3 0xa1c0e281cd1091 0xc54267484984c2))))) (q (q (q (q (w 0x23be0dc865291db 0x23c619c843f0915 0x121a23dc01508f5 0x23ce21a845d03a2) (w 0x23a247ac1550415 0x13ac32848e989d2 0x20c04684f88ca3 0x18fc237889491ef)) (q (w 0x23e619583e288df 0x60a33fc4eb0cfd 0x11da09ec899027a 0xf042624285850a) (w 0x5541fe860691f7 0x1e642ff48fd827e 0x2a447e820e91ff 0x2542bc84a90de6))) (q (q (w 0x24061f680ba8de7 0x240425d834f1145 0x163c3b0858f069f 0x157c3c785f49203) (w 0x13dc25d83970722 0x2542bc89010b72 0x1e3e44386130b1e 0x163c10c834f0b71)) (q (w 0xd3e3c780950af2 0x47c09783ef0bfd 0x163c1a787608f1f 0x183c1278284869f) (w 0x45c309867f098e 0xe442dc85f50dce 0x12ec2af8229045a 0xd3a142c70b097a)))) (q (q (q (w 0x204c2af4761811e 0x17d445185b911d2 0xa143088761077a 0x169404a857911fa) (w 0x12a41a7849503c2 0x7842d286f3068a 0xd3c1a284a9092a 0x1bce47585b8850b)) (q (w 0x7842d28285042e 0x15e42548345092a 0x1b4204ac34f012a 0x71646c86db038a) (w 0x1592142c4590041 0x141443b434f8112 0x1416453818888b3 0x101a3b0c2cf05dd))) (q (q (w 0x9c448481388c2 0x229e086881090ef 0x1bda0e2c1170389 0xfd246cc465038e) (w 0x1a32474c445053a 0x23f6368824108ca 0x5460c981511025 0x10f409882a507e9)) (q (w 0x4c41528285087b 0x69e0d38164850b 0x82a152c2171059 0xccc1f3427f84fe) (w 0x20b6198848c9027 0x18720e2c2170389 0x111c246490181fe 0x8d608b82349207)))))) (q (q (q (q (q (w 0x20aa482c12503e1 0xccc17d482b886e 0x11ec0f949078656 0x93c341447b8cd6) (w 0x112c14a82868d07 0x2122484c21703b2 0x2442b24849842e 0x238e1da88e29217)) (q (w 0x212a348c10f0d21 0x43c40d490d8166 0xab615682ee821f 0x18a240dc44b04b9) (w 0x93c144890f81ee 0x7840f7862f0452 0x117c24541ef811e 0x218c40d84868513))) (q (q (w 0x17c240dc7ad08ba 0xce422185730842 0x15ce207848b090e 0x15b237fc6ff0fa1) (w 0x19240c447d18e1e 0x21ee43d86049223 0x244e20784971036 0x244c48ac4970dfd)) (q (w 0x11a623487d2922f 0x1f4e2fb841d0be1 0x159a48cc49710a5 0x15da48dc591084e) (w 0x125c2ba49199232 0x206c24b8714923b 0x6b43d0491f881e 0x1e86219881a835b)))) (q (q (q (w 0x1c24121825d08d1 0x79e19c81e688d3 0x1ce639487390cc9 0x1802490c4970b41) (w 0x1bd448c8913092e 0x106c213842102ce 0x11842b94913812a 0x245c48c45738f66)) (q (w 0x163440d8594922f 0x16643d085a29037 0x125c30247a18b56 0x49609286989233) (w 0x1c42491c4970e25 0xfac32e4925892e 0x163a1f5c0950c86 0x12a41a287f58fea))) (q (q (w 0x66c10e81ee924f 0x12e42bf856711ce 0x1bd442183b91226 0x185c424871283df) (w 0x17443f381e491cf 0x7643d088491212 0x104420e892711ce 0x254207835f07d2)) (q (w 0x7960f786f51086 0x134a421c9250129 0x242631788e7849e 0x210c48484970cd9) (w 0x2462421c3b9012a 0x79449389211092 0x126c0f786f506be 0x15dc27d857283cb))))) (q (q (q (q (w 0x15b42b3854b0dfe 0x23c20f7c41107d2 0x16342c484fb88c2 0x13ec2d145738b06) (w 0x4f227dc7190b3e 0x13ea09ec217029e 0x4f420887db121a 0x243604a840f07d2)) (q (w 0x12a448684f30e25 0x25420783e9027a 0x13ec1f58572921b 0xeec04a841107d2) (w 0x16441f5871289f7 0x192409e890d09f6 0xd141f4841d03de 0x7be3458095081e))) (q (q (w 0x125c27dc13d0b41 0x15ce04a840f0fb6 0x15ca486c48f0b15 0xa5439c45738782) (w 0x19242b94739842e 0x90c38481ef123a 0x244c11f8245046e 0x103c40d866c83df)) (q (w 0x1c4a2b9c41107d2 0x4f42b9848f0f42 0xfa420889170c92 0x164209ec095081e) (w 0x16342c4841711b2 0x16542a6846909de 0x243424785670b06 0x1c2409e8095068a)))) (q (q (q (w 0x8dc11f82450d16 0x15ea2b3c2290486 0x15a420b883b08ca 0x17ea2b4c57f122e) (w 0x17442b281e709de 0x1a2c221848708ca 0x16ac234861a83cf 0x192427d81e70e72)) (q (w 0x1c2409e85670ad2 0x244c04a840f068a 0x1a2c11b82430452 0x7940f7823f048a) (w 0x796213860e827b 0x13a443383bb0be9 0x105c2fe41e7827a 0x137430941ef8c02))) (q (q (w 0x1c8a09ec1e7027a 0x125c2fe41e7892e 0x3dc06580a90cde 0x8de49082170e52) (w 0x8da1ddc4970e2d 0x107c214891d0832 0x79c0478927012a 0x8de09e82d1012a)) (q (w 0x5540d6846b0a09 0x18ec10b846f112a 0x249c207857b0efa 0x10a421288390e2e) (w 0xd7c11b84e7012a 0x130c09e82d10972 0x242430641ad8936 0x13cc1dc8843123e))))))) (q (q (q (q (q (q (w 0x1e0c20c81e70952 0x12e40d68095084a 0x183211bc13d05a2 0x110e48f89211092) (w 0x110c49188490c2d 0x247420c835f046e 0x12e40d68783083e 0x4f416884250852)) (q (w 0x1ce44904237812a 0x8a41218709091e 0x24740f3808f046e 0x12e40d68783083e) (w 0x4f416884250852 0xfaa09ec49b012a 0x4f42dc41ad811e 0x79e22588f2827b))) (q (q (w 0xe3211bc3290511 0x117c3fe428981aa 0x924232883a8653 0x10541f742498472) (w 0xf601e80ce87d7 0x2212125c2210495 0xf341bc444386fe 0x11a610a866e88bf)) (q (w 0x217a235c43911d1 0x109c39644ef89ca 0x13ee08b88a889e7 0x19fa194c4330651) (w 0x12dc1b44505822e 0xa16028828486d3 0x1cea124c4d90491 0xa0c13f4567896e)))) (q (q (q (w 0xa0e058890084ff 0x234a0b9c41502e5 0x10542884569896e 0x15ce27088fc882b) (w 0x15ca091c0290245 0xec1784245848a 0x15ce01d82ee85e3 0x15722bdc90b0b29)) (q (w 0x2442ad45898122 0x18ee1e282fa8c37 0x15b233fc0890ab9 0x132409e456d8a4a) (w 0x15d420885768e13 0x107c2ba472390a6 0x1f422b6c5250ada 0x2522bac70f0fc2))) (q (q (w 0x199c2024729922a 0x15e239cc3b90e5b 0xd1439641e583ca 0xee422e840f0952) (w 0x25439184d90ffe 0x1cb4264887a8e5b 0x1ca424b813d012a 0x218c0f382668e53)) (q (w 0x1ce43ff41e789b2 0xd1430984d908ba 0x1cb62548095081e 0x183239cc2af1069) (w 0x163239dc6050822 0x181a3bec58b0822 0x1e8604a87838822 0x1e842f883bd1081))))) (q (q (q (q (w 0x1e8639684a9068a 0x168a322c6450be5 0x6b604a8411035a 0x99c26983b91081) (w 0x1724338c3390ce2 0x12a41a2841f0822 0x13643948095081e 0x106433885c68fa3)) (q (w 0x12a41a287d10bfa 0x1cec26c8729081e 0x146c2d04671812a 0x1cb43be8671035a) (w 0x1c243d0813d012a 0x17220d6c49b092e 0x17f2338c41f0822 0x171e33885c70832))) (q (q (w 0x19b2129c2530c8d 0x4f4451808f0936 0x7ba09ec1ad012a 0x10742b041ad8e42) (w 0x6d423741ef8ab6 0x181c20b860e836b 0xd8e157836288df 0x19c62c884170b19)) (q (w 0x18fc15780b31069 0x4f624b813c8e13 0x17362e684170b91 0x122a390c2d907b1) (w 0x14442ad446188c2 0x1cb621085108e53 0x64a39dc38110d9 0x55437d41a98352)))) (q (q (q (w 0x6d60da88948df7 0x3c2b488b91121 0x78432181ff10e2 0x223bec0b9096e) (w 0xac1b24097812e 0x1e8625b80bf03fe 0xa8223ac42508e9 0x40a042a18702)) (q (w 0xf605b803c8283 0xbea3e8c8870c25 0x12642ed47e181a6 0x16ca40dc13d0ffb) (w 0x924330483b8f82 0xbd417b83d08493 0x2fe05f874a87a3 0x7b23a5c1e103d9))) (q (q (w 0x50c3ce41ed8452 0x210e20885fe9083 0xb2a424c1e110d5 0x2cc3f843138626) (w 0x1d0e3a1879490bf 0x219e0ec8219050d 0x2156121825d10a9 0x9a60c6818f04d1)) (q (w 0x1ffa435c5110bfd 0x20e42e6486d878a 0x20e603b809e8b9b 0x21ee1c0832f07b9) (w 0x332442c4710911 0x66413348a980fe 0x42e085855c9173 0x1e52469c0f9019d)))))) (q (q (q (q (q (w 0x8da1f5c3eb02d2 0x2a410642378866 0x10602088ce8f2b 0x16e246cc4c50c25) (w 0x183a26ec61309ba 0x20427c44f389e6 0x4fc10848e98116 0x16e40cd85a491e7)) (q (w 0x240621285d091fb 0x24262d384250b31 0x242e2db84110b69 0x158230bc9010c2d) (w 0x1742480c553084a 0x160a486c60d0832 0x16da489c58d0832 0x82a48ac5bb082e))) (q (q (w 0x16d2488c91104b6 0xbea48bc5bb083a 0xc417549198656 0xadc1b242f385e6) (w 0xd241b340b7816e 0xd9e08a83fe8693 0xb2a1ffc0b311a5 0x234e20284070072)) (q (w 0x24760aa82150415 0x211248fc0f90f19 0x1f142f448458092 0x184c303860f0b96) (w 0xdc23e2c5790b4a 0x213a490c3c906fe 0x2496130892389c2 0x10742e5863d0bfd)))) (q (q (q (w 0x18f630781e5084a 0x1d742fa4927924a 0xbac2c7837f1253 0xfb41f782910242) (w 0x12742ed492b8bd2 0x125c30887970722 0x17fc37685f5125b 0xb0444185791256)) (q (w 0x184c49380a70636 0xa2a441c5a50bd2 0x138c08c819b0eb2 0xc7c2fa85450792) (w 0x163a495c261063a 0xfbc090875d8eba 0x10bc2fa85790bfe 0x172c44186ed086e))) (q (q (w 0x11dc05381b91256 0x184c30389270c1e 0x163a1f7c5a50bd2 0x18443f78883893e) (w 0x10a42e54927892e 0x117439387870af2 0xa4c3c8463d8c7a 0x137c3ff472787da)) (q (w 0x184c1e486070f0f 0x1e3c10a81829257 0x1fbc24b86108f1f 0x554218878f0b1e) (w 0x24be08a83e28f1f 0xa1a498c92b09e5 0x13843d6815b0d36 0x181c13083ef0426))))) (q (q (q (q (w 0x18420adc5a50c26 0x1fbc04789338ffa 0x60249ac0ff0196 0x6e40aa812d042a) (w 0x183c27984770af2 0x181c067892b0076 0x15e44988928926f 0x181c38384690b72)) (q (w 0x21aa498c5e90c26 0xfba493c5b9124e 0x181c4938939924a 0x29a493c5a50c26) (w 0x212a49dc60f063a 0x1e3a49ec07f0152 0xfbc2dc84770372 0x15e40aa87250e92))) (q (q (w 0x18f405d858f124e 0x17a430986070bfe 0xdfc3bc40bb8b4a 0x176c14985cb0582) (w 0x29c308831b0932 0xa44303892b0fde 0x24e4309429387da 0x18921f7c6070b4a)) (q (w 0x172c2a282c100a6 0x29c18d831d0642 0x1fbc30881e70c1e 0xfbc2dc82930bea) (w 0x249c2bc83ed0522 0x2ec2d285e90c26 0x107c3e241e78c0e 0x2ee05d841d0842)))) (q (q (q (w 0x2407f89371251 0x16e405480c10186 0x79c2c7815b1262 0x2ee2f485a50176) (w 0x99a0adc41b0e79 0x15e444c860f03a2 0x5c420784170416 0x33c20083fb027e)) (q (w 0x16e407f80a9094e 0x241b882af0dda 0x1c0c1e484fd101a 0x12422c41718b4a) (w 0x32c067808d03cf 0x3fc05583790152 0xfec1fe82af056a 0x163a055c419094e))) (q (q (w 0x1bb42dc42938d36 0xdfc2ed85cb0156 0x16941e4817106f6 0xad404081e68157) (w 0xfec1fe80cb019e 0x12842e5858f0832 0x1e5c1c885db06fa 0x2a425388fd0c22)) (q (w 0x2ac2fa810106da 0x30406180090016 0x24d43ae41718b4a 0x5c405585f50152) (w 0x5c62f486130176 0x17fa0f3c92d0bfd 0x16940b8892d0e86 0x184c05d80ab0bea))))))))) (q (q (q (q (q (q (q (q (w 0xabc1bb41718bd2 0x79c253841107f6 0x12641c7879683cf 0x23c2af85db0552) (w 0x220c08080cb107e 0x30406180090152 0x8a43ef85da8553 0x126c0fa84a10c22)) (q (w 0x17fc432893d023e 0xa416b8012863b 0x20406783ed07f6 0xc742c780cb011e) (w 0x40415485ff0822 0x17d40b881e70152 0x17a42d284a70156 0x15e2055c0bb0c26))) (q (q (w 0x4842dc8171842e 0x2194250858f0fde 0x7ac080878c83cf 0x79c24e85fe83d7) (w 0x18443cb83910bb6 0x79e05d85a50156 0xb5c000834706a9 0xe6c04780d10086)) (q (w 0x59c0a485030a16 0x126c2c7821f0456 0x17fa115c26b0972 0xb4c1f682a9892e) (w 0xff411583db05a7 0x129c20c83fb056a 0x219404786388457 0xf5c0f5878d071e)))) (q (q (q (w 0xee42c785790faa 0x137447e8213042e 0x79c114822b0b72 0x2ec05585a50c26) (w 0x8ae28882a883d7 0x84c10b858f0af2 0xf6215ac5a50b72 0x24ec3b583b905a6)) (q (w 0x7ac15a8273049e 0x129c0f3841907f6 0x7ae05580bb0c26 0xd2c04584f10929) (w 0x43c03a88f70002 0x126c10f40758d22 0xc8c1ec83b90336 0x147c0a4816700ea))) (q (q (w 0x146428e850d0a0e 0xfec1fe802b0572 0x169430984a703ce 0x1d60f580ab0176) (w 0x11cc03a84110551 0x23ca03ac0bb03ce 0x16e406782610152 0x141c0a484f302de)) (q (w 0xff401582b90a3a 0x183c20b847707f6 0x184c25381eb00ea 0x1d608080bb0b4a) (w 0x10641fd82af10fd 0x17d41bf85cb094e 0x8540ad8578821f 0x5243f7858e8293))))) (q (q (q (q (w 0x17d408787028293 0x16e41578148821f 0xdec1b841498dda 0xf240a4837082b7) (w 0x1242bc416f8b4a 0x23c2c780cf042a 0x5bc1bf85cb0196 0xf240a4815b0bb6)) (q (w 0x1bb42dc80ff0152 0x237c30841498b4a 0xf2408782050292 0x169405580750bea) (w 0x1d605d86130bd2 0x1312055c7ef0b71 0x43e25280bb8772 0xdc20a4c08f0ff9))) (q (q (w 0x11d20b7c37f057a 0x157a0cdc545063e 0x13ac40541e7822e 0x32c10980c883d7) (w 0x2a412a80f10b72 0x191c3c083750193 0xd7415185ca840b 0x157c03f80490756)) (q (w 0x85641f80cb019e 0x163c10a80f10989 0x16e410b82130af2 0x2432384a504aa) (w 0x176c374880d0152 0xd72102c4fd040a 0x157c04d811711aa 0x8a4250858f0462)))) (q (q (q (w 0x187c24f81388137 0x1fc04781170b1e 0x176c1cb80cb0abe 0x3c412a85b90136) (w 0x8a405480c30012 0x1e042638375071e 0x184425284bd0f2e 0x5da04dc20509fa)) (q (w 0x4fc024842904da 0x1d3c10885790b72 0x3ca09cc24f11a2 0x5de04780f381e2) (w 0x187c2ff856d0e4d 0x30c0648009093e 0x5dc2c781390182 0x1e0411483970abe))) (q (q (w 0x17a432384bd0f2e 0x172c30880750b4a 0x26c1bd837f0bb6 0x26e2d285e900ea) (w 0x52426380f311b1 0x130c252849b0b1e 0x1d4087809b00ea 0x26c3a885f48137)) (q (w 0x19ec1a9407580ea 0x88c06f80d68193 0x1e4010410f80f6 0x240c781a3033a) (w 0x203422b82e305ce 0x43c260849706e2 0x4f42f4407980f6 0xf8403c83748273)))))) (q (q (q (q (q (w 0x4e440f83dd0672 0xb3203cc39f05ee 0x23c0684149901a 0x170c2c3804702ef) (w 0x1e8c0c942058a7a 0xdc440680c5059a 0x1304225848106ea 0xbe440f80d501be)) (q (w 0xe7c06983dd07c2 0x35409e820481ab 0xf8407b811b0936 0xe7c1ee833f00f2) (w 0xa1c103840681bf 0x96c241848108fe 0x43c06280d70982 0x209c1ba880d00f6))) (q (q (w 0x45c1ee82f9103e 0xb82102c39f07c2 0x17942e18047083e 0xcfc06f82050a7a) (w 0xe7c1ee831b092e 0x115a06fc079027a 0x13040c78207892e 0xdd403d810f01ae)) (q (w 0xd0c08a8139103e 0xbdc17c807901be 0x1e61cf83e107ba 0x115c19f82050235) (w 0x35c260818f092e 0xbdc1ba807b021e 0x207c1cf83dd07c2 0x45406a834281bf)))) (q (q (q (w 0xf8417b82f901be 0x204206ac39f07ba 0x14ec2e985c10166 0x1e432b40df8932) (w 0x174c42f8554840b 0x37c08a82050932 0x1e41cf83e101ee 0x19e42d740d581aa)) (q (w 0x126c466858481bf 0x45c06f42058aaa 0x8a429d80f7040a 0xf8408783750ba6) (w 0x126419c838d0bba 0xe7c1ee80d50676 0xdd42e940df80f2 0x155406b88cd00f6))) (q (q (w 0x45c0b585ae81af 0x130422b818f01ae 0x195c1c6871f01be 0x126429d85dd092e) (w 0x1e406a83390676 0xbdc1f083dd0636 0x1ed416f4079873e 0x85c33240d5819e)) (q (w 0x124c0f1847a81af 0x3fc07e853681bf 0x5ae12184c0821f 0xf143b641e38896) (w 0x4f40fb809a840b 0x12942f7409b8ffa 0x5be1e3816e842b 0x32c07e883f0a65))))) (q (q (q (q (w 0xdfc1e387c88447 0x95602288b28487 0x90e36f824305f5 0x1e2136c1e110b5) (w 0x95c31642738786 0x1d9c36382fa856b 0xae6274837f04e6 0xaf623382c70809)) (q (w 0x1352169c2310c6d 0xb5e26f83610626 0x36067800d0195 0x237a16fc4770c1d) (w 0x46403742e18792 0xd8401c868e85c7 0xb9e04a85b08073 0x1d1c23c831f0a7d))) (q (q (w 0x17520e7c1b9039e 0x21a2189c13d0932 0xebc40a431d8792 0xc861d486dc863f) (w 0xfea1a3c4250129 0x1ba21a5c3fd0f86 0xe741f043558792 0xf1c406436d8786)) (q (w 0xf6e1e1880c8737 0x22da03cc4db00f1 0x1a421f7c4eb067e 0xd437344018162) (w 0x222bc2130e0e 0x72436844598102 0x11d604088908393 0xfea23cc0870c85)))) (q (q (q (w 0x12406a447b855e 0x120616386c681ab 0x204a241c2310979 0xfc35544958752) (w 0x1316127862c894b 0x38226ec21711e9 0x7ca278c07700f6 0x36a0f9c0870462)) (q (w 0x141e07584f38712 0x33c078c0f106c9 0x3aa285c5690056 0xdd2071c0e30d66) (w 0x137c284450d8786 0x147e226882c8a33 0x14de222843b0919 0x18617b83af00c1))) (q (q (w 0x13420dbc1b700c9 0xc04f41df83be 0x3be0778658813f 0x15a624281cb08e1) (w 0x123230fc6d10515 0x72437245698ad2 0xcc43e741c98db6 0x5260a487c68c6f)) (q (w 0x16420dbc319036d 0xb2a18cc583084a 0x1532165c3610072 0x140c0a5454d908e) (w 0x13843ff459183fe 0xefe1df87768c73 0x18f623183cf0ed1 0x235a107c0c1041d))))))) (q (q (q (q (q (q (w 0x27a323c1dd09d6 0x13843c2409f800e 0x7c18282aa8caf 0xc160458458803f) (w 0x6a222cc02f0011 0x1f320d4c221032e 0x1966404837705d2 0x842326c64d0d59)) (q (w 0x10d40aa840906de 0x856254821486df 0x102608a83ab0e75 0x19962bf84290ba1) (w 0xb72264c4c90b79 0xb2413742dd8092 0x19e61af807484df 0x43c065467b83ee))) (q (q (w 0x1aae04a80748d23 0x30c356c49d0705 0x1ace0ae840b085e 0x14fa35ac6b50b79) (w 0x98410846c78206 0xe0c43f83848db7 0x102c21786b3093a 0x1ab2217c00902ba)) (q (w 0x155a356c2c9058a 0x174c2c385ed0d62 0x173c35885528b0f 0x1af42f546b18b82) (w 0x15862ee86150ac2 0x10be00486ad085d 0x1b4a00ec01d0619 0x1b6c004849f043e)))) (q (q (q (w 0x87e004803702ba 0xc362c9854d0b09 0x15840e7c425039d 0xc362c3830d0d62) (w 0x15362ee868b0e01 0x1c3434f80df0b05 0x15340e785c10b5a 0x3a41ee830d0926)) (q (w 0xfd40cb82fd0606 0x36c229812b030a 0x99c13284cd0996 0x127405284970422) (w 0x87c2188895054a 0xb241628031006e 0x574011849f07d2 0xc6217800905f6))) (q (q (w 0x5aa06dc0870211 0x124c1b440df88aa 0x42619f892e81d3 0x2e42b383f903f1) (w 0x52e0a581fe82d7 0x35a03cc3c500f1 0xea443d40d784be 0x7e6253882e839f)) (q (w 0x2fa10fc4390c6d 0x1403040bf896e 0xa9601c82d680c3 0x19216bc0471165) (w 0x1a603880690356 0x6ae2e784190c15 0xbf630584110c05 0x2142186c3970975))))) (q (q (q (q (w 0x247412d82950c92 0xce428c436982aa 0x166420c85a2872f 0x15f42138614885f) (w 0x7bc04486c288a7 0x1b5c388445591ca 0x6b41b4871308aa 0xd1409e849f0e3a)) (q (w 0xda610c8095081e 0x2222ac4170c15 0x71403b827f1132 0x1df438981550cde) (w 0x6b433683f702ae 0x9fe03f8167081e 0xcbc467873905dd 0x10f414c867d0a2e))) (q (q (w 0x103c09e800b00a2 0xfa414882d1012a 0x33409188348017 0x1cc05981238cba) (w 0x1fc32e800b014a 0xd34051827f07d2 0x1692005c09506d2 0xd1425480738fea)) (q (w 0x2e1b4800b042e 0xd14254836900e5 0x9fe0478592814b 0x6d60aa81b50415) (w 0x23740da808f0ce1 0x1a2c46d84fb083a 0x5d4091443d842e 0xfa41a284a90166)))) (q (q (q (w 0x6d2091c0950ce2 0x48c10b81550dce 0x2541b480a5087a 0x71413c80e48247) (w 0x2403d820b022e 0x55c337815503de 0x48c38e81ad0d76 0x10f41a9838f042e)) (q (w 0x4f41b4800b014a 0xa52072c345012a 0x6b441584dd0252 0x85c0728051050a) (w 0x2c04a813d014a 0x190c0b6877c8017 0x12a404781e103fe 0x792052c0b9012a))) (q (q (w 0x15aa005c0950016 0x246a072c5bb084e 0x4f422987ef093e 0x2c04a80e50dfe) (w 0x48e22a861481cb 0x1bca0abc13d0c21 0x11a4389416d8016 0x5d60d680a90172)) (q (w 0x434312833b0a89 0xa4406680cb0076 0xabc0d689170cba 0x5b43368175106a) (w 0x6d6005809501ca 0x23404181bb1111 0xfdc0ba8835036a 0x25448b81ad0cda)))))) (q (q (q (q (q (w 0x5b400580e505a2 0x1692005c16d1106 0x60a072c58f0d32 0xa620b6c1d9042e) (w 0x23c072865d002a 0x10ac29585150b1e 0xfa4005847302ce 0x127c1fb82d1012a)) (q (w 0x7423540158e12 0x754481401d888a 0x5d61e088d881cb 0x6b62ca870b0ac9) (w 0x231a0dac57b06a5 0xe3c1d781b508ba 0xbec14e8445003a 0x103c1a2849f0652))) (q (q (w 0x540058339012a 0x137c4364015910e 0x221c00a8613036b 0x14c40b540158016) (w 0xe8445681ea8377 0x1b0a0f2c00b0672 0x16fc0f28565069e 0x18641a280950376)) (q (w 0x1bd430685ab027a 0x9440b541bb802a 0x540b5c607012a 0x7be1d081ea83cb) (w 0x211c0f285b90abe 0x6ec1e2800b0672 0x94624f827e83cb 0xd4c1c7890f07c5)))) (q (q (q (w 0xd1409e81e504a2 0xf1400584df0672 0xf8a0ddc5a50376 0x79613a80f71186) (w 0x7942db841b0ad5 0x7440ca83f50522 0x99c22387e70372 0x12a40ba860c83cb)) (q (w 0x134c12781e484a3 0x1f4426f8205078a 0x25420783450376 0x6ee00a800b0672) (w 0x165a0f2c6d70b51 0x18d42c082758fde 0x7640bc82ef055e 0x4bc14e8095081e))) (q (q (w 0x137c309417988d6 0x1f6417d42798016 0x103c10f81bb0c26 0x9fe13c800b012a) (w 0xf2c086865309a9 0x5ac17d853508c6 0x6ec00a86130b72 0x93c460410d8016)) (q (w 0x76c0bc810c82d7 0xce413f81b903b2 0x15e413c81570016 0x106c303410d910e) (w 0x5404a810d02f3 0x1ea407285b6821b 0x9e623582fa81cb 0x1ea40cc813308c6))))) (q (q (q (q (w 0x232407287ef0b1a 0x254207860d09be 0x6ec00a800b0672 0x9e200ac10d02ae) (w 0x6643f38463032a 0x103c3d48339088e 0x1fbc24f859481cb 0x6b20cac5bf0267)) (q (w 0x4cc2df849f038a 0x4342bf8157068a 0x5604a80150836 0x2c00a88c901c9) (w 0x5604a810d0376 0x5426f84eb0329 0x12a447d81570016 0x4f43de8250802b))) (q (q (w 0x2c00a8095081e 0xee43ed889281cb 0x211c2ae81eb038a 0x13ac09e82fd0672) (w 0x5404a87230016 0x1c8c0ec848d060e 0x25420784eb002a 0x1b0a086c00b0672)) (q (w 0xf140f7855d0cfe 0xbec22d818d08e2 0xbf41a280e5021a 0xce4207848d027a) (w 0x25439181d911e2 0x39600584eb002a 0x5409e884705f9 0x1a0c0fe410d812a)))) (q (q (q (w 0x162c05c81e1091e 0x45c0e286511126 0x394208810d0ab6 0x2c25484eb03b2) (w 0x39600a80950e46 0x197406682910ae5 0x20d41578095081e 0xa44218888821b)) (q (w 0x23404180ff019e 0xce41688835021a 0x54072890b0016 0x146200ac0b3012a) (w 0x23243ff40298f5a 0x184c00a800b09be 0x241c0cc400b910e 0x137c207845d036a))) (q (q (w 0x62c10184d2802b 0xbec00d83c5030a 0xcac19982ab0006 0x111c465812b091a) (w 0x543ee85c703a2 0x244a00ac4df081e 0x9dc116801b893e 0x76c2db85430206)) (q (w 0xccc29b81b903b2 0x1f742e3860b05f6 0xdbc152856c8107 0x127c2c140e588ba) (w 0x14e40818277045a 0x6e40ec81db0b5a 0x173c17d83330a6e 0x1f742e380830832)))))))) (q (q (q (q (q (q (q (w 0x99c1e583c501ca 0x137c09e835f0f52 0xd3404a800b002a 0x2543ed842e8107) (w 0x1f6c38c40e58016 0xee41e580e50596 0x20c04a800b06be 0x39426f84ce81cb)) (q (w 0x154c20c855c8207 0x146c38585bc821b 0xd1409e8095021a 0x6561d082888267) (w 0x171c0ca81330035 0x118c17d8083085e 0x64c12e80e50f0e 0xd3400a810308ca))) (q (q (w 0xf7200dc0950016 0x6c26941038706 0x40a00dc0e509be 0x6c26f833306be) (w 0x4ce005834d01ca 0x4bc48980910c85 0xc0c08683f5023e 0x6c2228133075e)) (q (w 0x1e1c3ee85c7085e 0x254207808301ca 0xc018401b8016 0xbd431f86fb000e) (w 0x109430a403185ee 0x29418c40838b9e 0xc448483f7093e 0x103c2ba87170b9a)))) (q (q (q (w 0x254005801b06be 0x29624f83188063 0x18fa072c7170d72 0x2422097c4a90cce) (w 0x1c5c2e6812f0fb6 0x2c00d83450aea 0x4541a1412f812a 0x84426583e10206)) (q (w 0xc5417d83830742 0x55444a86fb006e 0xabc31a40378c7e 0x39448080371212) (w 0xc409783b90106 0x103c2ba87170b9a 0x6c1af834d027a 0x292081c0950016))) (q (q (w 0x4fc426871703c2 0xdc48481030816 0x4bc1dc80e51202 0x1c5c2e680830062) (w 0x12a41af801b0aea 0x254207813d069a 0x23ec30b401b8016 0x1692018c0950952)) (q (w 0x59c3be40378e12 0x140c05e814a8107 0x20c04980850002 0xfdc254803703c2) (w 0x1652000c1670046 0x12a424f800111f6 0x221c33240018036 0x6c00580950002))))) (q (q (q (q (w 0x447d87148003 0x6c00580950952 0x6c0ba85d08003 0x1692011c4a90016) (w 0x103c1af85790df6 0x16e201bc0950852 0x3dc1c783e109d6 0xb541dc80cf06a2)) (q (w 0x2e412987db05b6 0x2541a280370c66 0xe0c000801b0062 0x8c1af800b069a) (w 0x2432000c01b0c26 0x2c00d800111f6 0x15b2000c4a9012a 0x175a00dc71703b2))) (q (q (w 0xc62f28023827a 0xde10982950415 0x20e2d780010b61 0x1762042c3c91019) (w 0x24e2f3813d0932 0x2092052c3ab0ff1 0x4c40c540e580a2 0x4561b183608207)) (q (w 0x1422097c26103bd 0x554488413189c2 0x32c02080d08267 0x68c185845a8083) (w 0x656158836a82eb 0xd920d1c4df10e9 0x1443db41ad8166 0x716214878a8377)))) (q (q (q (w 0x40a0efc4e30409 0x724097410380a2 0x18ea097c4e3046a 0xbe423641c98536) (w 0x7be1e588f883d7 0xa2101c2310a59 0x163a014c3390866 0x1264308420b847e)) (q (w 0x124080873e846b 0xe6c17d423f8b9e 0xdec1b6425187b6 0x2fe07480be84a7) (w 0x8a074c4e50cd1 0xf340f540238932 0x9e6047863084cf 0x196a13fc1af02c9))) (q (q (w 0x1e82142c3cd01a6 0x2040458891077a 0x78405c81ff0efa 0x2c442541ff8956) (w 0x45c1d583e08533 0xa961e68374853b 0x89a155c3a90c9d 0x4ca113c19304ba)) (q (w 0x116a099c217086e 0x1f9c08181bb01ca 0x26c10b81d9087e 0x1ea20ddc33909d6) (w 0xc1c22d42d58792 0x15f4288860285b7 0x120c394854a85df 0x163c345889c8607)))))) (q (q (q (q (q (w 0x13d40f985548617 0x147a0f9c1e90616 0xe3c0f9431983aa 0x13ac18c8137003a) (w 0xa7c08f81e90672 0x175c1188676826f 0xc2c00085550ade 0x1ae42ab41f383d2)) (q (w 0x4dc235430b8ba6 0x4de18581f30872 0xca62b7872d0bad 0x2c2b8872d0bc9) (w 0xebc00e800b8652 0xa7c19c8217026e 0x7a404d867b0c22 0x1440998760803b))) (q (q (w 0xa7c17a8003087e 0x7428281368267 0x19ec30883390266 0x95429d401d8136) (w 0x4de00080b30ade 0x15c42ab881d0a79 0xa7e08c81370ba6 0x84c3ba850501ee)) (q (w 0xce4099801d0b1e 0x1ebc167401d8cf6 0x73c1d488a507a6 0xbd417b801d0702) (w 0x19ec001833909d6 0x81440282fa803b 0x816275813384c2 0xb3c00b84331051)))) (q (q (q (w 0xbec1ce88a506ba 0xa8c1c080030672 0x70615f81c08653 0x9f613e82810fc9) (w 0x17b2111c0b30445 0x2742c782230976 0x116c0ce802100fe 0x122437b82e902ea)) (q (w 0xe3c362827d0916 0xc541f288750232 0xc19c84eb0f96 0x7040dd809b014a) (w 0x861c082a30652 0xffc06780fd0a65 0x84c375409d8166 0x6ee11482310b1e))) (q (q (w 0x12fa04ec03b0139 0x2742f685570376 0x20c4176838f0136 0x2941518021114a) (w 0xf9a010c3390702 0xa7a04ec3e5070e 0x5d2052c0f7022e 0x1bc0db86470dee)) (q (w 0x4640ee804f00e2 0x1be001833909d6 0x6ee2f780010bc1 0x1b8c02281770b1d) (w 0x174c27580a50ae2 0x40c22d417781fa 0x76421f88e101ca 0x396275809b042e))))) (q (q (q (q (w 0x1bc44381770a79 0x8407281bb0136 0x183c33d801d040a 0x155c0008554803b) (w 0x221c18685d28043 0x26c30881bb0042 0xe3c05d83e280df 0x6ec10a83390976)) (q (w 0x1bc08b809b0c22 0x2ee275813309d6 0x215c1c7809b0f2d 0x9542a540e589d6) (w 0x40e04385330166 0x4ce45084a10b1e 0x4ca0bbc0f7087e 0x4ce43c811901ee))) (q (q (w 0xc5c41b835910e9 0x4cc0ec88f1046e 0x21e419c84eb02ee 0x39408c82fb0702) (w 0x5540b640e58176 0x116c0c6819d08e2 0x76421f88f111c2 0x1bba099c4eb0136)) (q (w 0x32a0aec15d0806 0xd6c03e80a90206 0x2402a858f1052 0x21e420582c50942) (w 0x21d41c5809d01ee 0x4cc04d868502ba 0xe741f782f9093a 0x81419c838109d6)))) (q (q (q (w 0x15a40c6845a80ab 0x26c342805508e2 0xbe4102833909d6 0x2741f78177093a) (w 0xce427580e5073a 0x15605d88790702 0x15404ec1f700e9 0x15633d801d0c1e)) (q (w 0x12742c787230605 0x2ee1fb88790942 0x2212072c37f0f4d 0xa5412f87b3089a) (w 0xbba081c2f504b6 0x128c05d83f70e46 0x84404d87e3043e 0x1c0c081874f0b1e))) (q (q (w 0x304275833906fe 0x85c1fb80e50012 0x3043818103041a 0x13ac1fb80e50012) (w 0xaea05dc37f0672 0x85c21f83190ee6 0x1bb4238413389d6 0x147c22684330912)) (q (w 0x13ac15d818d03aa 0x150a0aec2f50672 0x1f8c0d882e3049a 0x40c108813f02c2) (w 0x15dc09087030cb2 0x10e421985fd01ca 0xdfc19c84eb081e 0x4cc0ae82130b1e))))))) (q (q (q (q (q (q (w 0xf9c08b87548207 0x2418386cb0906 0x26c072860b0ad2 0x163c1bf82f50672) (w 0x13ac081831905aa 0xdfc320815d0426 0xaaa05dc0bb0ee6 0x42ec40e58702)) (q (w 0x220403741038bce 0x115c063406f814a 0x39403b883907a6 0xbd42758879039e) (w 0x95429e40a585ee 0xb8a063c1370ae2 0x85c339413383ba 0xcc0178133018e))) (q (q (w 0xce0548339006a 0x87c2c781f30615 0x4640ee88330dc6 0x26c30884eb018e) (w 0xa1c11484bc806b 0x76421f8319052a 0x1ec03b8035042e 0x2a427580330012)) (q (w 0xce04d80a50c22 0x23c418c870508e1 0x76421f866f01ae 0xd617a84eb042e) (w 0x87c383800b0b1d 0xf4c037400b89d6 0x1be17b82f509d6 0x15c42f2813f02e5)))) (q (q (q (w 0x4d4059846b0422 0x6e40ee81d5018e 0x163c13081030016 0xcc01a806f0e0e) (w 0xcc01a806f0f5e 0x5840d986a88017 0x27c01a87af0422 0x3941e982610e0e)) (q (w 0xcc0058879039e 0x15417a82f70176 0x172c30784eb003a 0x125412982fa8017) (w 0x38200ec37b0dc2 0x12842c740338a0e 0xefc1c88790806b 0x155202ac6110b1e))) (q (q (w 0x17d2037c391072a 0x1f8a02ac00b00aa 0x27e14388670f5a 0x1ac1e8804f0ee1) (w 0x122421c817508b6 0x1c1c08e833d0916 0x84c27086d90ede 0x8cc3d9823b047a)) (q (w 0x1a6c0d981b102b2 0x29611d80370c26 0x138422b809f0dcd 0x154052861304c2) (w 0x84c2e5800b0c1e 0x1562c7849b0b1e 0x178a04fc33d0239 0x8c2f240a58626))))) (q (q (q (q (w 0x2ee1e284d28047 0x31e2d0869707d9 0x154206bc117025d 0x18c4308412f8fde) (w 0x2c416b4133827a 0x4de2338802826b 0x566360877f0d7d 0x5762d8822f0aad)) (q (w 0x16c20b6c0b11119 0x1a8a0b9c5af027a 0x2c441f41778202 0x6ce19a83e28363) (w 0x7061b888ed104d 0x133c17a8311076d 0x13020e7c1eb08da 0x8f42c741f3840e))) (q (q (w 0x1d141e4846c840b 0x83626284d2840f 0x208a109c24f0e5d 0x332089c11303ba) (w 0xb5a021c0430116 0x10cc1cb41dd8166 0xbe41e68148842b 0x78e27381e28293)) (q (w 0x85e15884190965 0x163a111c00f01a1 0x49c2c74231848e 0x8ce11d858e824f) (w 0x163a0fac1f50b1d 0x126c2c740998132 0x86610c858e846f 0x872096c12d0b1d)))) (q (q (q (w 0x7a410d421d83d2 0x4ee0f4813a8437 0x163a11dc7070b1d 0x1d3c2c7423d8dd6) (w 0x93636c858e848f 0x28a0c8c1e90321 0x7a434540a383d2 0x92e0f4824a84a7)) (q (w 0x1ca071c1e901c5 0x1cd42c7407383d2 0xde01b858e83d3 0x1a720acc1590b1d) (w 0xa2a008c011001e 0x3b4077425b84ba 0x3be0df86fc81db 0xbea023c04701b5))) (q (q (w 0xdfc10340db8602 0x110c0f541bf89b6 0xf241f287eb064e 0x97e1be874483d7) (w 0x25a13ec3c90345 0x1b2419340978ff2 0x181a140c37f114a 0x205c2d1428b8886)) (q (w 0xdfc12f84810c1a 0x12ac15a429f8cf6 0x2a445d86e88547 0xd433d85a30546) (w 0x14b411785b68547 0x81c04b84e30aba 0xa8c306808504fa 0x394305803500fe)))))) (q (q (q (q (q (w 0x19ec2d1837f0932 0xa7c14582fa810b 0xbb2042c085040f 0xb04140807708b2) (w 0xa6c07280850f26 0x2161bf8207065e 0x81e16187b906ed 0x39433d80770189)) (q (w 0xdfc197829b040e 0x1864101856480ef 0x1ba41dc84ad0b56 0x19ec04b807706aa) (w 0x1fc01a8499010a 0xcbc14d820701ca 0x1d9c1bb407786fe 0xdfc12880c50a1a))) (q (q (w 0xe32042c0770cf6 0xbec1e1837500f6 0xdfc03b816f010a 0x21640b807480ef) (w 0xbec12f835f0c26 0x1de03b839d0752 0x175a04bc81b0ba5 0x125c2ec8237082a)) (q (w 0x3962ee85df10c6 0x170429d83310225 0xec024804500de 0x2c408080cf07ae) (w 0xf3c2ea82fb01ca 0x192c1dc83c9079a 0x1162f085dd0f56 0x312037c3cd099d)))) (q (q (q (w 0x72c14340e5800a 0x6a4243411389c2 0x19d42a741a989a2 0x80e32185a88397) (w 0x91a103c4e10f7d 0xf4474422f8ee6 0xe041b3403d8082 0x91e19383dc8083)) (q (w 0x189a128c24f0fd9 0x1e4123427d8ece 0x1e61bf83c909b6 0x1d32123c3ad0cbd) (w 0x1e418e81bf075a 0xdfc139824280f3 0x45c1a780ca8487 0x1784058824301ee))) (q (q (w 0xa0603b84e90487 0xf2431e80e905f5 0xdfc13983390502 0x1e412140e989d2) (w 0x1dc1bf827301d2 0x4e4499407989d2 0x188403cc4b900f2 0xdfc1d683dd0772)) (q (w 0x3a615c84e9065e 0x3a403c86d70bd1 0xcb41d883e280f3 0x1cc42a280f701f2) (w 0x4e404783c7026a 0x172c27483d50ffa 0x5438b40e980f2 0xf24269849704ba))))) (q (q (q (q (w 0xd3427484b10ba2 0x5603c813d0b86 0xbec38b801b09dd 0x6e1bd8273093a) (w 0x1e424c80150b81 0x3e603c83ba802b 0x544144889b0ab5 0xbec1cf83c303c6)) (q (w 0x13bc20f80e9092e 0x103c214857903b2 0x171a07cc01501f2 0x1e407c8151892e) (w 0x3e424b871a81f3 0x4e404b40f980f2 0x125c01140f981f2 0x13a420f80f90036))) (q (q (w 0x5420780e900f2 0x13a41e4875e802b 0x8e47f85ca8037 0x123c11480790caa) (w 0x1ff40748873002a 0x7cc22885fe81f3 0x13a417d839f0982 0x123c11480f901d2)) (q (w 0x113c258860481d3 0xeb406f84c10036 0x123c11484e901d2 0x1ff400a80790ec6) (w 0x5404b8139002b 0x14ca00ac2370932 0x174a00dc0b105ae 0x24ca03cc41f0f32)))) (q (q (q (w 0x12640188079027a 0x104c3cc40318972 0x2b405a84ec80f3 0x22d4013814a812f) (w 0x13fc28080970402 0x1672013c4ab024a 0x2d62cf859b0002 0x9a06fc2c11241)) (q (w 0x62c2bc402783c2 0x36606c822681d3 0x25207cc4270129 0x61c2bc4125882e) (w 0x1eb4187848a8273 0x13841b0845d0596 0xbfc244414b885a 0x62e15e82fa830f))) (q (q (w 0x14fa0f9c3cf0c71 0x167c2448337026a 0x248c12e8261089a 0x7cc17d87af0b8a) (w 0x1eb4270845d00de 0x20f41dc863883e7 0x7cc2f180bd049e 0x117426882610b3e)) (q (w 0xbfc24240bd89c2 0xabc09f849083e7 0x80605c8405080e 0x90e26888ef0601) (w 0x96a0d2c1d50349 0x13c4019425b89c2 0xce0c7823100ba 0x1b1a118c1e901d5)))))))))) (q (q (w 0x13941234107820e 0x9ce21f8578848f 0x7ba140c1571265 0x9e40ab41ef89be) (w 0xa2e1c083208513 0x1d92020c3ab0081 0xdfc0f5429f879e 0x44e131811283d7)) (q (w 0x1d02103c263040d 0x107c3cc426381fe 0x6a626c81a88547 0x15e2008c08d0021) (w 0x7442bc408d839a 0x4a60948578839b 0x93c1270af1 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15100207189),(5,1013416031312281672),(6,2147663877),(8,46732801024005),(9,3099377301490935939078),(10,139103321989175),(13,702640711606394908),(14,9445818456958974992544),(15,116561655931021),(16,1013427578130890780),(17,125357748191317),(19,30831298131823994318684164),(20,9408924972110761763009),(24,139103523487817),(25,52291945363584463420923956),(26,1744948),(27,869295344940531764),(28,1148550411634647175),(30,1842020079907446816),(32,8302034749398053003409),(33,40135731363845),(34,4361243009698783186267561357926441),(35,40135731421201),(37,21762140573662811898560516),(42,869295340913229876),(48,8301958159064376705157),(52,62871743399174749788635270),(55,1153061708313092311),(57,100063477645365),(58,704566),(59,123709488275657),(60,56631627522121),(65,1013427578131185728),(66,1040470),(70,106114751766568),(73,139103657705574),(74,6980034645),(75,213858702778372),(76,86321663090740),(77,16980385975),(78,1499222),(79,8892339564756990173340),(80,116558702747783),(81,116558702747701),(82,139103255052384),(83,16106979408),(85,12885925941),(87,6510272597),(90,963886880704430134),(91,56631157776391),(93,1153061707440677054),(94,9408924972110694588512),(95,391853303446970375),(99,8412616117599567781942),(100,414377898989232148),(105,999920078253432979),(106,67103315556981960914313248),(107,77077876451004021852266653),(108,631415313614002922339463037074),(109,77380144857964064479494320),(110,66498963579883003948712076),(111,1148544913673740489),(113,5111711971772292256281481385705525),(114,100065692663941),(116,8560118009300698333224),(118,8523096087),(119,62127306252305),(120,391851654716334102),(121,6375858196),(124,62128246136873),(129,1035951623716372582),(130,85771571437601),(131,123154966519841),(132,77380144799411771899355281),(133,1035913683048079393),(134,1035937875927834652),(135,12886081569),(137,9408924951217557668015),(138,631422266339602872852506402898),(145,1135039062928752745),(146,62129319895125),(147,95118829191208),(148,95118829854760),(150,92919806599220),(151,864776898751143964),(152,77077913376038258994585776),(153,53332153114644),(154,4899397649),(155,9445881510652964102334),(156,8560118003803140194344),(157,1026913085091250229),(158,16979255381),(160,2109623154869799301617614323761156),(162,123709890871453),(164,9408875425917187055816),(165,77077913371533560258298049),(166,1564799),(168,139103657590889),(171,8322211925),(172,77380661164109752943386676),(173,1013431976379195590),(174,7896071240446439505981),(181,105007722922001),(182,4362526728),(183,123709488226505),(184,106115288719400),(185,1139528367697559616),(186,138554371768461),(187,53332018651189),(188,15435898921),(195,77380144857966263704068272),(197,9408884439713645781196),(200,1135012671898640437),(202,56631359103049),(204,9445818464106941382829),(205,9664602185),(209,77077913344508114606137545),(210,72846488364282292471103628),(211,1035927981732978822),(212,77078356138432274840223933),(213,1135033563357347945),(214,6308945990),(216,3691421725),(217,77379554490089513793355921),(218,1148550411634614491),(219,16040190086),(221,1144038014773264510),(223,77078356133924276428005577),(224,77380661330763833635692744),(225,33852616394542751668109321),(226,43985364631593),(228,77077323039685607903797445),(229,6715317473098133323829),(230,132503030833192),(231,42540468503560562944404174660529979548),(233,77378373745327715944472721),(238,5839069201),(239,1148541614736023735),(241,1139543211641413805),(242,1135007170179334231),(243,123708011454492),(244,86321663098932),(245,9445881507353758081184),(246,851235858467405865),(247,9408924968811891384480),(249,77380144857966264442396877),(250,846777896022474804),(252,6912811078),(253,531458844581601318),(255,3763572688033050697768),(256,8781695141200809091127),(257,9297978736455073431572),(258,106115556941876),(259,140203907358895),(261,139101174472756),(262,77380661294677851206230038),(263,968375087236694163),(265,105011279749173),(266,9408924972110761762992),(267,6912925769),(268,106115288604724),(269,105565532897333),(270,101717040758837),(271,9445818459157327061168),(273,20343112761349),(275,9408708775685725192346),(277,139095200669737),(279,7932969250889076342836),(280,66497856775238580838645812),(281,106115557072948),(282,1745020),(283,2072628),(284,139100905914525),(285,1148524020133707828),(286,846777894210412596),(287,9298059801251319046185),(289,633902378027517761154663850016),(290,631422266376491898638158921885),(291,1139543211977056444),(292,77380661434357069687218333),(293,7084410015748688412725),(294,9408924951217289035828),(296,105007051874326),(297,85767611654165),(298,2751643665),(301,77077913200374231879483552),(302,140200686117036),(303,1148536116775346377),(305,4362526768),(307,9445881515601102069975),(308,105565935550637),(310,30240126844950),(311,1044962121572868231),(313,132506789158952),(314,864791192402313269),(316,563003285574426677),(318,77077064753744478157242569),(319,1035932929870848134),(320,1015895),(321,46733606707253),(322,631415919036265033522105000068),(324,53332153114677),(325,9445746392767196111008),(329,106115557081140),(330,106115691372716),(331,999917329072070806),(332,6510010388),(334,77379554490087315307241629),(335,9408879927867479810249),(336,8449622216635707891860),(337,6778691657),(338,1148538315999994006),(340,2072676),(342,4706083592785844875715963922743428),(361,68723168157725),(363,4899127313),(365,1135037413527888044),(366,40136872591401),(367,16106979376),(368,1148557008301646014),(371,963875880353570880),(376,8560262142083442728969),(377,8560262142083443753095),(382,1135033565236396137),(384,9445818464106941358256),(386,216057591799814),(390,8389304349),(396,77380144830927622167339181),(398,1148557009174143191),(399,68010268680581851062206621),(402,15301673028),(403,123709689569481),(419,62128246136905),(420,64877494984723),(421,12027808617996174934088),(426,1148541614467752086),(432,1148550411634647238),(434,51682885550102),(435,68010268698602296885616785),(437,6510272582),(473,121510330744989),(495,9334903781686459678748),(501,56631627227177),(504,1148518521837502614),(505,3837377668281440575509),(512,53330005270545),(516,9445746392766927315089),(518,9408924972660920205478),(545,1040455223679312073),(559,1148538315932745878),(560,77380144830941916288123055),(567,16108011625),(570,30829563935210284148375556),(572,30240126828573),(573,109409326661735),(577,8389042205),(583,46733271162933),(594,40135865663495),(599,8523620439),(600,8523276341),(602,468430990793433129),(612,1135012667737473111),(633,121508518387858),(634,414377898519330836),(635,1015860),(636,224851335888900),(638,999917878961954963),(642,8892344059559383851165),(645,3210017225841173512199),(646,1013430327178879126),(648,57181383073833),(649,77078356079876674463203382),(657,140202833862860),(658,125357748199465),(660,72846230253995843654844549),(663,69827377504309),(708,8486204891529061244949),(712,970580657874800283588296359942),(739,126459139653737),(742,131956832010345),(772,1080982119209836585),(781,8412417914134711410709),(782,46732801212438),(783,77378373754329416970010781),(785,4161200181),(788,47832447057940),(789,51682885394454),(790,531458844581601302),(791,47832917008437),(794,47834460635191),(796,1148550411634589889),(798,1148557009375387855),(801,30240126828564),(802,1035953273654026336),(803,8892402629996791210129),(806,30240126795781),(811,9408924972110560370878),(813,968384434159108228),(816,9445872508949925167261),(817,7969952819276588228755),(821,382843355748802580),(826,68725986730013),(828,1761334),(829,1761463),(832,8412616123095850721344),(835,562985691106377760),(836,10133700616),(838,633901471333153050184327233708),(839,1148550411634647206),(840,105562780123156),(841,563003285440045109),(842,10133700628),(847,900805693085909013),(848,46732801359908),(850,71333560125763489279221905),(851,105563586043937),(853,6980018230),(855,62870636653085369849487502),(858,9298023790044271583285),(859,68725181480989),(860,68725181423645),(864,77380661164111953577377937),(870,1153061707440644286),(871,9445881507353758015671),(872,106115557081245),(874,91817140617319),(882,77378373745326616365760657),(883,1148524020201087142),(888,126457259827241),(891,77380144857962415681773744),(892,9408852906269715513494),(903,131954817966121),(905,1080989267109158966),(907,131956697792617),(912,3579091728801565245449),(917,563005484463366173),(918,6778429481),(920,3691249684),(921,531481937547026473),(923,64875347238931),(926,6980165702),(927,3691249672),(932,747666814893080676),(933,454896551404675113),(936,1040481),(937,40134926139414),(939,8389402709),(940,2064573),(941,16912228437),(942,794676),(943,1153061707239137452),(947,981902929958609095),(950,1153061707239137463),(951,1148550411030372535),(957,1157565304919687264),(958,3763527634444456624148),(961,15435898981),(964,1148550411634532553),(970,104465954168855),(972,57181383336009),(973,9371815281487770419216),(974,64874877435942),(975,1148550411634417830),(978,57181517307945),(981,1148550411030372524),(982,1148550411634352305),(984,1040453574143418569),(986,122060219670551),(989,8191327264457543311495),(990,77078319244940828349309135),(992,64875548565557),(995,1148538315999994054),(1000,2080855),(1001,1080989269927731296),(1003,77380661164111953577476256),(1004,77380661380308926490812592),(1008,8191345273908451582099),(1011,77380144848956865694474416),(1012,454914145604149268),(1014,34088551882774),(1015,8389140533),(1016,29139205857302),(1017,53329870954518),(1019,77380144799411771899830473),(1020,8117540287063193264261),(1021,77077913344508114605703313),(1023,1153061708514517214),(1024,8302025743298712903840),(1027,105011279749170),(1030,122060287959175),(1031,562996687028019253),(1036,4362567735),(1037,2072663),(1039,1139534415481462938),(1040,4362526773),(1053,8265006101027963199541),(1055,3557007382),(1056,531481384569946153),(1058,47833655091220),(1060,4353895502397200211990),(1063,1153061708514517182),(1065,126459138875433),(1066,1148557009375207613),(1068,13355458647),(1070,34088551882790),(1072,1139543210634780829),(1073,1148557009375518910),(1074,6913040420),(1077,125351305322537),(1079,33851730910282722201092100),(1080,47832446959624),(1081,139103322218702),(1083,3763315956463528124420),(1084,8892344070555641061533),(1086,14362787959),(1087,1148541614467629206),(1089,1876020),(1091,1040471),(1093,123709689569425),(1095,5839003656),(1096,3763315956463528099844),(1097,1035953270835454006),(1099,454892702778335252),(1103,116558701961237),(1105,5839003668),(1107,40136536670225),(1108,9999400968),(1109,391853303446970388),(1111,4899110929),(1112,3691151377),(1116,633902378027517761154866208951),(1118,47833655287849),(1119,4362584112),(1122,46733808074805),(1126,5838905373),(1129,8781695141207252517064),(1137,139103053660317),(1139,140754602934335),(1140,224853684822022),(1141,47834460594229),(1147,224855832305670),(1154,88255274419400942389723140),(1156,1080973873946370102),(1162,1080990367291875392),(1163,1080989267780247616),(1164,1085491219885859020),(1167,40134926114836),(1169,1148550411634352318),(1170,1148550411634352311),(1181,131948375449673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703233,get4 s2703233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15e20e8c1d70af1 0x10ec2bc41d783b2 0xaae218857883b3 0x15e215ac4350af1) (w 0x8642bc42b9886e 0x76e0ed85788433 0x15e20e3c1c70af1 0x1342bc405380a6)) (q (w 0x4b60968578809b 0x15e20bfc17f0af1 0x53c2bc417d82fa 0x5560aa8578829f) (w 0x15e2095c12b0af1 0x5ec2bc405180a2 0x54e0a9857882f7 0x15e20c1c1830af1))) (q (q (w 0x6242bc41818302 0x6160c285788313 0x57a0b1c16702c5 0x59c0b0415f82ce) (w 0x4ee0b3813a82c3 0x87202cc16700b1 0x12ec0ab416782ce 0x6260eb8188843b)) (q (w 0x57a15dc1550815 0x5c4146415f835e 0xac40218890835f 0x3c0f8402b8056) (w 0x22007c08b019a 0x6600c817b041e 0x342045c1710311 0x8641434107820e)))) (q (q (q (w 0x7340e3819282f7 0x71e26c82488313 0x7c60aa81710dcd 0x83e22282a707e9) (w 0xb6038802d00d9 0x1c60a980c30411 0x6ba061c0a90fd9 0xecc3fc415384c2)) (q (w 0x1f1c1d28284835f 0x16ca104c25f035e 0xd842f84249817a 0xa1621384210bee) (w 0x131a117c261045d 0x69c09c425784ae 0x1274322413981d2 0xa4c0a78036834f))) (q (q (w 0xe140a440378466 0x1a5423d845e8293 0x16bc25386a70112 0x238c2a883a3054f) (w 0xaf634083568563 0x165c11286d50421 0x28c398869500fa 0x12340c481db020a)) (q (w 0x2442da84a70822 0x16b2108c5af0aa2 0x24410882730fd2 0x112411b82ff0b5e) (w 0x104415882fb0932 0x15441c784970b6a 0x7ca15fc63d11c6 0xad403782fb0892))))) (q (q (q (q (w 0x18f415f85b708ba 0x6a426042bf8012 0xad403782fb0892 0x22161c63d08ba) (w 0xcc415e42118422 0x154404883930422 0x16dc0d484650472 0x12642d782370892)) (q (w 0x9cc34088c48353 0x16bc26082290352 0xb0c24c8449046e 0x126415385508353) (w 0x6a417d83cd01a6 0xafc16185b70822 0x125c2da80090c7a 0x2441c984f48353))) (q (q (w 0x15442d782118242 0xac40698499046e 0x18f41e687ff0b6e 0x34e24b85b50842) (w 0x71c114874b07bd 0x16bc10885510cc2 0x34c17d8499046e 0x125c31e85b50352)) (q (w 0x21942ae40d38012 0x4840d2825d10c6 0x154a0d4c55b0276 0x123420782730f32) (w 0x21842ad81a903ae 0x130418482ff046e 0xe140e041a98892 0x96a11cc287099a)))) (q (q (q (w 0x5fc0d2806b023a 0x1174139823902fa 0x1ae0eb8489091a 0x84407d87310b41) (w 0x5841f881a90122 0x89c03d825d10c6 0xc2411b813b034a 0x2410384490982)) (q (w 0x244022859a8123 0x218c03d816107e2 0x4ec0d2825d044e 0x130417f830900d6) (w 0x12642248861046e 0x19442a8009092e 0x11631e80d3040e 0x18742ec87a50b35))) (q (q (w 0x1f414780a901ee 0x75442980a302ce 0xa94172845e80f7 0x190c3f8854e80fb) (w 0x11e42cd409184a6 0x1f405480910aaa 0x18c08281a5023e 0x1ec139848d067a)) (q (w 0xe9c1d183890292 0x8dc0f181d50896 0xf3431c87ab0eda 0x34c42a804505f6) (w 0x11624b863d0012 0x2184080889f0e61 0xc2403540638b6e 0x215443084c105fe)))))) (q (q (q (q (q (w 0x16ba035c4490932 0x2104035407b82ee 0x18c03d820700ca 0x12640f084ab0c7a) (w 0x18e31e83cd05f6 0x1eac0eb81290309 0x4e2035c05104e6 0x16dc10d8865023e)) (q (w 0x9cc028806b0b6a 0x1ae166837880a3 0x17642fe808f112d 0xa5c028885d0286) (w 0x134c127827f00d6 0x78424b863d00c6 0xad40c480da80a3 0x9940e385510422))) (q (q (w 0x16bc11b886308ba 0xad40f940638932 0x154412582110982 0x7b4161406b8892) (w 0x78403583b50cc2 0x16bc03182690b2e 0x1bc431863d0b6a 0x18e11b849908ba)) (q (w 0x21543d681870981 0x1bc17d844900c6 0x166a031c63d08ba 0x16243f4406b8c46) (w 0xabc32d83fb0b92 0x12ac0fe80a908be 0x42c398409183c2 0x1d404884110b12)))) (q (q (q (w 0x93c0318003000e 0xe9c1c784d3046e 0x18e1e687ab03c6 0x186c2ad80fb0e61) (w 0x1db403580630a26 0xe9c2698237049e 0xf343d581e30746 0x1ae093825c80c7)) (q (w 0x1eac01784470559 0x196c17d83cd08be 0x11fc23e80070006 0x9840b88070805f) (w 0x24611f85a880e3 0x7d2051c49d05f9 0x34e10c817b00d6 0x76422381cd0919))) (q (q (w 0x12407b873e81b7 0x5e00b805681f7 0xbea02bc11902b1 0x168205dc1370176) (w 0x1e62cd85a300f2 0x7c33582290349 0x4ac22383f50522 0x166c047807903b2)) (q (w 0x182c169855c803f 0x41608b861e80f3 0x42e2e482d70a85 0x75c09883011231) (w 0x47622e81b5056a 0xc9a094c3c90ffd 0xe041f283e1073a 0x60a098c28b0a46))))) (q (q (q (q (w 0xbc366816504f6 0xf243d58319033a 0x11943ec87e70052 0x9cc19c81d70916) (w 0xbe49d85ca8053 0xba09cc2e70b5d 0x184209dc5f50b9a 0x125c01141438156)) (q (w 0x5440d541498eb6 0x1d5c0d541518d26 0x176c0a48151046e 0x31a0a4c5f50b72) (w 0x1d2063c5a9092e 0x1cc20a8c1490002 0xb640b6415981fe 0x403a80a703f2))) (q (q (w 0x16e40a486070b9a 0x1302053c5db0b96 0x137c31e844b10e6 0x64c112881e82c3) (w 0x91c0b0846505f6 0x586170831d0c7a 0x134a018c4970061 0x98a0bec3c909be)) (q (w 0x1cdc0b681350386 0x134c2558473049e 0x52405383c909be 0x42f485cb02a2) (w 0x29e2dc85db0292 0x3620a4c08d0fad 0x7d407481e9011a 0x4b411e814f0882)))) (q (q (q (w 0x8bc37388830182 0x1c40b880370476 0x19e40bb84f6806f 0x35a038c5f50eae) (w 0x52414740c182e2 0x8642718117040a 0xde133803681b3 0x134a00ac0150c21)) (q (w 0x12ac271812d8426 0x15c186801a8293 0x540a4821901b2 0x1c427183c90cf2) (w 0x1ae42a94015814e 0x26c0b880d70b9e 0x6c09685988037 0x22c429c401b89c6))) (q (q (w 0xdc02b869f0b32 0x129c00d821901b2 0x29c27180150b92 0x58200ac0710792) (w 0x1b3c00f401b90aa 0x541e487ab09c6 0x4b200fc0a700e2 0x138c00f80378956)) (q (w 0x7e05380710792 0x28413f80170301 0x49c02b828701a6 0x8643b780d90466) (w 0x5e05381d709c6 0x7842a988070209 0x173c25385990d72 0x5c00f85c90016))))))) (q (q (q (q (q (q (w 0x75c3d5818d0036 0x138c1e4801508e6 0x562ed80a700e2 0x171200bc0950bd1) (w 0x23c09985f30832 0x6e00a85e9012a 0x17642e981950ba9 0x6e00a801b0b82)) (q (w 0x17a400082170b81 0x6e00a801b0206 0x17a404a88830b8d 0x562ed801b002a) (w 0x13e428e834b0c0d 0x3440658025015a 0xb44088808f0c9a 0x241200dc4ab06be))) (q (q (w 0x187404b84ff0f06 0x6c088808f0c9a 0x20ec00a807b03c2 0x19e200dc6790956) (w 0x18f4439401f9042 0x1c60b78144804b 0xbec28680a90d21 0xdfc18f83671002)) (q (w 0xabc39e407b8792 0x3dc06580a90df2 0x1ae42a8807100f6 0xdfc48a81bf0b7a) (w 0x32203dc5b7011e 0xe3c01280710d6a 0x23c03d84df0fee 0x6c1e48015003e)))) (q (q (q (w 0x2bc2f4401b8bb6 0x2943f785f8803f 0x6c00fc01f004b 0x1ee00085e880e3) (w 0x176c2dc801b00e2 0x147447b81588037 0x2541fe834b028e 0x1aac00a82d10956)) (q (w 0x52038c5b90c0e 0x6c11b4097837e 0xe8413e82fa8137 0x137c3fb837f075e) (w 0x57435b40a18792 0x1d5c2fa40218042 0x29e11b8611014b 0x12ec17e40ad8036))) (q (q (w 0x137c3fb838f1106 0xf24038801b08de 0x6e056809b002a 0x4f404984170bd5) (w 0x6c03d80ac80e3 0x5dc2fa401b8bb6 0x2b612982988137 0x2b605681b10ab1)) (q (w 0x179a04dc09b0b49 0x105c038812304f2 0x17cc09285e280e3 0x7ac08b81ce815f) (w 0x17a40df83c906fe 0x5404d84e30002 0x5c04dc67b0036 0x26c30780af00e2))))) (q (q (q (q (w 0x168a00bc09b00f6 0x29a038c4a70956 0xfec305409b802e 0xdfc04b81ce814f) (w 0x26c27180d90792 0x5e00d8017002a 0x5e00b807b0135 0x176a04bc7950195)) (q (w 0x30c03e4017802e 0x1eac26980db049e 0x1f6410f82fb079a 0x1f6270827303ae) (w 0x3a40c1804d02c9 0x1360eb82730226 0x18c02280e500a1 0x9ac261886105f6))) (q (q (w 0x1d6c1af84e108e6 0x138413981d70fb2 0x169405685f500fa 0x11600d8017002a) (w 0x1142f4834500e5 0x23c04b404580e2 0x9840b8828d01ee 0x5c27081d7008a)) (q (w 0xa40f540458036 0xb44022807b0016 0x5c2708473002a 0x132014c5db0036) (w 0x13840eb817b00d6 0xb4423980550432 0x122c37b809e808b 0x93414984650d1a)))) (q (q (q (w 0x8cc102820b09c2 0x9cc0eb8219008a 0x5400d80170052 0x784058800e802b) (w 0x6e38b8022802f 0xfdc00b802707d2 0x17a200bc5a5002a 0x4e2011c69302ae)) (q (w 0xa62d685bb084a 0x17da00bc67b002d 0x8c2e285e3068e 0x31a00bc0170052) (w 0x9c423b40238fde 0x8c013848f0c9a 0xa0c484402987d2 0x169a014c3f70052))) (q (q (w 0x8a014c0290506 0x5401487170506 0x404e40238b72 0x88a00bc0170046) (w 0x17e410180270222 0x8e3f7808f0b52 0xa61fb83e9092e 0xee01d8053020d)) (q (w 0xec07481b905bd 0xae42d28643023e 0x1074307403b811e 0x4440688011004e) (w 0x23c01d87130fa6 0xaec1fb80290436 0x5c2dc82c10572 0x7e00f8011802a)))))) (q (q (q (q (q (w 0x16cc0b987570b79 0x1ea008c011003e 0x4400a801701be 0x125c0aa80228023) (w 0x541fb83e90d1e 0x16e41418678802f 0x125c15185e4803f 0x1a4c0ab86110b86)) (q (w 0x5c20f85f08047 0x8c2e285e3012a 0x1e7a00bc01f0022 0x4fc3cf402382aa) (w 0x8c43e859d03f6 0x55c3088863049e 0x1a4c0124027802a 0x7c0088017004e))) (q (q (w 0x16cc14485b0802f 0x4a200bc01f002e 0x554203401f89be 0x1842012c2b508ba) (w 0x42e18031101e 0x5ac29e4027803e 0x8540dc81db09a2 0x167426f845d004e)) (q (w 0x5c00f8001004a 0x7c04180150022 0x4600a8011002e 0x169200bc1f10b3d) (w 0x9600a801103e2 0x62a013c5f502ee 0xa622e84e100de 0x92018c8af0a69)))) (q (q (q (w 0x1ec27183c9006e 0x8dc008c011004e 0x962fa87570c22 0x117415a83010051) (w 0x6a013c1d709c2 0x4400a888301be 0x1ec012401b804a 0x39c010401b8036)) (q (w 0x4041824301ee 0x5d4112822109be 0x12140c482db109e 0xbec19983010332) (w 0x8dc30888830f7a 0xad40da84df003e 0x4400a801b08ba 0x4d42e7401b804a))) (q (q (w 0x1682010c5a90a8e 0x1cc42cc854f0e56 0xa3c03f80f70042 0x974046823301a6) (w 0x37c11b84d31106 0x36403d80570792 0x6c10c81f109c6 0x176c00a8011004a)) (q (w 0x33c04088768023 0xa64058879d001a 0x560f084ab0202 0x6e0de80ff0d0d) (w 0x2a41b982af0969 0xb2400440219092 0x9617d87e108be 0x11dc3ce81690d41))))) (q (q (q (q (w 0x109c33c84ab03c2 0x17a2014c60f0022 0xa401bc01101f2 0xee3ae80298c1e) (w 0x1a2022c1bd04c5 0xec2fa404d80b2 0x119c11284d68077 0x8c4070814509e6)) (q (w 0xe02d80030792 0xca028c2c710fd 0xa7c17d40339152 0x14e1bf831f0886) (w 0x158c2e78089123d 0x1663d2860a80af 0x19e421387a50c0d 0x6cc012405b8022))) (q (q (w 0x961e48051028a 0x16e400880450cf1 0x1404c8002808b 0x9405480328007) (w 0x12407785450006 0x1d7c2e5820509c6 0x441e4804509c6 0x14c014803b00b6)) (q (w 0xe02d803b0792 0x4402b830d0abd 0x37c0018029046e 0x172a001c03b00b6) (w 0x44001867901f6 0xc06f805a8007 0x183c01b860f0076 0x218c2e740038bb6)))) (q (q (q (w 0x4421480030de2 0x214c4318602800b 0x9600884210006 0x943c484970c15) (w 0xc008841b000a 0x963c485c4800b 0xa621088830be1 0x1428882a90c21)) (q (w 0x4412781570bd2 0x178a002c75709ee 0xa143c482af0c6a 0x106c21485f30b8a) (w 0x17d2019c0030022 0x137c4274005800a 0x436685e8806f 0x93c002800309be))) (q (q (w 0xee0be8002800b 0x106c01d80370205 0x22fa01bc0030022 0xe40af403b800a) (w 0x5dc3ae40398d1e 0x181a022c5f50d56 0x4425587330ffe 0x2542f483c90d56)) (q (w 0x146001804509be 0x14e3c484970b9d 0xc02987890a49 0x152029c0110852) (w 0x17cc2d185b70512 0x17a400884290836 0x15600184730cf2 0x87202bc9230b2d)))))))) (q (q (q (q (q (q (q (w 0x15c49285b30722 0xe42d0405782ae 0x16cc08a85b480b7 0x108402b805b124a) (w 0x17a41a284a90022 0xec02a80030cf2 0x5e4028403b80a2 0x4fc3a440558022)) (q (w 0x1423984c303f6 0x4402884210836 0x1d74001803b0956 0x16028803b0066) (w 0x2408d804f0a51 0x7ac00587bb09fa 0x168c1e480a106fe 0x11cc08188530de2))) (q (q (w 0x137c00884290836 0x2600280510006 0x16c2e183271171 0x2422e801f036a) (w 0x442108429081e 0x401b800309be 0x1792004c00500a2 0x7dc02a801f0072)) (q (w 0x1400080370012 0xc00880510842 0x440bc86aa800b 0x17fc1f586068013) (w 0x4424b80588067 0x4400280330012 0x5e40084005814a 0x125c2f24005800a)))) (q (q (q (w 0x4421080530c22 0x1d5c022800502ae 0x178c47580288013 0x2405e80250b66) (w 0x4400280450852 0x7c02a40058006 0x1403d80050006 0x2a412840058bb6)) (q (w 0xde2004c4d306ea 0x4615782d90d12 0xd400284990285 0x72c2cf4025800a) (w 0xa7441f854e8053 0xdec27180a90012 0x94002813b06aa 0xd400240098cf6))) (q (q (w 0xbea004c0090067 0xdf410480c50cc6 0x157a01bc00504be 0x203401b80a90fe6) (w 0x24002829706fa 0x17e424185588073 0xa5c24c80370072 0x1403b837d101a)) (q (w 0x1fcc2b140098012 0xd433d8008806f 0x1c40534009800a 0xee24e80048073) (w 0x1161fb80150cf1 0x16e2004c5f50012 0x13e33c84ab0f82 0x93c02784e309a5))))) (q (q (q (q (w 0xd5405486790fda 0x1401a80050012 0x196c33187668013 0x97c1be81af0412) (w 0x560fc8014809f 0x239c3f64051855e 0x172c02883790152 0x14600484e10cf2)) (q (w 0xa2029c6750abd 0x134c12780390c5a 0xdc405482af009e 0x17d4028837d052e) (w 0x1264038802509c2 0x17d201cc0050012 0x1401a8039008a 0x43436886a48073))) (q (q (w 0x83c23183410cea 0x111c09580db090e 0x1264051840f0b8e 0x13840eb8005034e) (w 0x11600487ab031a 0xa5c44980a90419 0x942708045093a 0xe4004800500e2)) (q (w 0x16f2012c005006a 0x9c24c85a91042 0x19e2022c0050012 0x94022822d1032) (w 0x107c01d85b4808b 0x9c01c80450b5a 0x1401287b10012 0x17e2012c005006a)))) (q (q (q (w 0x2740124027806e 0x7c0e0402586be 0x9426f807706f6 0x12d2004c0050012) (w 0xba00fc8490f6a 0x17ca012c0090de2 0x1bc4012859f003e 0x1e200fc00900e2)) (q (w 0x9c012c0290042 0x2a40b1804f0c12 0x126414b880d06e2 0x14038801f06fa) (w 0x1c3c017401f8012 0x24002801f0f62 0x2200fc67b0bea 0x9e00284990122))) (q (q (w 0x35400881f90c0d 0x4600484290202 0x195c127862300e9 0x14e2008c35f0022) (w 0x154c12081d30802 0x1eac0c780110b32 0x19d40b380ab09c2 0x4600f8009004e)) (q (w 0x942d480210c15 0x24002849900e2 0x12741b88853009e 0x24008837d0f62) (w 0x17d41af809d000a 0x7e11a80048023 0x462fa80110eb9 0xeac271812f0ac5)))))) (q (q (q (q (q (w 0x21c18d835d07ca 0x3340e280f700fe 0x1241488499019e 0x2a41bd800905ba) (w 0x440ad82af06aa 0x172c0028035000a 0x26002801100ee 0x4600483c90be9)) (q (w 0x33c1ec82d90029 0x19e400880b10202 0x4601980090772 0xd7c3a980b100e9) (w 0xf242fa81010022 0x1032008c5cb0012 0x14c00f401582aa 0x32c0548377009e))) (q (q (w 0xf5c1c7835d00fe 0x4414d837d0772 0x241e783cd05f6 0x140808035000a) (w 0x2600483c90bea 0x5c428240118c26 0x1e00380dc803f 0xb403681b70c8d)) (q (w 0xa3414a819f0342 0x13ac19f81190dca 0xd9417880cc8043 0x5541558406804b) (w 0x13ac2308104804f 0x123422382948053 0xbe275842d0052 0x108c02482b30281)))) (q (q (q (w 0xde1d581a28067 0x19201cc4e30261 0x65c02e86af005a 0xb607580e30322) (w 0xee2f082890bf5 0x11617582f3059d 0x13e49d84250c1d 0x1642028c0930c15)) (q (w 0x1df405c84a5060a 0x3c2029c4a903c2 0x18bc040826d0056 0x17d202ac77d0172) (w 0x12c4309404f809e 0x1c026405780ea 0x15c00485e8800f 0x12ec2418398809b))) (q (q (w 0x1663e8804c80af 0x132029c05500a5 0x11c29a40558502 0x11c2a1405b8a9e) (w 0x16c0f8805d8aba 0x77429a406380a6 0x18e03180530182 0x7440a980530b49)) (q (w 0x2ac27180630232 0x1540268059009e 0x59c3ac86c080a7 0x1a031c11909c6) (w 0xea42af805f00c2 0x98444580bb026e 0x464303806303be 0x1fc16884e30336))))) (q (q (q (q (w 0x12640298845010e 0x13c02680590006 0x13410b80550156 0x34407680cc8007) (w 0xe001860e800f 0x22c0c1826f0031 0x55415a81d702e2 0x2412b86128033)) (q (w 0x2603a85e90956 0x151a027c4b100e9 0x5c42b18021008e 0x79426481d7003e) (w 0xc40d84af0bf2 0x8042d440478012 0xad41004027804e 0xd7c028845d0952))) (q (q (w 0x16a442c801480a7 0x14415a861900a6 0x1ef4469401586be 0x117401380150bf2) (w 0x14415a80470c32 0x241af84a91036 0x8aa00ac00305a2 0x5630880150852)) (q (w 0x27425887510b3d 0x45c08c805a804f 0xa60a68028808f 0x153c014833f0061) (w 0x742cd808f0d72 0xad427581d7008e 0x12c42ce85a304ea 0xa601380150006)))) (q (q (q (w 0x5c400c802100b9 0x17a42dc81d7003e 0x14bc01480270006 0x742cd4019802a) (w 0x165c023808f09d6 0xc2f484b1000e 0x14bc00c8049004e 0x15a003c09d002a)) (q (w 0x2fc45588e90a4e 0x1a00cc429012a 0x442f44007910e 0x33a00ec0070023) (w 0xdac1de81010e42 0x92430340218166 0xd240158364804f 0x168c1dc81e10f3a))) (q (q (w 0x7c08b83ab0ff6 0xb442db855d0216 0x8401380050166 0x12a400388cd0c26) (w 0x16e200fc003003a 0x9c26f801f023a 0x1c00186130042 0x204437401f803a)) (q (w 0x10c453803f04ee 0x2cc44780ff1146 0xc239801f045a 0xca00fc01d002a) (w 0xee430281ad0242 0x16ac19f8109005e 0x1e6c2a484eb0756 0x17ec0dd85650032))))))) (q (q (q (q (q (w 0x23341af84730b7e 0x20402182d70042 0x6602480b3019a 0x7bc17d805f0059) (w 0x154408783ab067e 0x21aa014c00501ee 0x9c0da80290296 0x33403f86070032)) (q (w 0x23340598021019e 0x1c00a84b90006 0x10a402482d106be 0x7c45e801d003e) (w 0x85c0264003803a 0x1d4400840038006 0x4600285e0800f 0x169400ac1f10c25))) (q (q (w 0x1540ff86070156 0xc9200cc751000e 0xfe41a48013093a 0x4041b583bd0c52) (w 0x4405c826d028e 0x4e2538289095e 0x3d200ec62b001d 0xc14033850f04b2)) (q (w 0xadc1a483d90096 0xef4067800d0196 0x4c059810106d6 0x6400384af094e) (w 0x1e02a87ef0006 0x17cc2d980170bf5 0x16b40058598801b 0x16bc00580b48027)))) (q (q (q (w 0x16640608552802f 0x171200cc5ad0ba2 0x45c01c40138026 0x862d5854f003f) (w 0x5430680c10ab9 0xfca00ac0110042 0x1fc1ae84bd0522 0x1041dc8024804f)) (q (w 0x9c065810f0676 0x12741d589170b6a 0x542db85510572 0x6400080110702) (w 0x181200ac473001a 0x15941d582a1004e 0x184a012c07f0702 0x4406580f70072))) (q (q (w 0x94060855e8053 0x4423980210052 0x9c15085b48053 0x12a013c38100fe) (w 0xee41a4801d016e 0x33407e810f0082 0x15441d580270196 0x12a446680190052)) (q (w 0x44059841708e6 0x2cc00a85f5024a 0x142a00ac887119a 0x11d43be40198166) (w 0xa60f38038803b 0xa42a883ab004d 0x4940088417004a 0x3f41a4804a804b))))) (q (q (q (q (w 0x12a4314887101e6 0x17d401285ca804f 0x3c00c801d004e 0x540f0862f0f3a) (w 0x221c25488cd0166 0x2e0058020802b 0x16dc2df80230b2d 0x3400080170016)) (q (w 0x36009860f06be 0x1ef401b81c90089 0x127400585bf0aa2 0x400b83390702) (w 0x2e009860f06be 0x5c4143849d0489 0x75c00282610ef6 0x16cc2fd85590b3e))) (q (q (w 0x9cc00683f70016 0x16e2005c60f0026 0x442e5855f10f2 0x6401385f5011e) (w 0x784317879d001e 0x221c00a860f0016 0x2425480b3119a 0x1c02a84b90006)) (q (w 0x13a003c0550fde 0x137c2044009910e 0x1814300855b0a82 0x2cc4668255093a) (w 0x172c39680010022 0x2402680070006 0x16d400f855a8017 0x6c466849d0c0a)))) (q (q (w 0x400884270a22 0x24026800700aa 0x600185cb0016 0xf6401e85210645) (w 0x9542fa83bd0202 0x13400380030166 0x1401d40038002 0x2c24e886a8017)) (q (w 0x109c004804d0002 0x601a80070006 0x184a001c8870109 0x18001000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  intro h12 h15 h28 h33 h44 h53 h60 h64 h76 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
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
  have good : Claims4 f s2703233 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1366 u28 28) u155 155),(R (R (R Z2620 u49 49) u55 55) u179 179),Z4144⟩,⟨(R u12 Z462 12),Z1649,Z2897,(R u12 Z462 12)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u101 Z1934 101),Z3498,(R u15 (R u12 Z784 12) 15)⟩,⟨Z1036,Z2260,Z4034,Z1036⟩⟩,⟨⟨Z87,(R u85 Z1475 85),(R u60 Z2662 60),Z87⟩,⟨(R Z507 u76 76),Z1752,(R u122 (R u121 Z2982 121) 122),(R Z507 u76 76)⟩,⟨Z898,Z2031,Z3696,Z898⟩,⟨(R u85 Z1111 85),Z2359,Z4057,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1540,(R Z2694 u124 124),(R u12 Z155 12)⟩,⟨Z554,Z1799,(R Z3208 u125 125),Z554⟩,⟨Z944,Z2059,Z3910,Z944⟩,⟨Z1202,(R u15 Z2401 15),Z4103,Z1202⟩⟩,⟨⟨Z291,Z1586,Z2839,Z291⟩,⟨Z718,(R (R Z1844 u44 44) u164 164),Z3299,Z718⟩,⟨(R Z985 u81 81),Z2188,Z3957,(R Z985 u81 81)⟩,⟨(R u57 Z1239 57),Z2484,Z4123,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1388 u89 89),(R Z2643 u113 113),Z4150⟩,⟨(R u12 Z472 12),Z1655,Z2909,(R u12 Z472 12)⟩,⟨(R u12 Z788 12),(R u101 Z1940 101),Z3547,(R u12 Z788 12)⟩,⟨Z1040,(R u101 Z2311 101),Z4041,Z1040⟩⟩,⟨⟨(R u1 Z92 1),Z1500,(R u60 Z2667 60),(R u1 Z92 1)⟩,⟨Z512,Z1758,(R u60 (R u57 Z3002 57) 60),Z512⟩,⟨Z921,Z2043,Z3756,Z921⟩,⟨(R u85 Z1157 85),Z2366,Z4063,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1546,Z2793,(R u12 Z161 12)⟩,⟨(R u12 Z567 12),Z1811,(R (R (R Z3234 u61 61) u64 64) u191 191),(R u12 Z567 12)⟩,⟨(R (R Z957 u17 17) u23 23),(R u57 Z2080 57),Z3917,(R (R Z957 u17 17) u23 23)⟩,⟨Z1216,Z2414,Z4107,Z1216⟩⟩,⟨⟨Z401,(R Z1600 u79 79),Z2850,Z401⟩,⟨Z722,Z1854,Z3306,Z722⟩,⟨Z990,(R (R Z2194 u44 44) u171 171),Z4018,Z990⟩,⟨Z1288,Z2541,(R u53 Z4127 53),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1393 u89 89) u123 123),(R u60 Z2649 60),(R u53 Z4158 53)⟩,⟨Z478,Z1712,(R u57 Z2922 57),Z478⟩,⟨(R u12 Z796 12),(R u101 Z1987 101),Z3613,(R u12 Z796 12)⟩,⟨(R u85 Z1066 85),Z2341,Z4046,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1519,Z2677,(R u65 Z118 65)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1773,(R u57 Z3012 57),(R u15 (R u12 Z518 12) 15)⟩,⟨Z925,Z2049,Z3868,Z925⟩,⟨(R u85 Z1167 85),Z2371,Z4069,(R u85 Z1167 85)⟩⟩,⟨⟨Z183,(R u15 Z1559 15),Z2797,Z183⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1818,(R (R Z3259 u123 123) u125 125),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z969,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3946,Z969⟩,⟨Z1221,(R Z2430 u79 79),Z4113,Z1221⟩⟩,⟨⟨Z405,Z1620,(R Z2858 u117 117),Z405⟩,⟨(R u15 Z734 15),Z1869,Z3319,(R u15 Z734 15)⟩,⟨Z999,(R (R Z2217 u105 105) u123 123),Z4024,Z999⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2565 u49 49) u58 58) u178 178),Z4133,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1431,(R u60 Z2655 60),Z4167⟩,⟨Z502,(R (R Z1735 u33 33) u38 38),(R u122 (R u121 Z2978 121) 122),Z502⟩,⟨Z823,(R u101 Z2000 101),Z3644,Z823⟩,⟨(R u85 Z1106 85),(R (R Z2351 u38 38) u45 45),Z4053,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1536,Z2685,(R u65 Z130 65)⟩,⟨(R u12 Z522 12),(R (R Z1787 u33 33) u39 39),Z3158,(R u12 Z522 12)⟩,⟨(R Z932 u81 81),Z2054,Z3906,(R Z932 u81 81)⟩,⟨Z1182,Z2382,(R u53 Z4073 53),Z1182⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z1575 u23 23) u29 29),(R Z2803 u117 117),(R Z191 u76 76)⟩,⟨(R (R Z666 u69 69) u79 79),Z1825,Z3292,(R (R Z666 u69 69) u79 79)⟩,⟨Z979,(R u122 Z2160 122),Z3952,Z979⟩,⟨Z1226,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4117,Z1226⟩⟩,⟨⟨(R u65 Z437 65),Z1636,(R (R (R Z2884 u55 55) u64 64) u184 184),(R u65 Z437 65)⟩,⟨(R u15 (R u12 Z778 12) 15),(R u101 Z1895 101),Z3327,(R u15 (R u12 Z778 12) 15)⟩,⟨Z1027,(R (R Z2222 u105 105) u123 123),(R u53 Z4028 53),Z1027⟩,⟨(R (R Z1362 u28 28) u155 155),Z2604,Z4139,(R (R Z1362 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1372,Z2639,Z4146⟩,⟨(R u12 Z463 12),Z1650,Z2901,(R u12 Z463 12)⟩,⟨(R u15 Z785 15),(R u101 Z1936 101),Z3500,(R u15 Z785 15)⟩,⟨Z1037,(R (R Z2273 u76 76) u124 124),Z4038,Z1037⟩⟩,⟨⟨Z88,(R u85 Z1481 85),Z2663,Z88⟩,⟨(R Z508 u76 76),Z1753,(R (R u122 Z2998 122) u124 124),(R Z508 u76 76)⟩,⟨Z899,(R (R Z2034 u38 38) u39 39),Z3699,Z899⟩,⟨(R u85 Z1112 85),Z2361,Z4058,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1541,Z2790,(R u12 Z156 12)⟩,⟨Z558,Z1800,Z3211,Z558⟩,⟨Z945,Z2060,Z3911,Z945⟩,⟨(R (R Z1205 u22 22) u23 23),Z2409,Z4104,(R (R Z1205 u22 22) u23 23)⟩⟩,⟨⟨(R Z295 u69 69),Z1588,Z2840,(R Z295 u69 69)⟩,⟨Z719,Z1845,Z3300,Z719⟩,⟨(R Z986 u81 81),(R (R Z2191 u44 44) u171 171),Z3959,(R Z986 u81 81)⟩,⟨(R u57 Z1245 57),Z2485,Z4124,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1389 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z4152⟩,⟨(R u12 Z473 12),Z1656,Z2910,(R u12 Z473 12)⟩,⟨(R u12 Z790 12),(R u101 Z1941 101),Z3555,(R u12 Z790 12)⟩,⟨Z1041,(R u101 Z2317 101),Z4042,Z1041⟩⟩,⟨⟨(R u1 Z104 1),Z1512,Z2670,(R u1 Z104 1)⟩,⟨(R u15 (R u12 Z513 12) 15),(R Z1760 u97 97),(R u60 (R u57 Z3003 57) 60),(R u15 (R u12 Z513 12) 15)⟩,⟨Z922,Z2045,Z3794,Z922⟩,⟨(R u85 Z1158 85),Z2368,Z4064,(R u85 Z1158 85)⟩⟩,⟨⟨Z164,Z1547,Z2794,Z164⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1813 u97 97),Z3246,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z959 u17 17) u23 23),(R (R Z2086 u33 33) u45 45),Z3943,(R (R Z959 u17 17) u23 23)⟩,⟨Z1217,Z2416,(R u53 Z4108 53),Z1217⟩⟩,⟨⟨Z402,Z1606,Z2851,Z402⟩,⟨Z723,Z1865,Z3310,Z723⟩,⟨Z992,(R (R Z2195 u44 44) u171 171),Z4019,Z992⟩,⟨Z1305,Z2557,Z4129,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1421,Z2650,(R u53 Z4160 53)⟩,⟨Z479,Z1726,(R u57 Z2928 57),Z479⟩,⟨Z817,(R u101 Z1995 101),Z3632,Z817⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2342,Z4048,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1527,Z2679,(R u65 Z125 65)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1774,(R u57 Z3013 57),(R u15 (R u12 Z519 12) 15)⟩,⟨Z927,Z2051,Z3896,Z927⟩,⟨(R u85 Z1168 85),Z2373,Z4070,(R u85 Z1168 85)⟩⟩,⟨⟨Z186,Z1560,Z2798,Z186⟩,⟨Z651,Z1819,(R (R Z3260 u123 123) u125 125),Z651⟩,⟨Z970,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3949,Z970⟩,⟨Z1222,(R Z2434 u79 79),Z4114,Z1222⟩⟩,⟨⟨Z406,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2859,Z406⟩,⟨(R u15 Z743 15),Z1870,Z3321,(R u15 Z743 15)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2218 u105 105),Z4025,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2567 u54 54) u58 58) u178 178),Z4134,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1443 u76 76) u124 124),(R u60 Z2656 60),(R u65 Z65 65)⟩,⟨Z503,Z1749,(R u122 (R u121 Z2979 121) 122),Z503⟩,⟨(R (R Z824 u76 76) u79 79),Z2011,Z3645,(R (R Z824 u76 76) u79 79)⟩,⟨(R u85 Z1108 85),(R (R Z2354 u38 38) u45 45),Z4054,(R u85 Z1108 85)⟩⟩,⟨⟨Z141,Z1537,Z2686,Z141⟩,⟨Z528,(R (R Z1788 u33 33) u39 39),(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190),Z528⟩,⟨(R Z933 u81 81),Z2055,Z3907,(R Z933 u81 81)⟩,⟨Z1199,Z2388,Z4075,Z1199⟩⟩,⟨⟨Z284,Z1580,(R Z2804 u117 117),Z284⟩,⟨(R (R Z670 u69 69) u79 79),Z1828,Z3293,(R (R Z670 u69 69) u79 79)⟩,⟨Z980,(R u122 Z2163 122),Z3953,Z980⟩,⟨Z1227,(R (R (R Z2461 u44 44) u64 64) u176 176),(R u53 Z4118 53),Z1227⟩⟩,⟨⟨(R u65 Z443 65),Z1638,(R (R (R Z2885 u54 54) u64 64) u184 184),(R u65 Z443 65)⟩,⟨(R u15 Z781 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3328,(R u15 Z781 15)⟩,⟨Z1029,Z2250,Z4030,Z1029⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z2615 u49 49) u55 55) u179 179),Z4140,(R (R Z1363 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1373,(R (R Z2641 u113 113) u123 123),Z4147⟩,⟨Z469,Z1653,Z2906,Z469⟩,⟨(R u15 Z786 15),(R u101 Z1938 101),Z3505,(R u15 Z786 15)⟩,⟨Z1038,(R (R Z2275 u76 76) u124 124),Z4039,Z1038⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1487 85),(R u60 Z2664 60),(R u1 Z90 1)⟩,⟨(R Z509 u76 76),Z1754,(R u60 (R u57 Z3000 57) 60),(R Z509 u76 76)⟩,⟨(R (R Z906 u17 17) u22 22),(R (R Z2035 u38 38) u39 39),Z3743,(R (R Z906 u17 17) u22 22)⟩,⟨Z1128,Z2362,(R u53 Z4059 53),Z1128⟩⟩,⟨⟨(R u12 Z158 12),Z1542,Z2791,(R u12 Z158 12)⟩,⟨(R (R Z559 u76 76) u79 79),Z1801,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),(R (R Z559 u76 76) u79 79)⟩,⟨Z946,(R u57 Z2067 57),(R u53 Z3912 53),Z946⟩,⟨Z1213,Z2411,Z4105,Z1213⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1592,Z2841,(R (R Z352 u69 69) u79 79)⟩,⟨Z720,Z1849,Z3304,Z720⟩,⟨(R Z988 u81 81),(R (R Z2192 u44 44) u171 171),Z3960,(R Z988 u81 81)⟩,⟨(R u57 Z1251 57),Z2486,Z4125,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1390 u89 89) u123 123),(R Z2645 u123 123),Z4153⟩,⟨(R u12 Z474 12),Z1657,Z2911,(R u12 Z474 12)⟩,⟨(R u12 Z794 12),Z1957,Z3560,(R u12 Z794 12)⟩,⟨(R u85 Z1060 85),(R (R Z2325 u105 105) u125 125),Z4043,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1513,Z2674,(R u65 Z115 65)⟩,⟨(R u12 Z515 12),(R Z1763 u97 97),(R u57 Z3010 57),(R u12 Z515 12)⟩,⟨Z923,Z2046,Z3854,Z923⟩,⟨(R u85 Z1159 85),Z2369,Z4067,(R u85 Z1159 85)⟩⟩,⟨⟨Z177,Z1548,Z2795,Z177⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1814 u97 97),Z3257,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z962 u17 17) u23 23),Z2117,Z3944,(R (R Z962 u17 17) u23 23)⟩,⟨Z1219,Z2420,Z4110,Z1219⟩⟩,⟨⟨Z403,Z1608,(R Z2855 u117 117),Z403⟩,⟨(R u15 Z730 15),Z1866,Z3317,(R u15 Z730 15)⟩,⟨Z993,Z2203,Z4022,Z993⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2562 u49 49) u54 54) u58 58) u178 178),Z4131,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1422,Z2651,Z4163⟩,⟨Z491,Z1732,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u61 61) u185 185),Z491⟩,⟨Z818,(R u101 Z1996 101),Z3633,Z818⟩,⟨(R u85 Z1103 85),Z2345,Z4049,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1529,Z2680,(R u65 Z128 65)⟩,⟨(R u12 Z520 12),Z1775,(R u57 Z3014 57),(R u12 Z520 12)⟩,⟨(R Z930 u81 81),Z2052,Z3902,(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),Z2375,Z4071,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z188 u76 76),(R u15 Z1563 15),Z2799,(R Z188 u76 76)⟩,⟨Z654,Z1821,(R Z3261 u125 125),Z654⟩,⟨Z971,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3950,Z971⟩,⟨Z1223,Z2435,Z4115,Z1223⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R Z2880 u54 54) u55 55) u64 64) u184 184),(R u1 Z408 1)⟩,⟨(R (R u15 Z749 15) u143 143),(R u101 Z1889 101),Z3322,(R (R u15 Z749 15) u143 143)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2219 u105 105) u123 123),Z4026,(R (R Z1013 u28 28) u148 148)⟩,⟨(R Z1335 u89 89),(R Z2590 u113 113),(R u53 Z4135 53),(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1444 u76 76) u124 124),(R u60 Z2658 60),(R u65 Z67 65)⟩,⟨Z505,Z1750,(R u122 (R u121 Z2980 121) 122),Z505⟩,⟨(R (R Z825 u76 76) u79 79),Z2028,Z3651,(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1109 85),Z2356,Z4055,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1538,Z2689,(R u12 Z149 12)⟩,⟨(R u15 Z531 15),Z1796,(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190),(R u15 Z531 15)⟩,⟨(R Z934 u81 81),Z2056,Z3908,(R Z934 u81 81)⟩,⟨Z1200,(R u15 Z2389 15),Z4077,Z1200⟩⟩,⟨⟨Z287,Z1583,Z2837,Z287⟩,⟨Z698,(R (R Z1842 u44 44) u164 164),Z3294,Z698⟩,⟨Z982,(R Z2165 u105 105),Z3954,Z982⟩,⟨Z1228,Z2482,Z4120,Z1228⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1640,Z2886,(R (R Z455 u89 89) u105 105)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u101 Z1932 101),Z3351,(R u15 (R u12 Z782 12) 15)⟩,⟨Z1030,Z2251,Z4032,Z1030⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z2616 u49 49) u55 55) u179 179),Z4141,(R (R Z1364 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1375,(R (R Z2642 u113 113) u123 123),(R u53 Z4148 53)⟩,⟨(R u12 Z471 12),Z1654,Z2907,(R u12 Z471 12)⟩,⟨(R u15 Z787 15),(R u101 Z1939 101),Z3506,(R u15 Z787 15)⟩,⟨Z1039,(R u101 Z2304 101),Z4040,Z1039⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1496 u89 89) u125 125),(R u60 Z2665 60),(R u1 Z91 1)⟩,⟨(R Z511 u76 76),Z1755,(R u60 (R u57 Z3001 57) 60),(R Z511 u76 76)⟩,⟨Z920,Z2042,Z3749,Z920⟩,⟨(R u85 Z1156 85),Z2365,Z4061,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1543,Z2792,(R u12 Z159 12)⟩,⟨(R (R Z560 u76 76) u79 79),Z1808,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),(R (R Z560 u76 76) u79 79)⟩,⟨Z956,(R u57 Z2074 57),Z3916,Z956⟩,⟨Z1215,Z2413,Z4106,Z1215⟩⟩,⟨⟨Z360,Z1597,Z2849,Z360⟩,⟨Z721,Z1851,Z3305,Z721⟩,⟨Z989,(R (R Z2193 u44 44) u171 171),Z4017,Z989⟩,⟨(R (R Z1256 u17 17) u29 29),Z2487,Z4126,(R (R Z1256 u17 17) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1391 u89 89) u123 123),Z2647,(R u53 Z4154 53)⟩,⟨(R u12 Z475 12),Z1658,(R u57 Z2921 57),(R u12 Z475 12)⟩,⟨(R u12 Z795 12),(R u101 Z1985 101),Z3608,(R u12 Z795 12)⟩,⟨(R u85 Z1062 85),Z2329,(R u53 Z4044 53),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1516,Z2676,(R u65 Z116 65)⟩,⟨(R u12 Z516 12),Z1765,(R u57 Z3011 57),(R u12 Z516 12)⟩,⟨Z924,Z2048,Z3866,Z924⟩,⟨(R u85 Z1166 85),Z2370,Z4068,(R u85 Z1166 85)⟩⟩,⟨⟨Z180,Z1553,Z2796,Z180⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1817 u97 97),(R (R Z3258 u123 123) u125 125),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z967,Z2135,Z3945,Z967⟩,⟨Z1220,Z2425,Z4112,Z1220⟩⟩,⟨⟨Z404,Z1614,(R Z2856 u117 117),Z404⟩,⟨(R u15 Z731 15),Z1867,Z3318,(R u15 Z731 15)⟩,⟨Z995,Z2214,Z4023,Z995⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2563 u49 49) u54 54) u58 58) u178 178),Z4132,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1425,(R u60 Z2652 60),Z4164⟩,⟨Z492,(R (R Z1734 u33 33) u38 38),(R u122 (R u121 Z2977 121) 122),Z492⟩,⟨Z819,(R u101 Z1998 101),Z3641,Z819⟩,⟨(R u85 Z1104 85),Z2348,Z4050,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1530,Z2683,(R u65 Z129 65)⟩,⟨(R u12 Z521 12),Z1785,(R u57 Z3015 57),(R u12 Z521 12)⟩,⟨(R Z931 u81 81),Z2053,Z3903,(R Z931 u81 81)⟩,⟨(R u85 Z1171 85),Z2380,Z4072,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z189 u76 76),(R u15 Z1572 15),(R Z2802 u117 117),(R Z189 u76 76)⟩,⟨(R (R Z665 u69 69) u79 79),Z1822,(R (R Z3263 u123 123) u125 125),(R (R Z665 u69 69) u79 79)⟩,⟨Z972,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3951,Z972⟩,⟨Z1225,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4116,Z1225⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R (R Z2881 u54 54) u55 55) u64 64) u184 184),(R u65 Z434 65)⟩,⟨Z777,(R u101 Z1891 101),Z3325,Z777⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2220 u105 105) u123 123),Z4027,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1341,Z2594,Z4137,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1446 u76 76) u124 124),(R u60 Z2661 60),(R u65 Z68 65)⟩,⟨(R Z506 u76 76),Z1751,(R u122 (R u121 Z2981 121) 122),(R Z506 u76 76)⟩,⟨Z883,Z2030,Z3691,Z883⟩,⟨(R u85 Z1110 85),Z2358,Z4056,(R u85 Z1110 85)⟩⟩,⟨⟨(R u12 Z150 12),Z1539,Z2692,(R u12 Z150 12)⟩,⟨Z532,Z1797,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z532⟩,⟨Z936,Z2057,Z3909,Z936⟩,⟨Z1201,(R u15 Z2392 15),Z4078,Z1201⟩⟩,⟨⟨Z288,Z1584,Z2838,Z288⟩,⟨Z700,(R (R Z1843 u44 44) u164 164),Z3298,Z700⟩,⟨(R Z983 u81 81),Z2170,(R u53 Z3955 53),(R Z983 u81 81)⟩,⟨Z1231,Z2483,Z4122,Z1231⟩⟩,⟨⟨Z459,Z1641,Z2888,Z459⟩,⟨(R u15 (R u12 Z783 12) 15),(R u101 Z1933 101),Z3488,(R u15 (R u12 Z783 12) 15)⟩,⟨Z1035,Z2254,Z4033,Z1035⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z2618 u49 49) u179 179),(R u53 Z4142 53),(R (R Z1365 u28 28) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
