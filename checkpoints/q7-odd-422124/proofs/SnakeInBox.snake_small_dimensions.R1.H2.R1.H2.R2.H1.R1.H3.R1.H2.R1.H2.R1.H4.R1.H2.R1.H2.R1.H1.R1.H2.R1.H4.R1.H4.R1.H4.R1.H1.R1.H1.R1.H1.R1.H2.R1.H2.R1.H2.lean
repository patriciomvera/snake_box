import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2080701 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6936804533563976614036) (lf 958565) (lf 9518817198302440767492)) (node (lf 10403111059) (lf 565315) (lf 3522881) (lf 10403111059)) (node (lf 85837127663781805736280084) (lf 14027448521) (lf 86871887822876) (lf 85837127663781805736280084)) (node (lf 3288670245) (lf 1062975421309026468) (lf 13087719478) (lf 3288670245))) (node (node (lf 7231862348606289805445) (lf 1515577) (lf 2023607) (lf 7231862348606289805445)) (node (lf 99516071190661) (lf 1630279) (lf 3211615) (lf 99516071190661)) (node (lf 1318945) (lf 12544308438262509879316) (lf 109961766567966) (lf 1318945)) (node (lf 1925307) (lf 893035) (lf 15301640256) (lf 1925307))) (node (node (lf 84122371432581) (lf 101716973658265) (lf 16846282943) (lf 84122371432581)) (node (lf 118209782161559) (lf 972891882211819716) (lf 3391869) (lf 118209782161559)) (node (lf 88521357631633) (lf 1810525) (lf 15301640227) (lf 88521357631633)) (node (lf 4228259887) (lf 16040911023) (lf 13422559304) (lf 4228259887))) (node (node (lf 113810124972175) (lf 1564735) (lf 3490073) (lf 113810124972175)) (node (lf 6789122479188201341064) (lf 14832771277) (lf 85772107743256) (lf 6789122479188201341064)) (node (lf 810742502202318980) (lf 12913148743045081579550) (lf 15771959336) (lf 810742502202318980)) (node (lf 97318390276241) (lf 2023669) (lf 15772336214) (lf 97318390276241)))) (node (node (node (lf 1204359) (lf 9002857884217955877012) (lf 8389566549) (lf 1204359)) (node (lf 1220629) (lf 1728707) (lf 3195211) (lf 1220629)) (node (lf 8117288054694580748428) (lf 14027399313) (lf 109961632350236) (lf 8117288054694580748428)) (node (lf 101716705222823) (lf 108203214782563297027211302) (lf 12214599734) (lf 101716705222823))) (node (node (lf 11208302727) (lf 3825655833) (lf 7919796280) (lf 11208302727)) (node (lf 17044108140551) (lf 118210990497927) (lf 3490145) (lf 17044108140551)) (node (lf 35736342749209) (lf 12618104422856248672278) (lf 126454441230366) (lf 35736342749209)) (node (lf 3288702989) (lf 1941739) (lf 1015872) (lf 3288702989))) (node (node (lf 110512261111941) (lf 16845873339) (lf 3195139) (lf 110512261111941)) (node (lf 100615985488007) (lf 972891882211803272) (lf 3383707) (lf 100615985488007)) (node (lf 303139) (lf 68725987057749) (lf 98967321215016) (lf 303139)) (node (lf 11745419407) (lf 1958125) (lf 15772221512) (lf 11745419407))) (node (node (lf 44531361882121) (lf 105015911309471) (lf 3162411) (lf 44531361882121)) (node (lf 7969822190145161576584) (lf 13758931085) (lf 98966247473176) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 122609976598687) (lf 12080144436) (lf 100617059377319)) (node (lf 12282405043) (lf 2007219) (lf 876640) (lf 12282405043)))) (node (node (node (lf 1089541) (lf 105015777091735) (lf 16443547829) (lf 1089541)) (node (lf 46732801155093) (lf 55531042021381) (lf 3293521) (lf 46732801155093)) (node (lf 34636696870935) (lf 6107619411) (lf 126454307012636) (lf 34636696870935)) (node (lf 828755251310133384) (lf 1108016365720617126) (lf 15772074038) (lf 828755251310133384))) (node (node (lf 13355901063) (lf 3825639449) (lf 2056379) (lf 13355901063)) (node (lf 84022336846697872777953286) (lf 7896134315035445444742) (lf 3178861) (lf 84022336846697872777953286)) (node (lf 53330676293663) (lf 9076770979996205891734) (lf 12080021539) (lf 53330676293663)) (node (lf 15906250925) (lf 1941613) (lf 15301640259) (lf 15906250925))) (node (node (lf 7379382255801213173892) (lf 68723839311925) (lf 3416479) (lf 7379382255801213173892)) (node (lf 1253401) (lf 1794255) (lf 100065222246416) (lf 1253401)) (node (lf 95119098552453) (lf 68725718556701) (lf 13087604776) (lf 95119098552453)) (node (lf 35737416622121) (lf 1007733) (lf 15435874388) (lf 35737416622121))) (node (node (lf 7674638247921714299016) (lf 12819292335) (lf 3391797) (lf 7674638247921714299016)) (node (lf 87421711769747) (lf 14027448519) (lf 109961363914776) (lf 87421711769747)) (node (lf 127005875314855) (lf 1585320401457348688) (lf 117659824472116) (lf 127005875314855)) (node (lf 12282388627) (lf 2056419) (lf 15772450916) (lf 12282388627)))) (node (node (node (lf 13221568645) (lf 9076653869361651925142) (lf 974903) (lf 13221568645)) (node (lf 99516071190675) (lf 125907571875973) (lf 3490133) (lf 99516071190675)) (node (lf 8191075032088930599054) (lf 981902380672499858) (lf 98966650126366) (lf 8191075032088930599054)) (node (lf 10994736881380318609442) (lf 827465) (lf 13422362688) (lf 10994736881380318609442))) (node (node (lf 84122371432583) (lf 3825541145) (lf 14020088513050138345532) (lf 84122371432583)) (node (lf 100615985504407) (lf 5436416069) (lf 3449251) (lf 100615985504407)) (node (lf 53330676293661) (lf 14564376776) (lf 13422362659) (lf 53330676293661)) (node (lf 12684992653) (lf 15906676909) (lf 1597547) (lf 12684992653))) (node (node (lf 25840603766799) (lf 103916399665309) (lf 3178773) (lf 25840603766799)) (node (lf 10330428900450345582600) (lf 5436448781) (lf 117657408552976) (lf 10330428900450345582600)) (node (lf 125905424130181) (lf 53332690034719) (lf 11275075624) (lf 125905424130181)) (node (lf 35737416572945) (lf 974899) (lf 14362083414) (lf 35737416572945))) (node (node (lf 1543675923) (lf 11806208975238779568176) (lf 3277119) (lf 1543675923)) (node (lf 120407060603027) (lf 16040714383) (lf 125354526933016) (lf 120407060603027)) (node (lf 819750800968704134) (lf 15504023779) (lf 12080472116) (lf 819750800968704134)) (node (lf 93091568025198314593337380) (lf 1859763) (lf 15436054630) (lf 93091568025198314593337380))))) (node (node (node (node (lf 1106053) (lf 9002857885867424759972) (lf 958549) (lf 1106053)) (node (lf 14161207443) (lf 680003) (lf 3547567) (lf 14161207443)) (node (lf 85837127663781805736230924) (lf 14027432137) (lf 92369446043676) (lf 85837127663781805736230924)) (node (lf 3825606697) (lf 1099004218327990436) (lf 109963377180726) (lf 3825606697))) (node (node (lf 1543626759) (lf 3825655861) (lf 16577781975) (lf 1543626759)) (node (lf 99516339626117) (lf 118211393167559) (lf 3318163) (lf 99516339626117)) (node (lf 18144022470673) (lf 12544308438262509764628) (lf 117658348077086) (lf 18144022470673)) (node (lf 128655344124076) (lf 909419) (lf 15435874368) (lf 128655344124076))) (node (node (lf 110510650499205) (lf 4228341787) (lf 1126035162746568894) (lf 110510650499205)) (node (lf 100615985488019) (lf 936859236700815496) (lf 3416479) (lf 100615985488019)) (node (lf 88521357598865) (lf 53332555817045) (lf 15435874339) (lf 88521357598865)) (node (lf 11879702695) (lf 1958063) (lf 125357748158536) (lf 11879702695))) (node (node (lf 96217938911367) (lf 35738356244511) (lf 3522841) (lf 96217938911367)) (node (lf 7969714099905612644488) (lf 15906513101) (lf 86871619387416) (lf 7969714099905612644488)) (node (lf 1026915284316102788) (lf 14967070935) (lf 11275305000) (lf 1026915284316102788)) (node (lf 11879686313) (lf 2056437) (lf 14362312790) (lf 11879686313)))) (node (node (node (lf 1597575) (lf 9002857885867424645268) (lf 8389566517) (lf 1597575)) (node (lf 46730922074131) (lf 1859779) (lf 3244363) (lf 46730922074131)) (node (lf 8117414157133615939732) (lf 1728595) (lf 10469670940) (lf 8117414157133615939732)) (node (lf 6789194545579406164104) (lf 1108016365720846534) (lf 125356540198966) (lf 6789194545579406164104))) (node (node (lf 13355786375) (lf 35737953542169) (lf 8389615707) (lf 13355786375)) (node (lf 47830836387863) (lf 127007083520135) (lf 3514795) (lf 47830836387863)) (node (lf 53328528793625) (lf 9076798002144061571270) (lf 10604077086) (lf 53328528793625)) (node (lf 7315267629) (lf 1958123) (lf 13423370312) (lf 7315267629))) (node (node (lf 92919001391241) (lf 9224227824150620029082) (lf 3227907) (lf 92919001391241)) (node (lf 118209782210711) (lf 745549) (lf 85771570872336) (lf 118209782210711)) (node (lf 417827) (lf 53332555767837) (lf 100066832859176) (lf 417827)) (node (lf 16040452263) (lf 16040960177) (lf 13422788680) (lf 16040452263))) (node (node (lf 114910844690577) (lf 12819325111) (lf 3244331) (lf 114910844690577)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 100065759117336) (lf 7969822190145161560200)) (node (lf 96218610196615) (lf 14967038111) (lf 13087703092) (lf 96218610196615)) (node (lf 12550840499) (lf 2023651) (lf 1015904) (lf 12550840499)))) (node (node (node (lf 4630683653) (lf 105015642742935) (lf 2023543) (lf 4630683653)) (node (lf 46732801187861) (lf 97926681079912863791333380) (lf 3375445) (lf 46732801187861)) (node (lf 52228882915351) (lf 14698602707) (lf 10469859356) (lf 52228882915351)) (node (lf 828759099802173576) (lf 843877) (lf 12214829110) (lf 828759099802173576))) (node (node (lf 13356032135) (lf 35737953443865) (lf 16846119099) (lf 13356032135)) (node (lf 87421443301523) (lf 8486430125394151096454) (lf 3309933) (lf 87421443301523)) (node (lf 35736342732825) (lf 9076798002144061472918) (lf 12214255651) (lf 35736342732825)) (node (lf 12684992677) (lf 68726792429645) (lf 15302418532) (lf 12684992677))) (node (node (lf 86321394720901) (lf 68723839311917) (lf 3449251) (lf 86321394720901)) (node (lf 10330320810210796666888) (lf 1053962173398220994) (lf 9664200720) (lf 10330320810210796666888)) (node (lf 125905692598437) (lf 14832845004) (lf 109962437656616) (lf 125905692598437)) (node (lf 35737416622097) (lf 958547) (lf 876628) (lf 35737416622097))) (node (node (lf 7674638256168252850316) (lf 12819292319) (lf 3424565) (lf 7674638256168252850316)) (node (lf 102815008792731) (lf 16040730831) (lf 10201235480) (lf 102815008792731)) (node (lf 127004935774343) (lf 1585320401457348640) (lf 12080382004) (lf 127004935774343)) (node (lf 12550824083) (lf 2056403) (lf 15301836900) (lf 12550824083)))) (node (node (node (lf 11074117765) (lf 9076626847213796245654) (lf 7986667575) (lf 11074117765)) (node (lf 99516339626131) (lf 125907840311429) (lf 3539285) (lf 99516339626131)) (node (lf 8191210140627843104918) (lf 51132995510293) (lf 100066161770526) (lf 8191210140627843104918)) (node (lf 1532077) (lf 827433) (lf 688192) (lf 1532077))) (node (node (lf 92919001325703) (lf 101717107974313) (lf 14020088509751603462204) (lf 92919001325703)) (node (lf 118208171548823) (lf 110514274869385) (lf 3187075) (lf 118208171548823)) (node (lf 53330676293657) (lf 14967087323) (lf 688163) (lf 53330676293657)) (node (lf 15906349229) (lf 1067481769849749676) (lf 1597564) (lf 15906349229))) (node (node (lf 43432789811215) (lf 103915996946589) (lf 3211543) (lf 43432789811215)) (node (lf 88520954929301) (lf 7315497029) (lf 9664462864) (lf 88520954929301)) (node (lf 125906229502117) (lf 53332690001999) (lf 125355600674856) (lf 125906229502117)) (node (lf 97318524493969) (lf 1007699) (lf 125358687682646) (lf 97318524493969))) (node (node (lf 10134659219) (lf 11806208975238779568160) (lf 3408193) (lf 10134659219)) (node (lf 981886983952621714) (lf 1712209) (lf 126454038577176) (lf 981886983952621714)) (node (lf 1035923583082487942) (lf 7315693637) (lf 15772057652) (lf 1035923583082487942)) (node (lf 93091568025198314593337364) (lf 1728691) (lf 1015915) (lf 93091568025198314593337364))))) (node (node (node (node (lf 1204357) (lf 9002857885867424759956) (lf 958517) (lf 1204357)) (node (lf 14161240211) (lf 1614019) (lf 3293509) (lf 14161240211)) (node (lf 88521223397525) (lf 114912724066449) (lf 100066027552796) (lf 88521223397525)) (node (lf 97318121824421) (lf 1099008066820014244) (lf 12214501430) (lf 97318121824421))) (node (node (lf 4764917767) (lf 4362543159) (lf 16577781943) (lf 4764917767)) (node (lf 1237015) (lf 127007486189767) (lf 3375457) (lf 1237015)) (node (lf 35736342749213) (lf 1761367) (lf 10603986974) (lf 35736342749213)) (node (lf 1417261) (lf 876643) (lf 876608) (lf 1417261))) (node (node (lf 92919001325701) (lf 12819341499) (lf 3162371) (lf 92919001325701)) (node (lf 118208171532435) (lf 972888033719779464) (lf 3441021) (lf 118208171532435)) (node (lf 88521223381137) (lf 68725987057755) (lf 1925155) (lf 88521223381137)) (node (lf 12819243183) (lf 16040911055) (lf 126457259802696) (lf 12819243183))) (node (node (lf 927837190414786694) (lf 35738356146207) (lf 3522845) (lf 927837190414786694)) (node (lf 7969822190145161576596) (lf 14832738501) (lf 10200834072) (lf 7969822190145161576596)) (node (lf 1026919682631049348) (lf 14967070879) (lf 100067638165556) (lf 1026919682631049348)) (node (lf 11879686289) (lf 2007267) (lf 15301640288) (lf 11879686289)))) (node (node (node (lf 1597587) (lf 1499191) (lf 7852564565) (lf 1597587)) (node (lf 46731190542357) (lf 1613893) (lf 3293515) (lf 46731190542357)) (node (lf 8117414157133615890572) (lf 5839167571) (lf 117658213859356) (lf 8117414157133615890572)) (node (lf 828759099802173604) (lf 1108016365720846502) (lf 126456051843126) (lf 828759099802173604))) (node (node (lf 11208351879) (lf 4362543157) (lf 8389615675) (lf 11208351879)) (node (lf 47832447000599) (lf 127008023109831) (lf 3539297) (lf 47832447000599)) (node (lf 35736342749201) (lf 8191327264458147414166) (lf 10604216350) (lf 35736342749201)) (node (lf 11879686309) (lf 1925347) (lf 14362894422) (lf 11879686309))) (node (node (lf 110511187435657) (lf 1548349) (lf 3252619) (lf 110511187435657)) (node (lf 118209782145159) (lf 12175328519692063703106) (lf 86871082516496) (lf 118209782145159)) (node (lf 1351717) (lf 68725987057693) (lf 11274813480) (lf 1351717)) (node (lf 12819226767) (lf 1941681) (lf 14362001492) (lf 12819226767))) (node (node (lf 6493974569610265067656) (lf 12819325087) (lf 3260715) (lf 6493974569610265067656)) (node (lf 1269787) (lf 15906480269) (lf 10201071640) (lf 1269787)) (node (lf 127005338443943) (lf 14966972575) (lf 109963242962996) (lf 127005338443943)) (node (lf 12148170899) (lf 2023635) (lf 126459138850916) (lf 12148170899)))) (node (node (node (lf 10000343173) (lf 7010591510958326464662) (lf 974951) (lf 10000343173)) (node (lf 83417800140907063963435012) (lf 125907840344261) (lf 3391829) (lf 83417800140907063963435012)) (node (lf 86441664369572614550798358) (lf 14430134419) (lf 10469998620) (lf 86441664369572614550798358)) (node (lf 828759099802157192) (lf 843849) (lf 548928) (lf 828759099802157192))) (node (node (lf 22541666164743) (lf 4362543145) (lf 14020088513050675347548) (lf 22541666164743)) (node (lf 100615582834835) (lf 8486466157489704943750) (lf 3285391) (lf 100615582834835)) (node (lf 53328528777241) (lf 9076798001593970114710) (lf 524323) (lf 53328528777241)) (node (lf 11611185293) (lf 13429720636300764741676) (lf 15435874371) (lf 11611185293))) (node (node (lf 95118293082253) (lf 68723839311901) (lf 3514795) (lf 95118293082253)) (node (lf 10330428900450345598996) (lf 5436448837) (lf 13087408144) (lf 10330428900450345598996)) (node (lf 99517145063557) (lf 1826911) (lf 11274977320) (lf 99517145063557)) (node (lf 35737416605737) (lf 1007735) (lf 1925204) (lf 35737416605737))) (node (node (lf 7674638256168252833928) (lf 12819226783) (lf 3506485) (lf 7674638256168252833928)) (node (lf 120407194837147) (lf 14027448463) (lf 117657945423896) (lf 120407194837147)) (node (lf 127005875364007) (lf 1585320401457250336) (lf 125356405981236) (lf 127005875364007)) (node (lf 1482805) (lf 2056371) (lf 15435915366) (lf 1482805)))) (node (node (node (lf 11074183301) (lf 9076653869361651826838) (lf 2023655) (lf 11074183301)) (node (lf 86321931657349) (lf 918844288368394372) (lf 3359063) (lf 86321931657349)) (node (lf 8191210140627843072142) (lf 12544308438262509879364) (lf 10603724830) (lf 8191210140627843072142)) (node (lf 1532079) (lf 6778593321) (lf 14362001472) (lf 1532079))) (node (node (lf 110511187370119) (lf 101717107974297) (lf 1958079) (lf 110511187370119)) (node (lf 100615582834823) (lf 119311039013063) (lf 3219847) (lf 100615582834823)) (node (lf 53330676293649) (lf 14832853147) (lf 14362001443) (lf 53330676293649)) (node (lf 15906218125) (lf 1958119) (lf 13422461000) (lf 15906218125))) (node (node (lf 87420906365063) (lf 103916332548268) (lf 3408153) (lf 87420906365063)) (node (lf 119307280507029) (lf 7315496973) (lf 125353990062096) (lf 119307280507029)) (node (lf 125905692565637) (lf 53332690001951) (lf 126455112319016) (lf 125905692565637)) (node (lf 11879702697) (lf 1007667) (lf 126458199326806) (lf 11879702697))) (node (node (lf 12013707411) (lf 11806208975238511067168) (lf 3440961) (lf 12013707411)) (node (lf 1286173) (lf 53331750363153) (lf 10201423896) (lf 1286173)) (node (lf 1035927981531652230) (lf 1099008066820260036) (lf 12080611380) (lf 1035927981531652230)) (node (lf 93091568007182266614972436) (lf 9224480056518695862450) (lf 93091568007182266614972436) (lf 93091568007182266614972436))))) (node (node (node (node (lf 1597573) (lf 9002839869819446395028) (lf 8389566565) (lf 1597573)) (node (lf 7748434236364146507923) (lf 1630403) (lf 3162443) (lf 7748434236364146507923)) (node (lf 6936696433977169445004) (lf 14027432081) (lf 10469507100) (lf 6936696433977169445004)) (node (lf 101716168335525) (lf 1892455) (lf 117659958689846) (lf 101716168335525))) (node (node (lf 10134560903) (lf 3825655849) (lf 16577650871) (lf 10134560903)) (node (lf 17044108140563) (lf 127008023060679) (lf 3408225) (lf 17044108140563)) (node (lf 53328528793629) (lf 12618104422856248672326) (lf 125354929586206) (lf 53328528793629)) (node (lf 4094042157) (lf 1007723) (lf 1925184) (lf 4094042157))) (node (node (lf 110511187370117) (lf 12685107355) (lf 3187075) (lf 110511187370117)) (node (lf 118209782145171) (lf 972891882211819656) (lf 3539325) (lf 118209782145171)) (node (lf 88521290514576) (lf 68725718605909) (lf 1015843) (lf 88521290514576)) (node (lf 12819226791) (lf 16040911023) (lf 13422649416) (lf 12819226791))) (node (node (lf 927837191354310790) (lf 11732412989545260630046) (lf 3522847) (lf 927837191354310790)) (node (lf 7969822186296669536392) (lf 15906480325) (lf 92369177608216) (lf 7969822186296669536392)) (node (lf 1368103) (lf 14967038159) (lf 12080119860) (lf 1368103)) (node (lf 11879653521) (lf 2007251) (lf 15435874400) (lf 11879653521)))) (node (node (node (lf 106662426886276) (lf 105015777091751) (lf 7852433461) (lf 106662426886276)) (node (lf 46730922074117) (lf 55531042086981) (lf 3178833) (lf 46730922074117)) (node (lf 1302559) (lf 6107603027) (lf 10469769244) (lf 1302559)) (node (lf 792726454291169416) (lf 1108012517094375590) (lf 12214689846) (lf 792726454291169416))) (node (node (lf 11208417415) (lf 3825639465) (lf 2056411) (lf 11208417415)) (node (lf 47832447049751) (lf 127008023044231) (lf 3359079) (lf 47832447049751)) (node (lf 53328528793617) (lf 9076798002144061571222) (lf 11274616867) (lf 53328528793617)) (node (lf 12685025453) (lf 2056427) (lf 1597536) (lf 12685025453))) (node (node (lf 110512261243017) (lf 68723839311931) (lf 3293443) (lf 110512261243017)) (node (lf 7895918115861830975622) (lf 1695949) (lf 92368640737296) (lf 7895918115861830975622)) (node (lf 99517413531813) (lf 68725718556749) (lf 11274838056) (lf 99517413531813)) (node (lf 1450033) (lf 130857723101360) (lf 15301640276) (lf 1450033))) (node (node (lf 7674566190327676371080) (lf 105015642808479) (lf 3309867) (lf 7674566190327676371080)) (node (lf 50029859676187) (lf 6376005711) (lf 13087473688) (lf 50029859676187)) (node (lf 100616656707719) (lf 1004422578034032798) (lf 12080283700) (lf 100616656707719)) (node (lf 12550856883) (lf 2023603) (lf 15301697636) (lf 12550856883)))) (node (node (node (lf 11074084997) (lf 9076653869361651925158) (lf 974935) (lf 11074084997)) (node (lf 86321931657363) (lf 112713432342661) (lf 3424597) (lf 86321931657363)) (node (lf 86441664369572614550798350) (lf 14698569875) (lf 92369580261406) (lf 86441664369572614550798350)) (node (lf 876591) (lf 843817) (lf 1597504) (lf 876591))) (node (node (lf 22541666164741) (lf 4362543129) (lf 14020088513050675216444) (lf 22541666164741)) (node (lf 118207768879251) (lf 1646665) (lf 3252619) (lf 118207768879251)) (node (lf 53328528777233) (lf 119311441666201) (lf 1597475) (lf 53328528777233)) (node (lf 15906218149) (lf 15906676941) (lf 15436636262) (lf 15906218149))) (node (node (lf 112710479126669) (lf 68723570810909) (lf 3547567) (lf 112710479126669)) (node (lf 10330428900450345598984) (lf 7315529805) (lf 109960827043856) (lf 10330428900450345598984)) (node (lf 125906229469349) (lf 53332690034775) (lf 117659019165736) (lf 125906229469349)) (node (lf 35737416605713) (lf 974931) (lf 1015892) (lf 35737416605713))) (node (node (lf 1204243) (lf 35738222010401) (lf 3522869) (lf 1204243)) (node (lf 102814874558611) (lf 13893165199) (lf 10201333784) (lf 102814874558611)) (node (lf 127005875298439) (lf 1585320401323032608) (lf 126455917625396) (lf 127005875298439)) (node (lf 33538930286613) (lf 1859795) (lf 15772467302) (lf 33538930286613)))) (node (node (node (lf 13221666949) (lf 9076653868811560468630) (lf 2023639) (lf 13221666949)) (node (lf 99516339658901) (lf 1026932878448541828) (lf 3408215) (lf 99516339658901)) (node (lf 8191210140077751713934) (lf 12544200348022960848916) (lf 13087522846) (lf 8191210140077751713934)) (node (lf 1925295) (lf 598057) (lf 786496) (lf 1925295))) (node (node (lf 110512261111943) (lf 101717107875993) (lf 1827007) (lf 110512261111943)) (node (lf 118207768879239) (lf 119310502109321) (lf 3375485) (lf 118207768879239)) (node (lf 88521357631641) (lf 14698569883) (lf 786467) (lf 88521357631641)) (node (lf 1433647) (lf 16040911055) (lf 117661166649416) (lf 1433647))) (node (node (lf 96217938927759) (lf 103916332482716) (lf 3424537) (lf 96217938927759)) (node (lf 119307817394313) (lf 14027432133) (lf 126453501706256) (lf 119307817394313)) (node (lf 125906229436549) (lf 53332689936415) (lf 11275165736) (lf 125906229436549)) (node (lf 11879702673) (lf 679987) (lf 14362173526) (lf 11879702673))) (node (node (lf 14161191059) (lf 11806208974138999439392) (lf 3506497) (lf 14161191059)) (node (lf 33537319477269) (lf 12396576851988690042896) (lf 10201563160) (lf 33537319477269)) (node (lf 1384489) (lf 1099008066820260004) (lf 12214337590) (lf 1384489)) (node (lf 103916265447589) (lf 1024117) (lf 103916265447589) (lf 103916265447589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f611a82250a95 0x85610a83ef0439 0x80610083e90415 0x802105c1e90431) (w 0xca210ec0a302aa 0x6d408345ff861a 0xf6c18e46018366 0x130c2604603886a)) (q (w 0x10d4303c4a70c0b 0xf941c2460986e6 0xfe41c643818702 0xc34190438587de) (w 0x183620f832e8c17 0xfb4199460f8176 0x9042a6432d865a 0x127426484928667))) (q (q (w 0x1846261847a8927 0x1292244c4bd0911 0x12e423944a58992 0x18560bb855c8c27) (w 0x185e21082730431 0x129c30cc4c30929 0x13ac30b84e28c37 0x1276252849c8c3b)) (q (w 0x5c41c744a5864e 0x15fc30fc2a70846 0x16742a685990b46 0x12a625584a88c43) (w 0xcc2311c6170afd 0x12e424b4625854e 0x18a619984ec8c4f 0x53c0ab85f10345)))) (q (q (q (w 0x18b61c985e48c57 0x46225fc4c9097d 0xccc2b34119827e 0x11bc251848c8667) (w 0x68a246c199059a 0x86a1e1c3ab0786 0xaa400744c982de 0x18c60a782008c5f)) (q (w 0xc7e18f83d30645 0x10a2191c4210431 0x183a1e9c4190446 0x10141e9460f86d6) (w 0x152411f856487a7 0x90411e854a8c67 0xb7c16346338c66 0x6b40d14635858a))) (q (q (w 0x11c626184708c6f 0x130e2af823f0b1d 0x18e60b884250721 0x18ee202822d0851) (w 0x68a31ec1690429 0x12ac24c463f84d6 0x18be143862e8c83 0x86a321c4030851)) (q (w 0x190a1f6c3ed07f6 0x108410d4645882e 0x11be23781988c8f 0x652324c1730325) (w 0x147c007464b83c6 0x19361a681028a3f 0x1312327c4270435 0x194621b86138c26))))) (q (q (q (q (w 0x1302329c04d01c5 0x7e2308c27b0c22 0x10cc1fe46138c26 0x194632881f88867) (w 0x112a32ac13109c5 0x12de000846b096e 0x195e22884c1086d 0x181e1bb8607086d)) (q (w 0x68a32cc1ef07f9 0x24c190465b83de 0xdca32ec40f0696 0x186c1b944a5894a) (w 0xc3420d83268cbf 0x18463088436864f 0x118a330c4310345 0x189c262446388ae))) (q (q (w 0x10dc1ed83208cc7 0x115426284990ccb 0x1156239847508a6 0x112e226844b0001) (w 0xc82226c40908a9 0x13141ef8453092e 0x1024226843703f6 0x1156079811a88a7)) (q (w 0x114a239c3130865 0xb6c21a449784a2 0x199e0f482028933 0x125e048822b092d) (w 0x11da334c16d0345 0x12dc0cc445788ae 0x12de0ad866688ef 0xf740fdc44d03f5)))) (q (q (q (w 0x8ac1288091089b 0x10242a68549092e 0x8ac128844c8cd7 0x8ae0488409092e) (w 0x662226c40903f5 0x198c190446b88d6 0x10241ea83d7086a 0x154c0b88582892f)) (q (w 0x122e24582cc8cdb 0x19be12d82590345 0xc741edc3db086d 0x114622884950982) (w 0x7f224ac1b30409 0x6520fec40f0122 0x4d4283440f802a 0x186422e41358276))) (q (q (w 0x111c22280008983 0x111e1a58372888b 0xc821d7c3af0cc1 0x52c0fe44c18982) (w 0xd9422141498292 0x12e422f414b885e 0x117e02a807283fb 0x110a039c1e500e5)) (q (w 0x5c42a644b984da 0x4c428b46618afe 0x95c04981fa8ce3 0x122425041fb8816) (w 0x1b21b0c361059a 0x91c12e44898392 0x5e4135844284bb 0x12e2250c19d0862)))))) (q (q (q (q (q (w 0x72403244318862 0x12e60d9825e80cb 0x19a0fdc35103f5 0xd4419040678392) (w 0x19d61bc838e8ce7 0xcc233bc3c70345 0x19e621380c7062a 0x124e2ff84930641)) (q (w 0x1472260c4c101a5 0x12fc25745ff8c46 0x29405585fe895f 0xc4019821a897f) (w 0x188e1bc838c8bff 0x2840758017040d 0x70c05e817a8cf7 0x39233ec2170432))) (q (q (w 0x12e233fc0e9002a 0x12e61038205048a 0x802079c0f30495 0x13e2340c015002e) (w 0xe5c2e246838736 0x100c2eb4685873e 0xbc0bc468787fe 0x18da344c1c70426)) (q (w 0xac1c74637838a 0x18e031811c8057 0x1a2e18e86630869 0x1a361f283f9040d) (w 0x18fa02fc05f0239 0x57c103463f84e2 0x71c10d468f8822 0x82a0e3c1e90416)))) (q (q (q (w 0xaac1634691884a 0x125624a82068d27 0x15fa124c24907f9 0x120234ac235044e) (w 0x18fc10544818906 0xde41c546978842 0x44608881008d33 0x119a249c30d0925)) (q (w 0x95428244678906 0x954288469b8b26 0x2e430b469d8bf2 0x6d40b1469f83d2) (w 0xb403346a18036 0x196016806480cf 0xaca15ac2870569 0xa1c15842b3850e))) (q (q (w 0xc6614483188563 0xa7214fc285053d 0xea41dd429d850a 0x1a7e11e869e8777) (w 0xa4a1dac3a10769 0xfc32442938502 0x19ce20486728c93 0x2056c0ad097d)) (q (w 0x1124000444f889e 0x112623481988003 0xb320ccc46d0331 0x12ac23042cd890e) (w 0x1196241846488c3 0xb32224c4bb0891 0x12f400042cd8976 0x66625a81988003))))) (q (q (q (q (w 0x1242234c4a30909 0x128c227446d8946 0xa26144800e889f 0x3a142c285001d) (w 0x16e400744838a6e 0xa1e143800e890b 0x3a145c28b001d 0x16cc00744878aa2)) (q (w 0x128e2d5800e8923 0x3a255c597001d 0x16b400744b58b76 0x12f62c0800e8977) (w 0x3a25fc5b7001d 0x16bc00744ef89de 0x15462b5800e8a6f 0xb4a007c4d5001d))) (q (q (w 0x1c169400d801a 0x2e00582d2800f 0xb4e05e80b50955 0x13561cf839b0b85) (w 0x81c24a801702c5 0x1606212838e8ad7 0xee412f459782e2 0x804103837f03d6)) (q (w 0x16ae0ab84110d1a 0x19240c881ad02c9 0x18fc191416582e6 0x100c20085ce8b5b) (w 0x149c1cc85208b5f 0x19b4212821a8b67 0xe4c25185c503e2 0x160a2dbc20d0732)))) (q (q (q (w 0x16f22dcc58b0732 0x15d22ddc5cf0732 0x15d2324c401080a 0x172a336c56d0732) (w 0x18da346c5f30732 0x64c0c8821704d6 0x5c421083bd070a 0x1a961de83848d47)) (q (w 0x1a9e05e80b5090d 0x1aa605e80b50aa1 0xef4355c1710719 0x80a356c42106f2) (w 0x1a8408646af803a 0xf7422646b18402 0xd641b9444d88a6 0x3ce0f580f286b3))) (q (q (w 0x7b418a80c5010d 0xd62062c09b01e2 0x29c06a44538686 0x34255408b8116) (w 0x1d2053c0070016 0x35a021c0530086 0xdda01ac0350152 0xe9c21a40a98692)) (q (w 0x1ad61b4832c8d67 0xc72216c42d086d 0x123a140c2830502 0x1aca141c2ff059a) (w 0x69c21d42cd8742 0x10b6127842c834f 0xde01b808f01b1 0xef4047c2a70715))))))) (q (q (q (q (q (q (w 0x93c131827a81b3 0x69e0d581a6891f 0xe420d5c3bd0885 0x29a359c41f077a) (w 0xa9c35940a78b4e 0x1ae600682868d6f 0xb5616a82d70c05 0xdc01a808b08ed)) (q (w 0x7442408463091e 0xbbc24646bb83aa 0xdcc229842d05aa 0x126c25684c706ee) (w 0xd240ea81d10d76 0x110c34483348d77 0x1aec293836b0d7b 0xe2c1f883f70be6))) (q (q (w 0x17bc0bf86b3077a 0x16bc21185b10a82 0x17b415385a10b9e 0x1aee1cd84d5072e) (w 0x22c132825308ed 0x9fc2478037006a 0x12b4240846304fa 0x149c2f9834906e6)) (q (w 0xfdc35e835506d6 0x1acc1de838b07e2 0x16c42a085ef02fe 0xa9c2e786bb0846) (w 0x168426a83970bda 0x4ec2d044778736 0xe3223bc39b08ee 0x5d41c645b1877a)))) (q (q (q (w 0xe6c2ed46bb8782 0x11e4133447788ee 0xcd41fb838a84cf 0x110a23cc2a7077a) (w 0xe2c34486bf87e2 0x108c1de86b308f2 0xc3c18e46c1854e 0xc741bd8434861f)) (q (w 0x112a361c6190c0a 0xd601a808b006e 0x22e1a682550c21 0xdca225c0cb0c2d) (w 0xd341b946118692 0x1b1e1a485928d8b 0x1ae615182a90d71 0xcb214bc2970591))) (q (q (w 0xa7c16246c9854e 0x72c0bc429f8c6a 0xc7a0bcc38f0716 0x6416041cb8c36) (w 0x186c1904635858e 0x1abc102461b86e6 0xaa4066832c8d5f 0x112e0f4844a8d97)) (q (w 0xed414984690965 0xecc14786028527 0x11a63028619080e 0x142a301c271042d) (w 0x1aca1a6c349069a 0xcaa285c2a702e2 0xef41c546b386c6 0x36620f80d88d9b))))) (q (q (q (q (w 0x10a41ea83d70d85 0x129a368c47b0d9f 0x105421446cf8d9e 0xd7420f85568da7) (w 0x1a3c353820a8dab 0x12e620881e90972 0x156a30ac3950c29 0x1b662a986d78732)) (q (w 0x39a015c0290055 0x1b6e353821b0052 0x12761b9849d0651 0xcba36ec3310aad) (w 0xd742ab86df8182 0x10407546e186aa 0x4bc28184cf013a 0x1a9c05c8517024e))) (q (q (w 0x8b42a646e38242 0x1b9e01e82888dcb 0xc3420b835d0939 0x2e437185570a2e) (w 0xc3a371c0a50182 0x11bc246844f0522 0x10b4011805900b6 0x18142348117022a)) (q (w 0x129c07684670c32 0x1dc04381a5095a 0x1b84243816306e6 0x145c26786810402) (w 0x51413080290cde 0x71c0738121027e 0x1b8c07282190436 0xfa42b183490bfa)))) (q (q (q (w 0x14bc2b083e107ce 0x27c2ac855f0a9e 0x88437285490a9a 0x155a011c55b081a) (w 0x1661aa835d065e 0x39c2b581e90bf9 0x1b942a4854d013e 0x8e2aa80230442)) (q (w 0x1b8c02dc3490ac5 0x15542ac80230bfa 0x1a9a011c2210a9a 0x27c2fe81e90d1e) (w 0x88437285490a9a 0x125434b40778046 0x158403b85fd03d2 0x1044110854d013e))) (q (q (w 0x8e37285490046 0x1b5402c83150aad 0x104243407786ba 0x51c02080e681db) (w 0xcb208ac67f0142 0x1dc2ab82890bfe 0x1661aa835d00b2 0xc84185830d0db9)) (q (w 0x1de36d85ff0112 0x13425c85b70ab5 0x26407280e7028e 0x129c30c8077090e) (w 0x100c09c8059088e 0x1b8c08a851703d2 0x10842ac85030696 0x152411085fd0d3e)))))) (q (q (q (q (q (w 0x8e01185550dca 0x153202cc3930ab9 0x1a7c2fe40238046 0x1b342ae40778a9a) (w 0x105c25283930542 0xd7403b8516822b 0xcdc2ab855900ef 0x2e433841178046)) (q (w 0xc342ac85fd093a 0xcdc2ab84170aaa 0x45c2a680a50046 0x45e023822101c2) (w 0x43c0b1c309028d 0x3f42a682250162 0xb0c22d8459012a 0xa3403c8001088a))) (q (q (w 0x9430c831d0642 0xdcc25284a70542 0x3442a7852f093a 0x105c2aa830d0806) (w 0x8c0fa83370aae 0x48402380110ab2 0x155c2ac8077022e 0x156402d8023066e)) (q (w 0x16c2aa40118aaa 0x3f40b1405b8ab2 0x11640588095021e 0x422282c308b6) (w 0xc84146801300f2 0xa840128619063a 0x12741b984a5094e 0x100c2ac854f0a5e)))) (q (q (q (w 0x60908417061a 0x155c1ae869f0a2d 0x34406f8000804b 0x619b85570aaa) (w 0xf9420881150ab5 0x15842108697092a 0x134267813d03d2 0x1a9c012800101c2)) (q (w 0x16c2a685fd044a 0x155c2aa830d0022 0x156401181f5066e 0x941b940018442) (w 0x186425385fd0272 0x27c281834b0642 0x155c18684030ab2 0x40448555066e))) (q (q (w 0x1522000c54d0046 0xce2000c0010dca 0x56c1bf40118182 0xde41bf40258772) (w 0xe542ad855d0822 0x68c0dd81b30732 0x121a02dc561048a 0x81435780990c2a)) (q (w 0x104436b407783d2 0x82c10d805b00ee 0x10842a481e9038e 0x88411685fd0022) (w 0x153400085530046 0x46017817a8003 0x12da011c2370a99 0x28c347405b84b6))))) (q (q (q (q (w 0x401184e680ef 0x94c0d3827e8003 0x105c11484288047 0x100c118842880f3) (w 0xd242048280812b 0x37e1ff84288163 0x2bc1ae81270939 0x3f620c8428815f)) (q (w 0x8a4087c41901bd 0x45e11280fc822b 0xa941c5416387fe 0xa0620e81a7878a) (w 0xa4612081570401 0x23a152c2250851 0x13c073430b8846 0x10362118624861f))) (q (q (w 0x1116201822901f9 0xdca223c1430ca5 0xbc198444f8262 0x3f620180fc88b3) (w 0xb1a22dc3790705 0xa9c1c84467809e 0xc5420644698846 0xc1c02b807488df)) (q (w 0x12de0a68380860f 0xdca25cc13904f5 0xd74252454f86ba 0xc4c1b1832e8ad7) (w 0x17f6189832e8b6f 0x18ea30ac1f10435 0x5c40c84625882e 0x19fe01e80e88ce3)))) (q (q (q (w 0x87a353c4050851 0x105c21446d5884e 0x1b6e0b8821a8daf 0x1b760f48411040d) (w 0x10440ab8099040d 0x5860da81608dc3 0x87a371c2370851 0x1b72372c42104e6)) (q (w 0x642374c23b02ae 0x9b407946eb8092 0xf84122821681e7 0x81c0d7866f04be) (w 0x85a12fc1e90402 0x49c32f46ed884a 0xe2a32ec34b0cba 0x109432c465f883a))) (q (q (w 0xe4620e83908cb3 0xde42cb46ef877a 0x4f409884cc8de3 0x195609d86548de7) (w 0x68a228c34908a1 0xc4c35946f5848a 0xa9c33a46b3883e 0x14bc37485408ceb)) (q (w 0x1a3a37bc3970726 0x2f405a84830142 0xa341c046f983d2 0x1bf606083308df7) (w 0x120a264c0cd0991 0x1b8410d80a102de 0x1b860f486f90dd2 0x1be60b780bd0435)))))))) (q (q (q (q (q (q (q (w 0x1bfe05e80b50905 0x19c4380c3930a85 0x150437f8155008a 0x1bfe11d84210dc2) (w 0x1bfc10d81710e01 0x1084370854103d2 0x1b4413d46e18476 0x100c11b813304aa)) (q (w 0x1b8c29a425586a2 0x1394368c53b0806 0x5c42a184150dc2 0x1bfe11d81e90436) (w 0x1c060aa80150321 0x9c0c8814f0c7d 0x151410987010906 0x1b8a380c07b0476))) (q (q (w 0x14ec2018535082a 0x1c0410b81710a86 0x139411d81e90dfe 0x150a37fc4210dc2) (w 0x10a237bc1710dee 0x1bfc37485410802 0x1b842728417046e 0x120c0aa818c8803)) (q (w 0x71c10b80c7038a 0x109c11d84c902d2 0x97c0c646e183d2 0x86c063848302aa) (w 0x8ec26486ff0a8a 0x1bdc37081e9084e 0x14d437f84010a7a 0x10060ba862284bf)))) (q (q (q (w 0x180a241c4030a75 0x14f22a2c42502ea 0x362301c41701b2 0x1b862a0862386f2) (w 0xde430184830851 0xe5c2a1839b0a82 0x97c297839f0a72 0x120c11a85348907)) (q (w 0xff212fc25f0a5e 0xfec1034483875e 0x23e1bc808e8c07 0xcd237bc2e70539) (w 0x182a37fc44307e6 0x43c2a3460b8692 0x14d412f8533044a 0x1c0617e837684bf))) (q (q (w 0x10a2381c1510329 0x1c1612f85310816 0x14d2383c1ef042d 0x14c43828709845a) (w 0x13c19c470584be 0x14c2072c0e501c2 0x151a19cc25f0c76 0x109420047058e0a)) (q (w 0x1c2e20b87048803 0x11ba386c3790c3d 0x8c4353446f816e 0x14e4285852e8e1f) (w 0x1c2c29e83990736 0x1c4e35685408e23 0x150a206c3370819 0x10541cc85330e26))))) (q (q (q (q (w 0x14c420284290832 0xe7c297871384be 0xc841a485468e2b 0x10a423a83d70c82) (w 0x14fc29d80910292 0x1c5429c833709ca 0x14c4202870b0a7a 0x97c298870904be)) (q (w 0x14d420a83388293 0xfb419cc1710a86 0x1c2c29e80c1047e 0x1c4c30f853888eb) (w 0x8c436884150a86 0x14c41fb847509ca 0x11d6385853d04be 0x1c4429c870d0a81))) (q (q (w 0x1b4420a85430e26 0x14c4118870b0a7a 0xce410a453584be 0x30411f860d087e) (w 0x14f423a853509ca 0x14c20a4c1490e16 0x524299825f07a6 0xe6c37085388293)) (q (w 0x14bc385853d073e 0x1c1420a85430292 0x97e19b846e8293 0x132202dc41100b5) (w 0x107c23c4339884e 0x5960018164887f 0xb52045c1390115 0x107c35e42d58812)))) (q (q (q (w 0x11d620386ce88df 0x20d5c41d0355 0xfc0b24479846a 0xb561a782d482cb) (w 0xa7e162801f053d 0x13261cb839b0bd9 0x12ca272c5af0851 0x198c339446d88da)) (q (w 0x10241ee83df086e 0xec0b7819087bf 0x107c18983348967 0xd3c24c831c8a5f) (w 0x3921a7c6050c32 0x10642c340e58482 0x4dc2804499882e 0x4bc2654137899a))) (q (q (w 0x19da093c137024e 0x94c21b41378756 0x7340dc86f48a63 0x46c08c81090216) (w 0x4660a4846a8217 0x6620dcc1490891 0x52424641998292 0xd60a48034839b)) (q (w 0x64a0a4c33b06dd 0x163219dc03b02de 0x164a1b7c58b0726 0x732224c4ff047e) (w 0x86a0ebc28303ae 0x6b41e7446b870a 0xd0c30d448d836e 0x4e4362434386ae)))))) (q (q (q (q (q (w 0x14ce1c984fa86af 0xc5421380c7065d 0x14e611e81c68a6b 0x199a0aec15d0701) (w 0xcdc329453b8476 0x16b40b4865a8a7b 0x8f4347453f842a 0x109436d45418142)) (q (w 0x113e1a4844e8a87 0xe2a2a3c4250d55 0x86a306c38d0066 0x1ec075461f8182) (w 0x4410c464181d2 0x25c1434011842e 0x2760a280e3013a 0xdfa071c1170b21))) (q (q (w 0x6840cf85f10c56 0x151a0cfc3ad0752 0xcba0d0c3ad0756 0x7a410b43a987da) (w 0x17c4208819e87db 0x1140aa8190833f 0x164602682c68a8f 0x16420e6c2530399)) (q (w 0x4ec13e4591866e 0x10ac1a384348be3 0x10ae05d832c868f 0x15ea22cc03308b1) (w 0x10a423c822d033e 0x15ee1a4822a833f 0x82a0dcc1b90961 0x19408e44b18476)))) (q (q (q (w 0xaee15d838080cb 0x1782187c337061d 0x17dc2e4830b0dae 0x158423c8397073e) (w 0xc2e20183ad0756 0x17dc20a8393033d 0x38c18584030342 0x38e2ea85a70806)) (q (w 0x14920cfc6170a31 0x1a5a0d0c5890d3e 0x1ac2185c0e3047a 0x8f432343ab84b6) (w 0x15860bb838e875b 0x169e27f823d0b25 0x197a2e4c1e90759 0x18fa2eac3bd06f2))) (q (q (w 0x99408c45e181c6 0x6c0b045f784c6 0x10741bc85b08037 0x18ae05e84b482c3) (w 0x1a3c24a8697016a 0x164c2d3841103d2 0x38c2be84ff0be6 0x6860d084f68b4f)) (q (w 0x68a31fc37906f9 0x38c33741a381c6 0x18de07186368ca7 0x16b232dc0e30d2d) (w 0x38c35145ad81c6 0x1e07180068cc7 0x32005c0e30015 0x38c35c400d81c6))))) (q (q (q (q (w 0x42e071810a8cdf 0x14fa334c0e30cd1 0xb342fd40e381c6 0x6860d08572859b) (w 0x14fe282869f0a01 0x19ce0a983b906fd 0x19de0a983b90701 0x1a5e003800d090d)) (q (w 0x110a351c2750345 0xf0e1fa81eb0786 0x10ea010c0530041 0xf740fc46ab84a2) (w 0x24427c43dd886e 0x8dc11284ea8123 0x68c13a80628d73 0x10440ab845a80c7))) (q (q (w 0xeae02d83aa84eb 0x9c42f086530c61 0xeb60b783ac88b7 0x14ee20881570a75) (w 0x9a613782690345 0x29a071c5e101c5 0x2b2053c36506da 0x42a056c4ed03d2)) (q (w 0x7a41d640f181e2 0xeb631585928217 0x1a5a315c1f10a85 0x7a42a146318016) (w 0x2ce05980f08d2f 0x14da078c4250a71 0x18f235ec0c30192 0x11540d1426f84de)))) (q (q (q (w 0x6bc2f0463d84d2 0x1b1621082170316 0x3ca1e0c3c10719 0x1c02079c1a3075e) (w 0x4c424e43af827a 0xec25a46cf86ba 0x1bdc1bf46d1808a 0x27c32982008db7)) (q (w 0x2be20d80ae8dc3 0xe0c1bf801f0ded 0xfac1f782070837 0x1276095849c8deb) (w 0x26e25e809b0a09 0xe0224ec35d0939 0xad237bc3b7052a 0xad616282c905e2))) (q (q (w 0xa1a178c6270639 0x70c0be45ff8bfe 0x70e0ca819102fb 0x11520dcc1b90769) (w 0x4dc1c2445584da 0xe0a09bc6ed03de 0xe3a380c29902be 0xe6c2f24705805e)) (q (w 0xd7432e47098ab2 0x1e620180788cbb 0x10740d186690781 0x1c2e0a9864a8cd3) (w 0x143a235c42508d5 0x9b4351470d8266 0x1a8e23d827884db 0x1002318c3650c61))))))) (q (q (q (q (q (q (w 0xcfc18c43c7878e 0x7bc32c824b010a 0x92e1b1852e810b 0x1502047c423011d) (w 0x8ec34b433f83d2 0x12ce11f84b28a5f 0x151a19dc23f0675 0x104438045418482)) (q (w 0xea621383a88a8f 0x1aaa079c65301e5 0x102422846598816 0xf7e1a883de88a3) (w 0xf0a1a7c409069d 0x8ec22d43c387de 0x116e1f086f487df 0x37a188c3110685))) (q (q (w 0x25c0594343882e 0x2ae055849c8167 0x17e134805f0c79 0x46a24ec13301a9) (w 0x4ec27040f581ea 0x234288411b8272 0x1642ad408d89f6 0xe5c2f340598992)) (q (w 0xe5c27d44e18ab2 0x1a0c273463d89ce 0x1a5e26a86d88d07 0x1aae1f583f90431) (w 0x15d62ba83930aed 0x179a36cc23f01c5 0x8dc274462d8c5a 0x192e027864a8deb)))) (q (q (q (w 0x8fc354870b0db1 0x1c2e20b82a48e03 0x1712299c53309f1 0x17b2388c3990726) (w 0x170e38885c3072a 0x2c00680070515 0xfe40f786688e27 0x19a60b885e10dda)) (q (w 0x1bd6214822d0de9 0x47238ac4050add 0x664133406180c2 0x7160e281a28333) (w 0x99e14582870b2d 0x84413481510ce1 0x84606480c304ce 0x18aa2cbc4170e1d))) (q (q (w 0x1ba315c23f016a 0xbcc005406f80ba 0x8dc2b342f385be 0xe4c2e747178462) (w 0x153e098854e8e33 0x16820efc1df0345 0xb7c1be471b8732 0xe4c2d042df85c6)) (q (w 0xe642cc42e38b46 0xe542b6437d8b42 0x13c238fc5770e3b 0xc0c0034721872a) (w 0x10941f643018602 0x19a21f6c1710476 0xec29b4723847e 0x4e409e84ca8e4b))))) (q (q (q (q (w 0x76c244818a8997 0x51402981550dc2 0x177a0c5c2410096 0x163c2fa85c70a16) (w 0x30420641db8abe 0x1c9e1a485d2881b 0x171a394c5fb059a 0x1ab4047855f073e)) (q (w 0x1b14100455f877a 0x7a40b881550476 0x8ce11984768e57 0x17ba396c4030ba5) (w 0x163c2ef85f50abe 0xe6c1cc81da8abf 0x12438141db8abe 0x171e1ca85c68abf))) (q (q (w 0x8dc289808b0bf5 0x82c2d2805b04c2 0x1b4a02dc3a70cb6 0x16c2bc82310e5a) (w 0x17ba02dc72d084e 0x16e02d808b8726 0x1ca2289c4150e1d 0x29406a845d0c0a)) (q (w 0x224065852b0256 0x7a434785d30806 0x35606380cd090a 0x15e406a82370b49) (w 0x37c2fd40d58a26 0x16c06a808a81bf 0x76c2ef858f0bd2 0x105411080de80b7)))) (q (q (q (w 0x16e27e81db00b6 0x18ea045c3970985 0x12bc16640d5882a 0xa840b383490712) (w 0xe8c19683a90ba6 0x10542fd80c1074a 0x4c4393860881bf 0x14ac2d283a70742)) (q (w 0x1cb406f835506d6 0x171a06fc5e90bf6 0x16c04580df066e 0x16e2ef858f03b6) (w 0xa12045c3bf0d31 0x4f41ba40df8c6a 0x16fc1cc85da82cf 0x13c41cc84f883b7))) (q (q (w 0x8dc114857e859b 0xdd621386fc8453 0x10ea1c4c4030e29 0x197a1d1c43907a2) (w 0x5821d2c3c5055a 0xa0a019c5d50066 0xf5c21441d383a6 0xe9e2538619063a)) (q (w 0x99a067c07b019d 0x5c40c884b3008a 0x1c921d4c62b047e 0x116406f43bf808a) (w 0x108c12f83370582 0xbe437f40df854e 0xda408e841f05ee 0x72e0e583708583)))))) (q (q (q (q (q (w 0xbde1ff84970851 0x10a217cc0cb0dc9 0x32c02f43698e2e 0xf4611c847680bf) (w 0x12ec05080450e55 0x10e6297862b017a 0x177437483930bb5 0x161c11685710872)) (q (w 0x11e411b84f5044a 0x51c02581948873 0x3940a781e30dc2 0x2d404c85ad0a72) (w 0x39634f842103d2 0x108407286f90975 0x2f408540e583d2 0x13d405084388217))) (q (q (w 0x3941168571046e 0x8dc27a84790442 0x8b42b882250b0e 0x2d405e84ba81cb) (w 0x11c430283dc8873 0x22e156808a87bb 0xbd603a82f500d9 0xc3a21dc70502f1)) (q (w 0xde42c044598482 0x1ec040810688e3 0x3ee19e80fa8103 0x432059c13f0165) (w 0xa1a084c10904ba 0x17c203ec01d00fa 0xd408c85f703a2 0x118c302848f0046)))) (q (q (q (w 0x146425684a70902 0x15a41aa836b0c22 0x8e1a4813b0af2 0xb6c21483d50869) (w 0x102416a8377074e 0x2dc198425d8692 0x19bc151800685ab 0x1024186861a874f)) (q (w 0xe7c2b644778692 0x11ec1ea8656890b 0x22e211808a892f 0x1b7a257c3b70c7d) (w 0x130e19b84bb884e 0x111a27ec2d106a5 0x11c37344478176 0xe601c806e8a27))) (q (q (w 0x86a02fc14100bd 0x1be21381f1018e 0x2ae1a4830d0155 0x17c413f82650399) (w 0x7120e6c13b091e 0x16c20e2c245035e 0x1582132c3e507c2 0x10ca1f0c4250556)) (q (w 0x17840424433862e 0xde4212821f048a 0xfcc0cd841103d2 0x812295c083062a) (w 0x83e0f48245041e 0xb9c14e81a70019 0x1a440ff838306fe 0x10441bc8425010a))))) (q (q (q (q (w 0x20c18a83f3000a 0x83c2954005862e 0x120c208807f000a 0x1044212837903d2) (w 0x32002c19b033a 0x106c1fe8281085e 0xb9c0dd820900fe 0x68c0ad838306fe)) (q (w 0x7a41bc842502ea 0xff2041c0050822 0x1ec03f821f0882 0x20c1c6841103d2) (w 0x82203fc42506f2 0x10440ad837f0376 0x20c1e381a28107 0x7a41bc800500fe))) (q (q (w 0x68c18c8248800b 0x106c1dc82d10412 0x57c2a3837f0562 0x5dc14384110006) (w 0x10941c6838b0802 0xef400281e906f2 0x106c1f0828480ff 0x56c0418383003e)) (q (w 0x1420881e906f2 0x9620880248107 0x21621282af0ac1 0x5d61bc84250d99) (w 0x1c23986bb0345 0xa1c0af83830536 0x10440f484250106 0xab41bc8085000a)))) (q (q (q (w 0x13b2002c07f02ea 0x12542d6407f88f2 0x4b4292408383d2 0x24c1ef408589b6) (w 0x7bc31b409383f6 0xa1c14282c482bf 0xe340b6865282eb 0x106c22d82910b56)) (q (w 0x9041bc841102ae 0x69e1598330833b 0xb520ddc0c10871 0x10241a341fb862a) (w 0x24e12b809283ff 0x74a107c40b07b9 0x17e20cbc1d7032e 0x149a0e9c5cb072a))) (q (q (w 0x17ca0ebc5290726 0x163210fc5f90726 0x12da124c583072a 0xc6c32c820f0762) (w 0x83e1288605051a 0x6c08481b30219 0x95e14a84ae8037 0x1c1a148c3970bf1)) (q (w 0xe6c2b1429b8bc2 0xe54288429d8be6 0x55c36d42af8a12 0xac61bc841104ea) (w 0xace2e5839f0ac5 0xb462c180050ad9 0xe7c2a580050a91 0xf2c0ca42d185a2))))))))) (q (q (q (q (q (q (q (q (w 0xac40ce837f0032 0xde4208827502ae 0xdd425e419d8482 0xe0a13ac2870512) (w 0x108c33a42b18532 0x3e405b808685ab 0x3e633981a2810f 0x3e2173c0cd0da9)) (q (w 0x24a07cc3f903de 0x4fc07a4317845a 0xcdc36440f586ca 0x111a18cc36b0176) (w 0x8dc2d4431b866e 0xcc620b84030852 0x100c1a3c70b0b51 0x12d21bac59306cb))) (q (q (w 0xf1e08580a10132 0x12cc19d81ad01c5 0x38e10684b5075a 0xad40f180dd0db1) (w 0x7c1d4819503a6 0x1b440718003003a 0x145432e852c803b 0x2d40f880970c2e)) (q (w 0xdd41e3857d003a 0x13fc2f5830d064a 0xd1c224401d8662 0xcc4201801d056b) (w 0xcc420182b4803b 0xea432581d2856b 0x38c315821e8677 0x38e19d815102a6)))) (q (q (q (w 0x17e41c9863b0b4d 0xd942c980e30e46 0xcc427f84170b52 0x10a200ec2b5003a) (w 0x105c00e85a908f2 0x3dc083401d8806 0x7406c85e281c7 0x17e41bc82b30bae)) (q (w 0x3de14e8563072e 0x175a14ec2a70b21 0x12d2159c5e3003a 0x17fa15ac0bf016e) (w 0xcc60f480a10132 0x676346819d03a5 0xd2c17d828d0395 0x13c2f582c7058a))) (q (q (w 0xd5404f85150112 0x26425a82a9065a 0x178c05082b5066e 0x51a0e5c5d7003a) (w 0x5b423386e100d6 0x70c2a08195054e 0x30405f82b502aa 0x72c22c80eb0176)) (q (w 0x742f18337009e 0x180a035c2410bae 0x1ac0ce41c387ce 0x2fc19b867e80d7) (w 0x72e0f4864e833b 0x3da15ac35f0915 0x142ee406b80d6 0x6f417683ba81ef))))) (q (q (q (q (w 0x77e0f281de837b 0x276154804d0139 0xe9c2a88303052d 0x17f418a85130552) (w 0x13f214bc32f065a 0x54437542ed859e 0x1ce02a807282a3 0xea207cc3e901f1)) (q (w 0x1a94323432d82a6 0x640ae432f82e2 0x7840d882bb00a2 0x54c196818d0ce2) (w 0x5c437880310cd2 0x146197866d0033 0x31c2b8841706d1 0x544354855109d2))) (q (q (w 0x192402881650cd2 0x660b8832f0032 0x88428586d70ae1 0x6600c857d07fe) (w 0x19b2028c2210dad 0x6600c817102c2 0x15242b382350dad 0x15f41ff85710032)) (q (w 0x8d401184e882a3 0xfdc2b98567081a 0x642a486c101b2 0x12142be83890ade) (w 0x660a880190a92 0x642bb84150de9 0x19dc36c40238806 0xc3c044831f051a)))) (q (q (q (w 0x10a411084790aea 0x105422784a70c32 0xd2420180190aee 0x54606085730afa) (w 0xcdc0a88355052d 0x105437a84270182 0x1c7420180190aee 0x157a0a8c0190aee)) (q (w 0x13c36c870103c6 0x1b3c27480a50c66 0x15cc1a485490156 0xc3438f83970aea) (w 0x8340a88571003a 0x2ae00c8577082a 0x18cc13780f9033d 0x2e41cb85750a92))) (q (q (w 0x146400c8577041a 0x159c2b780230156 0x8e1db83ce8033 0x15f408782250acd) (w 0x82a00cc0190aca 0x3da055c33f0376 0x9207bc499082a 0xd2c2eb402586f2)) (q (w 0x54620b85da81f3 0x57600c80050b41 0xa4a0b2c3490641 0x107c2db419f85b6) (w 0x105c20a85dc8377 0xbfc23683b48417 0x1ac27f426f85ae 0xa5e2bd84ea80d7)))))) (q (q (q (q (q (w 0x63216bc4330019 0x41a0d7c1af0366 0x102430541b381f6 0x2ec35a42db803a) (w 0xe60a1803885ff 0xb12187c02b0d25 0xb5a015c2ab0056 0xd2418e41f383e6)) (q (w 0x408742d7861a 0xcb632285568643 0x62197c36d0c61 0xdb4030433b8d5e) (w 0xa8e15182fe80c3 0x6217fc6290031 0x944226409f813e 0x47c082811c868f))) (q (q (w 0x4760f68018820b 0x102424d84c70cc9 0x7b4232810283db 0x96c00c410386a2) (w 0x53e0a7801884b7 0x62101c2030031 0x81400c4207840e 0x8261048018840b)) (q (w 0x62100c2010031 0x28c00c421d843a 0x26604c80188147 0x62050c0a10031) (w 0x90400c434b8822 0x5560aa80188483 0x6211dc23b0031 0x7a400c423d847a)))) (q (q (q (w 0x7ae0f5801883d3 0x6212cc2590031 0x56c00c415782ae 0xd96333801882b7) (w 0x621b4c1f50cd5 0x1a0400c436d8ca6 0xe2634f801886eb 0x621d4c4950031)) (q (w 0x71c00c43ad8cb6 0xed633d8018838f 0x62062c0c50031 0x112c00c43bb8d62) (w 0x1de03b8018878f 0x621e5c6e90031 0x14e400c43dd8dba 0xcfe19f801887bf))) (q (q (w 0x621f0c4b10031 0x172400c430b8616 0xfce348801887cf 0x621e1c3c30031) (w 0x14bc00c40ad815a 0x3c6078801887fb 0x62079c0f30031 0xeac00c440b8a76)) (q (w 0xfbe1f780188757 0x62208c53f0031 0x26c00c44258dc2 0xfb61f680188137) (w 0x4220c5c18b0031 0x42c00c410983ea 0x1600280188217 0x6200dc1f50035))))) (q (q (q (q (w 0x72c00c40838106 0x70e0e180188397 0x620fac3310031 0x3dc00c40ab8156) (w 0x1ae035801881ef 0x173200cc0250031 0xde415840258c86 0xfdc23783908563)) (q (w 0xe941e2863907e2 0xfb2156c2ad06ce 0x964104433187de 0xdac215425983d6) (w 0x99c0d78374874b 0x30c06482690422 0x5c411d83fd07da 0x2841208200835f))) (q (q (w 0x99e00283d08423 0x432134c2a70c71 0xa4c0ff410d8366 0xb9408441b38596) (w 0xedc02b81e50702 0x83c2284057860e 0x4261a4834704a2 0x9607280f70049)) (q (w 0x167207bc11d0409 0xf4c2c94025804a 0x7fe11c800083cb 0x83e1dc815b0701) (w 0xcbc13683c90885 0xfac35f42938a2e 0x1fe0ff807e8597 0x34c110808907b9)))) (q (q (q (w 0x142ae40d381ae 0x7fe0ad820881af 0x1d20b3c2fd02cd 0x121a01cc03901da) (w 0xe4029805500c6 0x2ec059845503be 0x100c369403986d6 0x1d62aa800100c7)) (q (w 0x14059c10f0a95 0xd24000822b01db 0x15642a6822b8aaa 0x1d42ae84e70ac6) (w 0x129c08482d085cb 0x154c0008167021e 0xbec01c41678aaa 0x1b5c0a285170aae))) (q (q (w 0x129c281844f06e2 0x152c00281090126 0xd240b384cf0642 0x42a685630ab2) (w 0x155403a855d0806 0x1b5c2ab403985ca 0x15540b3c4030002 0x2433c817885a3)) (q (w 0xc0431a40098846 0xac179830e82f3 0xde40048179090e 0x26153808f0846) (w 0xcdc273822b0ac5 0xb442ac854d0012 0xae03a855d0072 0x10bc12586890355))))))) (q (q (q (q (q (q (w 0xb54153802b06c6 0x1d42ae803905a2 0x18842bd85628057 0x10ec273820d000a) (w 0xc4c1958335066e 0xe1c19283550aaa 0xa9c15b842306f2 0xda407640398ab2)) (q (w 0xcdc27385630692 0x42ac80390012 0xc72004c5550056 0x68c31383b90df6) (w 0x10dc250801b098a 0x133c1ea83d7028a 0x140c04483af0852 0x9441a384e7094e))) (q (q (w 0x10042bd81090126 0xac1aa8001000a 0x158c1a485530806 0xef41c6860d0aaa) (w 0x405983790a9a 0x15642b180090846 0x6e03a855c8013 0x65c0e640098012)) (q (w 0x155400481668057 0xbac1dc82928013 0x181c1c083e30262 0x53415c828d0706) (w 0x115c31381f9063a 0x157426384c506f2 0xf541eb8415086e 0x154c128840907b2)))) (q (q (q (w 0x241a085590aaa 0x102421440098002 0xe420980088073 0x262aa80010a9a) (w 0x106420a80d70a95 0x420480090852 0x1572004c5630aaa 0x421484150c46)) (q (w 0xcb42aa84030012 0x37a004c5550002 0xd9c1fb87130606 0x1b0435986ef01b2) (w 0x2402c82a7066e 0xd54360801a8073 0x156c1a484750c22 0x15542a6813b0012))) (q (q (w 0xe427385630002 0x224104401b8ab2 0x6c00486968073 0x62aa8001065a) (w 0x1c8415d82bf0cf1 0x6540d186770772 0x102c0ab8245038a 0x8642a184fb0a66)) (q (w 0x8b421381c703d2 0x13b411086b900fe 0xf2c0e2840e8013 0x13bc0aa85330816) (w 0x109c19c82190012 0x8b40f4807f0a86 0x2627686b90442 0x1864253854f0c39))))) (q (q (q (q (w 0x7427b83490c16 0x7a411282210806 0x22427986b9045a 0x14cc11686b90796) (w 0x8842a1800909ea 0x1ae411681e900fe 0x1b3c271400989da 0x13dc2998349035e)) (q (w 0x6e20b801d061a 0x14cc27881710dd5 0x13bc0aa84f90732 0x6c0728339018e) (w 0x8b40f4807f0442 0x2405284ed0d72 0x9c0c8401b89e6 0xf340ca402782de))) (q (q (w 0x13bc00f80150702 0xf2c0ab807b004e 0x1ae411080090036 0x26276822d00fe) (w 0xbda00ac40b0001 0x1b1c2c2401b8692 0xd3407c8514803f 0xf541eb868a804f)) (q (w 0x65400040598806 0x1ee113842880eb 0xe642e0407f8832 0x17041ca85e6811f) (w 0xf941fc82048167 0x35e0ab8000818f 0x3b604c811d040d 0x69a07bc09901ed)))) (q (q (q (w 0x39c00b80470386 0x72001c0a10006 0xfd4102401785ae 0x48c26d40f987c6) (w 0x47609385250a1e 0x201dc03b0001 0x97c0ba41238322 0x58c2cf4127866e)) (q (w 0x16240b3c5eb02af 0xef4134808e82eb 0x23e0ba86ad0bca 0x18ac11f83bf0cc5) (w 0x1b8c27b417982ea 0x23c2ec841702f2 0x167c0ba86ad0b5e 0x23c1bc8708811f))) (q (q (w 0x85c0b4836c811f 0x1b20bac23b03d2 0x72428f80530082 0x19f410b80bd016a) (w 0xdb42f083ad02ea 0xe2421081e904b6 0xd2c0eb4179847a 0x8f40f48179040a)) (q (w 0x104404f8389099a 0x1dc2994179841a 0x185c06480c309de 0x8ec31e407783d2) (w 0x5e432a811b00ee 0x48409c8131027a 0x432061c4f700ef 0x66c12d80550102)))))) (q (q (q (q (q (w 0x7840a7819480ab 0x1492040c04b047a 0x30c03b8389024a 0x14dc0c5850e8193) (w 0x2041d680b50192 0x30c085823d00ee 0x84c0ba811c8103 0x11410880e10d8a)) (q (w 0x4840f480a102aa 0x43611e83890842 0x3e007812d0a3d 0xf8404c83ef0239) (w 0x1084086800f016a 0x30c040810b0712 0x2061c48524801f 0x19f410b84890021))) (q (q (w 0x14c02a80410bc2 0x143c26d8537013e 0x10840f480bd016a 0x204096823d0712) (w 0x1dc061800f0192 0x27c28740118242 0xf9c0bd802901c2 0x3c064801107be)) (q (w 0x48403b80c3047a 0xf84270400f8842 0x4ec210852504e6 0x872008c00f0252) (w 0x9cc270823b02ea 0x108428785250d7a 0x4ec09481330022 0x4a427b400f801e)))) (q (q (q (w 0x32c008c6550a4a 0x4ec38440418182 0x4413983ed000a 0x9cc1f68683001e) (w 0x4600780050022 0x41c0d5826b01f5 0xeec17686a10292 0xcc41b6842501f2)) (q (w 0x8f405a809f0a8a 0x4840f480110712 0x14e020800f000a 0x15609c81310a01) (w 0x1540d081250a1d 0x834068838900ab 0x1c3427b407780a6 0x14c03b80818236))) (q (q (w 0x136c09681a080a7 0xd4c170845f0de6 0x1804176833d00ce 0x27c21283ab0c6e) (w 0xff4090820d00aa 0xf9c078838901a2 0xc2c0cd823d07e6 0x4600780530022)) (q (w 0x38a029c6f30109 0x93401c4055812e 0xd2430c8451063e 0x1de19b82a28073) (w 0x72042c6110039 0x8f40fa401d88ee 0x2ae11e80aa812f 0x6e2061c40902c9))))) (q (q (q (q (w 0xcdc04e40c98742 0x38e0f08000813b 0x2078c1e30001 0x79c00040f9829e) (w 0x41e0c2800081f7 0x2085c1dd0001 0x12c000410d8312 0x13e02780008097)) (q (w 0x2022c0450001 0x554000403f807e 0x47611f80008237 0x2092c23b0001) (w 0x5ac000412982d2 0x4ce0b68000825b 0x209cc1730001 0x54c000414982e2))) (q (q (w 0x54e0ac8000829f 0x2024c0490001 0x5bc0004155830e 0x596120800082b3) (w 0x20b4c18d0001 0x63c000416b8326 0x5b60bf817a8003 0xe0a0b7c34506b1)) (q (w 0x12fa0b8c34b01ae 0xa1c2ea8173872a 0x8e4118817082eb 0x175436984be82f3) (w 0xa1414583ff02f2 0x5e62778287096a 0x5cc0bdc149071d 0x9d421383370946)))) (q (q (q (w 0xa2c0b88223097a 0x5ce0bc8287050a 0x5ce0b982350955 0x12d419b810f04e9) (w 0x128a0b9c17302f2 0xb120b9c173073e 0x128c0bfc337009e 0xa140bc817302ea)) (q (w 0x11d40544173850e 0x8dc25541758692 0x12fc0bd84bc82f3 0xa2c21484150832) (w 0x12d40b98491080e 0x128c0bf84ef02f2 0x5e620f8285050e 0x12aa0bdc41d0d99))) (q (q (w 0x12420bfc4150c76 0xa141c9839702e2 0xa2c143817b097e 0x5ec0bf84be82e3) (w 0x5c60b8828b050e 0x5fe0b983990921 0x364251417982f2 0xe5c25f828b073a)) (q (w 0x6140b98490830b 0xa1c1c5417382f2 0x5e620e828b077a 0x5ac06b82210d4d) (w 0x11c42fc84150002 0x7bc2f082e68003 0x408580f10346 0x17e41598397007e)))))))) (q (q (q (q (q (q (q (w 0xaac377400188e2 0x17cc10f839b0292 0x5640bb8290830b 0x415482b282ef) (w 0x74a000c177030a 0x40c2c68d02c2 0x1c3c092400182ee 0x12427f817300de)) (q (w 0xb542fc8415009e 0x54c13a40498566 0x47419b806f0246 0x35c0914173841a) (w 0x5cc27f8095024a 0x17e420a83970092 0x6142eb82b305aa 0x47402781228093))) (q (q (w 0x87c35b82b2812b 0x187a024c1850092 0x1920b9c427023a 0x32c37282730582) (w 0x5de0ac817080cb 0x60a480010091 0x68a024c39f0b95 0xb1a0c2c0f10216)) (q (w 0x2f40b84187809e 0x5c20c4c64101d2 0x5c20c4c1890076 0x9c40b6418b816a) (w 0x97c0f8806f0646 0x11c027803d02e2 0x19201ec0c101ce 0x5240b9404786d6)))) (q (q (q (w 0xaac09c839080cb 0x19c17480708273 0xb3c07d816b0592 0x46c1004071860a) (w 0xc54317418d8142 0x1d40be8122831f 0x86c0af816a82fb 0x4a40d1415f842a)) (q (w 0x16b42f081ef042a 0x64e07880748323 0x18520cac0d707b9 0xec0228171016a) (w 0x66e02580e0832f 0x5aa0d0c2350851 0x5241c641a78292 0xef40a4846a835f))) (q (q (w 0x54c0c581908373 0x17040278075029e 0x5642f3862d072a 0x5aa0c5c11d0292) (w 0x108408e818b032e 0x55e0ab85888317 0x18b20c5c5eb0316 0x2d40b8863b067e)) (q (w 0x16240c8814902b2 0x167c20b810d02ce 0x55c210829a821b 0x3c40c2810d0bd6) (w 0xffc028410d8316 0x105c0d0810d0bd6 0x1462f5859f07fe 0x56401f815f0245))))) (q (q (q (q (w 0x85c0e28168821b 0x4e61de813882af 0xa40d180f900e9 0x3e40b44029825a) (w 0x57e09983c0825b 0xccc0c680f70955 0x16641ca85a281ef 0xa6014816882cf)) (q (w 0x34005800702e1 0x2e0228170800f 0x6dc03a400d8076 0x19c036403b8362) (w 0x1d40b581b505ea 0x20a022c04b01c6 0x622033c0b50132 0x1b60f48165076a))) (q (q (w 0x20c1f380a102ed 0x22041c16500ce 0x3340e540e38462 0x1762066c12502b2) (w 0x8dc004405180a2 0x5a607c842482b3 0x19c06e80db00d9 0x4741a581950106)) (q (w 0x131415c82f080cf 0x105421b86070b8a 0x18ec12883d507ae 0x19c20181d30692) (w 0x66a036c5c30492 0x82c04484df0182 0xd2431d8347082a 0x1b4090813d03a6)))) (q (q (q (w 0x92408e8067045a 0x1b620181170b86 0x13ea041c125078d 0x15ec06dc63b082a) (w 0x32208bc1d301bb 0x6a416e81c10486 0x193413d827f0202 0x6c157848108ca)) (q (w 0x4a4044836d03da 0x540ab8195049a 0x1c44092801103d2 0x5de1a485c301ae) (w 0x74c0bb810f0491 0x190a08bc117083e 0x56408b81778416 0x2c03a406d80da))) (q (q (w 0x109412c810b0052 0x5941a580ed013e 0xe542e8400b81ae 0x2cc0b3806d0b7a) (w 0x5940b480f28053 0x163411686d280db 0x5c2059c4050afe 0xa5414c83a703f6)) (q (w 0xcdc20f814f0702 0x123421e832281db 0xe9c03a830300fa 0xec076829f01e2) (w 0x43401e81910376 0x107c059811d0182 0xf4c0148337009e 0x18ec20a85f88077)))))) (q (q (q (q (q (w 0x168a03ec0db0af6 0x38c202807d0da6 0x179c06a859e80fb 0x10a201dc03b00fa) (w 0x18ec2cd407d81c6 0xec2e8841501ab 0x36e12882b28077 0x3b601d820b0c75)) (q (w 0x6940a982d30321 0x4c1d8819f0702 0x114416d83a3051a 0x4e1a486190c0a) (w 0x4bc0c8804509a5 0xca404280a50242 0xd74186849f094e 0x7dc16d40458a3a))) (q (q (w 0x4e11086190026 0xee40a783e906fd 0x9cc0c886170d56 0x15fc00980450172) (w 0xadc21482210446 0xe4c159807d080a 0x168c2ce859f05c6 0x82c202802901da)) (q (w 0x18400340138076 0x352022c14301ea 0x4e01d820b0026 0x2dc0be811b02e1) (w 0xa7a01dc165017e 0xcdc033803d012e 0x186092841f009e 0xaa03ec0f90325)))) (q (q (q (w 0xc0c7409785de 0x1dc05d83a50c1e 0x3a2001c337083e 0x13c19b81650076) (w 0xe6146803880ef 0x1a6c28283510745 0x55c094836c816f 0x4940f480d7002a)) (q (w 0x27c01d80e68177 0x13c19b816500c2 0x2436984fa813f 0xa4201809f0013) (w 0xe9c0c340bf8026 0x6ec0a3830900e2 0xc03080770076 0x24027833702ca))) (q (q (w 0x4c0148403017e 0x100c36985f88013 0x1b4c2c6403b846e 0xec08782370806) (w 0x8dc0314071846e 0x1de20186c280c7 0xac14783b300b1 0xf5c03b847b091e)) (q (w 0x113c177842907aa 0x17b423a817508a6 0x87c1a480630b6a 0x2ec02d81d70c5a) (w 0x1c410680830022 0x107c1928403056e 0x2411b80290026 0x1de22285928057))))) (q (q (q (q (w 0x119425c81110939 0xd240f6848108c6 0x144434e808d0a52 0x20c01d80630bce) (w 0x8dc015808100e2 0xae009800901a2 0xee2bf8229021d 0x186430283db0185)) (q (w 0x1a406940638692 0xd7c08982d90506 0x18c25386110152 0x118c232810101de) (w 0x934044810303da 0x65428e8507026a 0x20c09280bb002a 0xb8c1a480d70076))) (q (q (w 0x16542d2859f0b52 0xa415b80090056 0x2620f84030026 0x190a015c4210175) (w 0xdba038c00b02b2 0x564214408182c6 0x82c03880808107 0xf7c0b483ac80e3)) (q (w 0x1d205fc1250842 0x5c408d84250216 0x13c05f80bd016a 0xacc0388083024a) (w 0x82c20180130052 0x47c28d40718012 0x740b1835506ba 0x80c0448245048e)))) (q (q (q (w 0xbc26581eb040e 0x5f401680fb030a 0x594012812300ea 0x35c159804f00a2) (w 0x82c20180830696 0x20a00ec2b30102 0x1b3a012c40300ce 0x29421480e5061a)) (q (w 0xe240eb807d0322 0x4941058403009e 0x9431680270106 0x4c0148071003a) (w 0x76004820b0806 0x2c276802b0075 0xf0c12382028017 0x9b40168185023e))) (q (q (w 0x1f40918075005e 0x1474027817d014e 0x111405784ed05fe 0xa0a012c30d0afe) (w 0x129c05482d900d2 0x18c08184c106b6 0x22424981350622 0x65405684ed049a)) (q (w 0x940928067002a 0xd2c37b800b0a0e 0xb8c186834901ae 0x16942ce859f0b52) (w 0xa415b801d0b2a 0x2410584030026 0x13cc08a85848013 0x175c20f809f0176))))))) (q (q (q (q (q (q (w 0xe4c2e780290026 0x672005c0090ba2 0x1d40be80fb028e 0x13c0b2800300c2) (w 0x173c06b800b0106 0x174420a859b0726 0x2401480130d0e 0x173434386d68007)) (q (w 0x166c2c282250006 0x19c38c40038012 0x242e880130006 0x2e34384288007) (w 0x17440018159082a 0x13da001c0090b36 0x126431d400980a2 0x6b42f081368027))) (q (q (w 0x13c08e809502d6 0xfa404340158292 0x841c1831302fe 0xc1c0a6828d000e) (w 0x3ec0a281f9063a 0x134422b86270096 0x2241d784c7098a 0xf5c1a384a7086e)) (q (w 0x7c08483d907aa 0x160c2c485050c76 0x94418b822d0806 0x22c01981e507a6) (w 0xc0b0814906f2 0x13fc08784ea803b 0xc0b08149003a 0xe140b9401d845a)))) (q (q (q (w 0xf4c2dc40218292 0xb3400183bd0042 0x3f42c4401d803a 0x5840a481e50af6) (w 0x6ba010c22d0006 0x15ec07e85b9011e 0x8b400e80210d1a 0x7600183bd083a)) (q (w 0x584012c3d30cc1 0x166438d8003004f 0x5240f2401d803a 0xc1de801d08d2) (w 0x49c35983008053 0x4e4027833701be 0xfdc15383bd08d2 0xa5c2c4402b81b2))) (q (q (w 0x524116802901fa 0x7401583bd08d2 0x7423480250006 0x126200ec003077a) (w 0x960b0863b0292 0x9ac0068185034d 0x47423586ed016a 0x361de8149070a)) (q (w 0x3427883990121 0xd241a380250b72 0x8b415980030af6 0x841cc85e4804b) (w 0x92010c5c10012 0x8600e802107a6 0x4c00a834309e9 0x22012c22d0af6))))) (q (q (q (q (w 0xacc01285d90b2e 0x8600e80030042 0x16641cc80270b41 0x58407184e4804b) (w 0x105c2bf8661002a 0x7401080250b3a 0x19200ec3d30006 0x164214402183d2)) (q (w 0xdfc1c183b1051a 0x100c1bc80d70696 0x60008592804b 0x106c0d181eb040d) (w 0x6406b834b02be 0x842dc802786f2 0x7420e81650056 0x942dc40218006))) (q (q (w 0x15fc2c48159003e 0x46c0ab83648053 0x3341c6817907ca 0x7a4092814900de) (w 0x81419d809a805f 0x824051809a8067 0x14141b6803302aa 0xd540d5826104aa)) (q (w 0xfe42c584750c22 0x188c09983f107ca 0x7c09c846901b2 0x13ac01481590276) (w 0x84017857f0b12 0xc20e83bd0002 0x1dc0354001803a 0x106420182a4803f)))) (q (q (q (w 0xa6152859e8043 0x9200fc20d003d 0x1c6c012c0270442 0xce1a480278b32) (w 0xcc015811509d9 0x7420e801f0042 0x31a00fc0030002 0x1bbc32f813306da)) (q (w 0x4cc0b54021877a 0x7c014402b8216 0x620180010832 0xfc067401f8566) (w 0x3e40ab81230402 0x86c37685e104e6 0x7a40928149002a 0x56436b4015883a))) (q (q (w 0xa62cf80510bb2 0xe2405286cf0b65 0x105c18685b90372 0xd2401281db02ca) (w 0xce001841d003a 0xc41f280cf0751 0x1bbc1c685e104e6 0x4940a481b90dda)) (q (w 0x9401985b903d2 0xc1de801d083a 0x7cc0bc40258692 0xac40af82810346) (w 0x6406b834b04ae 0x6609c841d06f2 0x9dc150856b0a35 0x2dc1d1802100da)))))) (q (q (q (q (q (w 0x5c16d837b0112 0xc341a486190c0a 0xd5c282402182ca 0x146c218806d06aa) (w 0x11d2018c3490a9e 0x68c01884a70042 0x594027807d0056 0xd241de8403083a)) (q (w 0x161c04180190b16 0xc01280150932 0x7c000801d0806 0xdf2010c01f02c6) (w 0x147200ac005002a 0x961aa835d0862 0xaf402a81bd079d 0x48407f80eb0a0e))) (q (q (w 0x5ec08382a1094a 0x804063817904ca 0xe8c126818d01ee 0x5c16d837b0112) (w 0xc341a486190c0a 0x13c0b285a10272 0x5e20e83bd004a 0xb0c05080990509)) (q (w 0x29409082fb01c2 0xca404283710542 0x5c24f84a7064e 0x1f401581a3004a) (w 0xef420e8165009e 0x6409c830d0692 0x5c01d84ec802f 0x105c00a857f004e)))) (q (q (q (w 0x7c1a480210b3a 0x742018003083a 0x100c00080290002 0x561e985848003) (w 0x5240b084690b75 0x540008003077a 0x38c36b40178002 0x17340018405001a)) (q (w 0x400a8001002e 0x166c112800a801b 0xef401785850832 0x4001841d001a) (w 0x17840c2812c8017 0x4940a486ed04d6 0x1a1c385401583d2 0x161400585cd002f))) (q (q (w 0x4001800d002a 0xa22000c0010b36 0xf429a86cb0142 0xe19b823d0976) (w 0x2e1a5825b03fd 0x105c000822f0d4d 0x560248000801b 0x66000839b0be5)) (q (w 0x6415986230bf1 0x760008397002a 0x7e31d849704fd 0x94420181310692) (w 0x170431185e48043 0xe7c1cd85e7004b 0x411a8021072e 0x18942ec4027803a))))) (q (q (q (w 0x8d400e8021004e 0x188c2c540278002 0xae05985830053 0xc6c26183fb008d) (w 0x1a14288836b027e 0xbe1cb84fb0a52 0x148200fc251003d 0xc609080530a7a)) (q (w 0xf8c0ef82df0045 0xb2c00384d509ae 0x52c21f81ab0862 0x41cf841f06d6) (w 0xc42714007877a 0xbc1568041000e 0x9841cf839b0056 0x2242bd80270126))) (q (q (w 0x7c09e8251089a 0x7400082350692 0x53430940078806 0xf540228057086e) (w 0x18ec05c804d07b2 0x143429185bf0bb6 0x8d420184d909ea 0x15ec1a482510002)) (q (w 0xe7c1cd80130dae 0x7c090813d000e 0x100c1a4844d0112 0x411a809304c2) (w 0x1e013801d04a2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,40),(1,8191322753160126341172),(2,127008962437172),(3,29319587364915902130069552),(4,14362083352),(5,8449410521610939695156),(6,712757),(7,1035928523971657761),(8,100609676443681),(10,1638524),(11,5839003703),(12,1867900),(13,4612172460519162576916),(14,124),(16,309514329408709980778553278495),(18,1040449718134243400),(19,382841706011557919),(20,8523364146486830727222),(26,8052809884763821860513723162288153),(27,84627943571740694122012677),(28,8458368979008082227929946889297972),(33,62871559003799854209179781),(45,7181353014),(47,67103315912816914783772817),(57,7674624745370176069774),(60,47834460512281),(61,64878971117609),(63,7785078825),(70,8486204919017993052181),(72,8412399899736201928725),(73,562996686424023069),(75,1961687838096656979267064686876029060736059348763629838361),(78,64987179291706597158600849),(85,74357387370869998001766452),(88,1531292599292960835),(98,968361341596360756),(100,4021840609816753848364),(108,127008761372873),(109,117652106747957),(110,69518843001042870689341493),(121,783720903834050612),(130,67102393467518591308046478),(132,1032511208379303001110971088949),(135,8389066807),(140,1783483730447679532),(168,125358687838308),(173,125905692565556),(174,1040432125947936820),(182,1035923583015108649),(183,12987070831177366765599),(184,9798992004),(187,126458199187512),(204,32038858770779428822024222),(217,7707625164623959286801380151754756),(244,12282388532),(254,3449113),(261,15436791927),(263,125907236134964),(281,8412152194058772881433),(302,940937193163679166728839299104),(307,69822218027972258880102425),(311,32946918298147842523758608),(334,8523364150336396927121),(345,1753212),(346,980480551227337207140613373983),(380,968374537145335967),(396,1040449724912754841),(417,8389320760),(419,37782326446708430479990804),(421,16443547700),(423,15385147574503101579341),(432,262472003637517751443241058334),(518,8523364151435908800665),(534,14020088509750529499195),(543,1040453574143320214),(551,106390084249006641368277023),(560,3514649),(561,3547417),(583,96718677547955176494858271),(587,11843372710703680684092),(596,3514721),(612,15436906537),(618,15302459433),(664,114852565098911131373150253),(712,7933036810931807658129),(715,5838905369),(752,12819292332),(760,96717644530288698027540505),(763,14610298723676822274079),(770,3416445),(776,12987070831177568526368),(780,3416405),(785,127008962699465),(797,7919378485),(802,5839167544),(808,2535603292888287675761057946026020),(834,15436677161),(842,12214280233),(846,1035913683047817277),(849,15347983837391013478448),(851,7919304757),(875,7785340984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2080701,get4 s2080701 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2080701 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xe7c2f3843f0b81 0x41b580cb072e 0x9c00385250b12 0x4c32285d88027) (w 0x1e0008235000e 0x4e2c180290b19 0xe5c27d80ab0991 0x3641fb840c803f)) (q (w 0x14011c4d509f2 0xe6c20f8325003e 0x125c214401f8002 0x25c1bb402784fe) (w 0x12b412e844f02de 0x118c30c860508fe 0x17dc01a845d08c2 0x99c2da802704a6))) (q (q (w 0xe7c1cd8013003e 0x100c1318131072e 0xd24000823504c2 0x2a014c32500b6) (w 0x5b4079802d020a 0xdac06582f9037e 0x93c294869d0332 0x9c133823304a6)) (q (w 0x4c0f48011003e 0xa41cb839f0736 0x984201832500b6 0xd240038001046a) (w 0x142ed400b803a 0x161c1cb839b0bba 0x2c11a84030dae 0x1792005c0070002)))) (q (q (q (w 0xe5c1cd85e7000a 0x1c00585890023 0x188c2cc40078002 0xe7c1cd85a30b42) (w 0xad2005c001072e 0xd4308825d02de 0x2a013c0b10256 0x5742d14029800e)) (q (w 0xe5c1a1822f0d2a 0x4014859d0736 0x2003c007003a 0x1c20c840300f6) (w 0x176403c8008800f 0x179c2e085e50c46 0x41cb839f0736 0x42412886a28053))) (q (q (w 0x8d4003801d0057 0x41cb85e70992 0xbbc0d98360803b 0xc74013803706ee) (w 0x7f4254853106e6 0xd2430c8605069e 0x17e423d847d08fe 0x7400f800f0be2)) (q (w 0x1c20183d507ae 0xe7c1cd8013046a 0x16d42f3832500b6 0x100c2148001072e) (w 0x6200ec001046a 0x149a00ac0150c46 0xd1c26a80910632 0x8d41cd802b0042))))) (q (q (q (q (w 0x99c00f40198692 0x7400a80250032 0xe6c0098325000e 0x76000839f072e) (w 0x17e200fc02b0bf1 0xd2c0ad820f0072 0x9f423d801f03d2 0x13242f385290262)) (q (w 0x411a8397000e 0x141338022803f 0x7c01280150032 0x4c00e82730bc2) (w 0xe7c1cb8007064a 0x5da00cc0010736 0x424159401d846a 0x10a420b85d90bb6))) (q (q (w 0x100c06d827908f6 0x411a839b000e 0x8d436b8586800f 0x544214401f8002) (w 0x1c00f80050043 0x100c11a8019003a 0x168a003c0010736 0x167200cc001072e)) (q (w 0x15fa006c00b001a 0x64006c00d02ba 0x1fc000839b000e 0x1642003c0010806) (w 0x5c200ec0c1013a 0x17c039804300ba 0x8e18480c50282 0x9e24780350231)))) (q (q (q (w 0x24c06e801d0a21 0x10b40648434803b 0xf5c1ea8605069e 0x9c01185288057) (w 0xc00d84fb011a 0xdcc177835504de 0x11ec22e84a706ee 0x7442da85f5039e)) (q (w 0x40ec84df03aa 0xe0078349000e 0xd24201802b0851 0x82c00e8002801f) (w 0xc242fc800f0852 0x7640e881d509be 0x1a1400c85e70b1a 0xe5c1cf839b0306))) (q (q (w 0x1fc00384030002 0xaca001c4030002 0x1942007c003002a 0xc2414e401584a2) (w 0x99c26a84dd09f2 0xf641ea8015000a 0x2c00981d90852 0xc1c38403064a)) (q (w 0x6040c1839b073e 0x3c1a48001000e 0xf641ea80148017 0x4e1a484030c76) (w 0x100c0098005003d 0x1c0c081830006 0x84005800f0002 0x1c0c1839b0806)))))) (q (q (w 0xc006800b0002 0x3c08780010736 0x1e00080070306 0x176400485970021) (w 0x1c01480250b12 0x4001839f0736 0x8d435380048007 0x173c31185cd082e)) (q (w 0x17441cf85bd0736 0x160018001072e 0x173400280170b09 0x16f41cd85cf0c46) (w 0x41cb85d1073e 0x1859b0006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  intro h44 h52 h60 h81 h106 h120 h127 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2080701 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1335,(R u60 (R u57 Z2948 57) 60),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1666 1) 37),Z3619,(R u65 Z443 65)⟩,⟨Z694,(R u120 Z2043 120),Z3940,Z694⟩,⟨(R u52 Z1002 52),(R Z2590 u116 116),Z4052,(R u52 Z1002 52)⟩⟩,⟨⟨Z87,Z1394,(R u127 (R u121 Z3038 121) 127),Z87⟩,⟨Z499,Z1765,Z3752,Z499⟩,⟨Z777,(R Z2140 u44 44),Z3969,Z777⟩,⟨(R u85 Z1073 85),(R u37 (R u21 Z2710 21) 37),(R Z4071 u96 96),(R u85 Z1073 85)⟩⟩,⟨⟨Z178,Z1434,(R u127 Z3252 127),Z178⟩,⟨Z548,(R Z1865 u116 116),Z3874,Z548⟩,⟨Z805,Z2329,Z4001,Z805⟩,⟨(R u21 Z1131 21),(R u120 Z2839 120),(R Z4105 u112 112),(R u21 Z1131 21)⟩⟩,⟨⟨Z335,Z1553,Z3437,Z335⟩,⟨Z612,(R u101 Z1933 101),Z3918,Z612⟩,⟨(R Z930 u81 81),(R Z2408 u63 63),Z4029,(R Z930 u81 81)⟩,⟨Z1220,(R u121 Z2930 121),Z4128,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1339,(R u57 Z2952 57),(R u65 Z25 65)⟩,⟨Z459,(R u101 (R u65 Z1703 65) 101),Z3663,Z459⟩,⟨Z719,(R u120 Z2056 120),Z3949,Z719⟩,⟨Z1020,Z2620,(R Z4056 u112 112),Z1020⟩⟩,⟨⟨(R u65 Z117 65),(R u60 Z1404 60),(R (R (R u60 (R Z3075 u44 44) 60) u64 64) u188 188),(R u65 Z117 65)⟩,⟨Z517,Z1800,Z3762,Z517⟩,⟨Z783,(R Z2193 u44 44),Z3974,Z783⟩,⟨(R u21 Z1079 21),(R u101 (R u85 Z2736 85) 101),(R (R Z4077 u96 96) u126 126),(R u21 Z1079 21)⟩⟩,⟨⟨Z183,(R u85 Z1482 85),Z3319,Z183⟩,⟨Z555,(R Z1870 u116 116),Z3881,Z555⟩,⟨(R u21 (R u1 Z836 1) 21),Z2341,Z4017,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1167 85),(R u128 (R u120 Z2887 120) 128),Z4109,(R u85 Z1167 85)⟩⟩,⟨⟨Z366,Z1591,Z3517,Z366⟩,⟨Z616,(R u101 Z1938 101),Z3923,Z616⟩,⟨Z967,Z2426,Z4036,Z967⟩,⟨(R u121 Z1265 121),(R u121 Z2934 121),(R Z4135 u112 112),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨Z35,Z1373,(R u121 Z2981 121),Z35⟩,⟨Z475,Z1732,Z3694,Z475⟩,⟨Z736,(R u57 Z2076 57),Z3954,Z736⟩,⟨(R Z1039 u116 116),(R Z2645 u116 116),Z4060,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z129 65),(R u60 Z1410 60),(R u127 (R u121 Z3144 121) 127),(R u65 Z129 65)⟩,⟨Z533,Z1813,Z3810,Z533⟩,⟨Z787,Z2220,Z3983,Z787⟩,⟨(R u85 Z1106 85),Z2753,Z4087,(R u85 Z1106 85)⟩⟩,⟨⟨Z189,Z1513,Z3331,Z189⟩,⟨Z565,(R u101 Z1895 101),Z3902,Z565⟩,⟨Z921,Z2348,Z4021,Z921⟩,⟨Z1187,(R u57 Z2915 57),(R Z4117 u106 106),Z1187⟩⟩,⟨⟨Z402,(R u127 Z1597 127),Z3564,Z402⟩,⟨Z645,(R u101 Z1985 101),Z3928,Z645⟩,⟨Z971,(R (R Z2456 u44 44) u64 64),Z4040,Z971⟩,⟨(R u121 Z1277 121),(R u121 Z2939 121),Z4143,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1390,(R u60 (R u57 Z3003 57) 60),(R u65 Z65 65)⟩,⟨Z488,Z1754,Z3713,Z488⟩,⟨Z772,(R Z2112 u106 106),Z3964,Z772⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u60 (R u52 Z2661 52) 60),(R Z4067 u96 96),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z172,(R u60 Z1414 60),(R Z3182 u64 64),Z172⟩,⟨Z544,(R u52 Z1830 52),Z3861,Z544⟩,⟨Z793,(R (R (R Z2270 u106 106) u112 112) u124 124),Z3993,Z793⟩,⟨(R u85 Z1110 85),(R u120 Z2792 120),Z4093,(R u85 Z1110 85)⟩⟩,⟨⟨Z308,Z1532,Z3412,Z308⟩,⟨(R Z591 u44 44),(R u37 Z1909 37),Z3908,(R Z591 u44 44)⟩,⟨Z925,Z2386,(R Z4025 u112 112),Z925⟩,⟨Z1199,(R u57 Z2922 57),(R Z4124 u112 112),Z1199⟩⟩,⟨⟨(R u1 Z408 1),(R Z1628 u64 64),Z3610,(R u1 Z408 1)⟩,⟨Z651,(R u101 Z2000 101),Z3932,Z651⟩,⟨(R Z983 u81 81),(R u121 Z2516 121),Z4044,(R Z983 u81 81)⟩,⟨Z1310,(R u121 Z2943 121),(R Z4152 u126 126),Z1310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1336,(R u60 (R u57 Z2949 57) 60),(R u65 Z19 65)⟩,⟨(R u65 Z447 65),(R u37 (R u1 Z1677 1) 37),Z3620,(R u65 Z447 65)⟩,⟨Z697,(R u120 Z2049 120),Z3943,Z697⟩,⟨(R u52 Z1007 52),(R Z2591 u116 116),Z4053,(R u52 Z1007 52)⟩⟩,⟨⟨(R u1 Z99 1),(R u60 Z1398 60),(R u121 Z3039 121),(R u1 Z99 1)⟩,⟨Z502,Z1796,Z3756,Z502⟩,⟨Z779,(R Z2143 u44 44),Z3971,Z779⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 (R u21 Z2716 21) 37),(R Z4072 u96 96),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z180,(R u21 Z1461 21),(R u127 Z3263 127),Z180⟩,⟨Z550,(R Z1867 u116 116),Z3875,Z550⟩,⟨Z808,Z2330,Z4003,Z808⟩,⟨(R u85 Z1156 85),(R u127 (R u120 Z2841 120) 127),Z4106,(R u85 Z1156 85)⟩⟩,⟨⟨Z343,Z1556,Z3439,Z343⟩,⟨Z613,(R u101 Z1934 101),Z3919,Z613⟩,⟨(R Z932 u81 81),(R u127 Z2420 127),(R Z4032 u126 126),(R Z932 u81 81)⟩,⟨(R u120 Z1221 120),(R u121 Z2931 121),(R Z4131 u126 126),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1340,(R u57 Z2953 57),(R u65 Z27 65)⟩,⟨Z463,(R u101 (R u65 Z1704 65) 101),Z3665,Z463⟩,⟨Z720,Z2064,(R Z3950 u106 106),Z720⟩,⟨Z1036,(R Z2641 u116 116),Z4057,Z1036⟩⟩,⟨⟨(R u65 Z118 65),Z1406,(R u57 Z3111 57),(R u65 Z118 65)⟩,⟨Z519,Z1801,Z3763,Z519⟩,⟨Z784,Z2217,Z3975,Z784⟩,⟨(R u21 Z1080 21),(R u101 (R u85 Z2742 85) 101),Z4080,(R u21 Z1080 21)⟩⟩,⟨⟨Z184,Z1496,Z3321,Z184⟩,⟨Z557,(R u37 Z1875 37),Z3896,Z557⟩,⟨(R u21 (R u1 Z847 1) 21),Z2342,Z4018,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1168 85),(R u120 Z2889 120),(R Z4112 u126 126),(R u85 Z1168 85)⟩⟩,⟨⟨Z399,(R u127 Z1592 127),Z3521,Z399⟩,⟨Z617,(R u101 Z1939 101),Z3924,Z617⟩,⟨Z968,(R u127 Z2427 127),Z4037,Z968⟩,⟨(R u121 Z1268 121),(R u121 Z2936 121),(R (R Z4139 u112 112) u126 126),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1384,Z2999,(R u1 Z44 1)⟩,⟨Z478,Z1735,Z3707,Z478⟩,⟨Z737,(R u121 Z2102 121),Z3955,Z737⟩,⟨(R Z1040 u116 116),(R u60 (R u52 Z2649 52) 60),(R Z4063 u126 126),(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z130 65),Z1411,(R u121 Z3150 121),(R u65 Z130 65)⟩,⟨Z539,Z1814,Z3816,Z539⟩,⟨Z789,Z2221,Z3985,Z789⟩,⟨(R u85 Z1107 85),Z2770,Z4088,(R u85 Z1107 85)⟩⟩,⟨⟨Z284,Z1515,Z3333,Z284⟩,⟨(R Z587 u44 44),(R u101 (R Z1904 u69 69) 101),(R Z3903 u96 96),(R Z587 u44 44)⟩,⟨Z922,(R (R (R Z2376 u106 106) u112 112) u126 126),Z4022,Z922⟩,⟨Z1190,(R u57 Z2917 57),(R Z4118 u106 106),Z1190⟩⟩,⟨⟨Z403,(R u127 Z1598 127),Z3566,Z403⟩,⟨Z647,(R u101 Z1987 101),(R Z3929 u106 106),Z647⟩,⟨Z972,(R (R Z2458 u44 44) u64 64),(R Z4041 u112 112),Z972⟩,⟨(R u121 Z1280 121),(R u121 Z2940 121),(R Z4146 u126 126),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1391,(R u57 Z3015 57),(R u65 Z67 65)⟩,⟨Z491,Z1757,Z3715,Z491⟩,⟨Z773,Z2135,Z3965,Z773⟩,⟨(R u85 Z1062 85),(R u60 (R u52 Z2662 52) 60),(R (R Z4068 u96 96) u106 106),(R u85 Z1062 85)⟩⟩,⟨⟨Z175,Z1422,(R Z3184 u64 64),Z175⟩,⟨Z545,Z1848,Z3866,Z545⟩,⟨Z796,(R u101 Z2304 101),(R Z3995 u106 106),Z796⟩,⟨(R u85 Z1111 85),(R Z2804 u126 126),(R Z4100 u126 126),(R u85 Z1111 85)⟩⟩,⟨⟨Z309,Z1543,Z3424,Z309⟩,⟨Z592,(R u37 Z1911 37),(R Z3909 u112 112),Z592⟩,⟨Z927,Z2387,Z4026,Z927⟩,⟨Z1214,(R u57 Z2924 57),Z4125,Z1214⟩⟩,⟨⟨(R u65 Z434 65),(R Z1629 u64 64),Z3615,(R u65 Z434 65)⟩,⟨(R Z670 u69 69),Z2011,Z3933,(R Z670 u69 69)⟩,⟨(R Z985 u81 81),(R u52 Z2553 52),Z4045,(R Z985 u81 81)⟩,⟨Z1311,(R u121 Z2944 121),(R Z4158 u126 126),Z1311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1337,(R u60 (R u57 Z2950 57) 60),(R u65 Z21 65)⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1692 65) 101),Z3639,(R u65 Z450 65)⟩,⟨Z698,Z2050,Z3945,Z698⟩,⟨Z1016,(R Z2593 u116 116),(R Z4054 u106 106),Z1016⟩⟩,⟨⟨(R u1 Z103 1),(R u60 Z1401 60),(R u121 Z3040 121),(R u1 Z103 1)⟩,⟨Z512,Z1797,Z3758,Z512⟩,⟨Z780,Z2170,(R Z3972 u112 112),Z780⟩,⟨Z1076,(R u37 (R u21 Z2719 21) 37),(R Z4073 u96 96),Z1076⟩⟩,⟨⟨Z181,(R u85 Z1475 85),Z3317,Z181⟩,⟨Z551,(R Z1868 u116 116),Z3876,Z551⟩,⟨Z814,Z2332,Z4006,Z814⟩,⟨(R u85 Z1157 85),(R u127 Z2849 127),Z4107,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1561,Z3458,(R Z349 u69 69)⟩,⟨Z614,(R u101 Z1936 101),Z3920,Z614⟩,⟨(R Z934 u81 81),(R u127 Z2424 127),Z4034,(R Z934 u81 81)⟩,⟨(R u120 Z1224 120),(R u121 Z2932 121),(R Z4133 u112 112),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1341,(R u57 Z2954 57),(R u65 Z32 65)⟩,⟨Z472,Z1712,Z3668,Z472⟩,⟨Z723,(R u57 Z2067 57),Z3951,Z723⟩,⟨(R Z1037 u116 116),(R Z2642 u116 116),Z4058,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z126 65),(R u60 Z1407 60),(R u57 Z3112 57),(R u65 Z126 65)⟩,⟨Z522,Z1808,Z3764,Z522⟩,⟨Z785,Z2218,(R Z3979 u126 126),Z785⟩,⟨(R u85 Z1103 85),(R u101 (R u85 Z2745 85) 101),Z4084,(R u85 Z1103 85)⟩⟩,⟨⟨Z185,Z1500,Z3322,Z185⟩,⟨Z558,(R u37 (R Z1888 u5 5) 37),Z3897,Z558⟩,⟨Z883,Z2345,(R Z4019 u96 96),Z883⟩,⟨(R u85 Z1169 85),(R u128 (R u120 Z2900 120) 128),(R Z4114 u106 106),(R u85 Z1169 85)⟩⟩,⟨⟨Z400,(R u127 Z1595 127),Z3522,Z400⟩,⟨Z618,(R u101 Z1941 101),(R Z3925 u96 96),Z618⟩,⟨Z969,(R u127 Z2428 127),Z4038,Z969⟩,⟨(R u121 Z1271 121),(R u121 Z2937 121),Z4141,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1388,(R u60 (R u57 Z3001 57) 60),(R u65 Z63 65)⟩,⟨Z480,Z1750,Z3708,Z480⟩,⟨Z747,(R u121 Z2106 121),(R Z3959 u126 126),Z747⟩,⟨(R Z1041 u116 116),(R u60 (R u52 Z2655 52) 60),(R Z4065 u96 96),(R Z1041 u116 116)⟩⟩,⟨⟨Z149,(R u60 Z1412 60),(R Z3179 u64 64),Z149⟩,⟨Z541,Z1817,Z3823,Z541⟩,⟨Z790,Z2222,(R Z3987 u96 96),Z790⟩,⟨(R u85 Z1108 85),(R Z2776 u56 56),Z4089,(R u85 Z1108 85)⟩⟩,⟨⟨Z287,Z1516,Z3337,Z287⟩,⟨(R Z588 u44 44),(R u37 Z1906 37),Z3905,(R Z588 u44 44)⟩,⟨Z923,Z2382,(R Z4023 u106 106),Z923⟩,⟨Z1193,(R u57 Z2919 57),(R Z4119 u106 106),Z1193⟩⟩,⟨⟨Z405,(R u127 Z1599 127),Z3569,Z405⟩,⟨Z648,(R u101 Z1988 101),Z3930,Z648⟩,⟨Z980,(R (R Z2460 u44 44) u64 64),Z4042,Z980⟩,⟨Z1288,(R u121 Z2941 121),Z4148,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1392,(R u127 (R u121 Z3036 121) 127),(R u65 Z69 65)⟩,⟨Z496,(R Z1760 u106 106),Z3716,Z496⟩,⟨Z775,(R Z2138 u44 44),(R Z3966 u96 96),Z775⟩,⟨(R u85 Z1066 85),(R u52 Z2663 52),(R Z4069 u96 96),(R u85 Z1066 85)⟩⟩,⟨⟨Z176,Z1423,(R u128 (R u127 Z3246 127) 128),Z176⟩,⟨Z546,Z1849,Z3868,Z546⟩,⟨Z797,(R u101 Z2311 101),Z3997,Z797⟩,⟨(R u85 Z1112 85),(R u127 (R u120 Z2837 120) 127),(R Z4103 u106 106),(R u85 Z1112 85)⟩⟩,⟨⟨Z331,(R (R Z1548 u96 96) u126 126),Z3433,Z331⟩,⟨Z595,(R u37 Z1915 37),Z3910,Z595⟩,⟨Z928,Z2389,Z4027,Z928⟩,⟨(R u120 Z1215 120),(R u57 Z2925 57),Z4126,(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1631 u64 64),Z3616,(R u65 Z440 65)⟩,⟨Z671,Z2029,Z3934,Z671⟩,⟨(R Z988 u81 81),(R Z2588 u116 116),(R Z4048 u126 126),(R Z988 u81 81)⟩,⟨Z1312,(R u121 Z2945 121),Z1312,Z1312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1338,(R u57 Z2951 57),(R u65 Z23 65)⟩,⟨Z455,(R u101 (R u65 Z1698 65) 101),Z3661,Z455⟩,⟨Z718,(R u120 Z2053 120),(R Z3946 u96 96),Z718⟩,⟨Z1017,Z2594,Z4055,Z1017⟩⟩,⟨⟨(R u65 Z116 65),(R u60 Z1403 60),(R u121 Z3041 121),(R u65 Z116 65)⟩,⟨Z513,Z1799,Z3759,Z513⟩,⟨Z781,(R Z2191 u44 44),Z3973,Z781⟩,⟨(R u21 Z1078 21),(R u37 (R u21 Z2720 21) 37),(R Z4074 u96 96),(R u21 Z1078 21)⟩⟩,⟨⟨Z182,(R u85 Z1481 85),Z3318,Z182⟩,⟨Z554,(R Z1869 u116 116),Z3879,Z554⟩,⟨(R (R Z827 u96 96) u112 112),Z2335,(R Z4013 u126 126),(R (R Z827 u96 96) u112 112)⟩,⟨(R u85 Z1166 85),(R u127 Z2850 127),Z4108,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1579 u63 63),Z3467,(R Z352 u69 69)⟩,⟨Z615,(R u101 Z1937 101),Z3922,Z615⟩,⟨Z936,(R u127 Z2425 127),(R Z4035 u96 96),Z936⟩,⟨(R u120 Z1227 120),(R u121 Z2933 121),(R Z4134 u112 112),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1372,(R u57 Z2956 57),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z474,Z1729,Z3689,Z474⟩,⟨Z724,(R u57 Z2070 57),(R Z3952 u112 112),Z724⟩,⟨(R Z1038 u116 116),(R Z2644 u116 116),Z4059,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z128 65),(R u60 Z1409 60),(R u127 (R u121 Z3143 121) 127),(R u65 Z128 65)⟩,⟨Z531,Z1811,Z3784,Z531⟩,⟨Z786,Z2219,Z3981,Z786⟩,⟨(R u85 Z1104 85),(R u101 (R u85 Z2746 85) 101),(R Z4086 u112 112),(R u85 Z1104 85)⟩⟩,⟨⟨Z187,Z1504,Z3325,Z187⟩,⟨Z560,(R u101 Z1889 101),Z3900,Z560⟩,⟨Z920,Z2346,Z4020,Z920⟩,⟨Z1182,(R u120 (R Z2908 u116 116) 120),(R Z4116 u106 106),Z1182⟩⟩,⟨⟨Z401,Z1596,Z3524,Z401⟩,⟨Z622,(R u37 Z1960 37),Z3927,Z622⟩,⟨Z970,(R Z2430 u112 112),(R Z4039 u106 106),Z970⟩,⟨(R u121 Z1274 121),(R u121 Z2938 121),Z4142,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1389,(R u60 (R u57 Z3002 57) 60),(R u65 Z64 65)⟩,⟨Z486,Z1751,Z3710,Z486⟩,⟨Z748,(R u121 Z2109 121),Z3963,Z748⟩,⟨(R u21 Z1052 21),(R u60 (R u52 Z2656 52) 60),(R Z4066 u96 96),(R u21 Z1052 21)⟩⟩,⟨⟨Z155,(R u60 Z1413 60),(R Z3181 u64 64),Z155⟩,⟨Z542,Z1818,Z3854,Z542⟩,⟨Z792,Z2258,Z3990,Z792⟩,⟨(R u85 Z1109 85),(R u120 Z2791 120),Z4090,(R u85 Z1109 85)⟩⟩,⟨⟨Z288,Z1519,Z3339,Z288⟩,⟨(R Z590 u44 44),(R u37 Z1908 37),Z3906,(R Z590 u44 44)⟩,⟨Z924,Z2383,Z4024,Z924⟩,⟨Z1196,(R u57 Z2921 57),(R (R Z4122 u106 106) u126 126),Z1196⟩⟩,⟨⟨Z406,Z1618,Z3570,Z406⟩,⟨Z650,(R u101 Z1997 101),(R Z3931 u112 112),Z650⟩,⟨Z982,(R (R Z2461 u44 44) u64 64),Z4043,Z982⟩,⟨Z1300,(R u121 Z2942 121),Z4149,Z1300⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1393,(R u127 (R u121 Z3037 121) 127),(R u65 Z70 65)⟩,⟨Z497,(R Z1763 u106 106),Z3718,Z497⟩,⟨Z776,(R Z2139 u44 44),Z3968,Z776⟩,⟨(R u85 Z1068 85),(R u60 (R u52 Z2667 52) 60),(R (R Z4070 u96 96) u112 112),(R u85 Z1068 85)⟩⟩,⟨⟨Z177,Z1428,(R u128 (R u127 Z3247 127) 128),Z177⟩,⟨Z547,Z1859,Z3873,Z547⟩,⟨Z804,(R u101 Z2320 101),(R Z3999 u112 112),Z804⟩,⟨Z1129,(R u120 Z2838 120),Z4104,Z1129⟩⟩,⟨⟨Z334,(R (R Z1550 u96 96) u126 126),Z3434,Z334⟩,⟨Z609,(R u101 Z1932 101),Z3911,Z609⟩,⟨Z929,Z2391,Z4028,Z929⟩,⟨(R u120 Z1218 120),(R u57 Z2928 57),Z4127,(R u120 Z1218 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1632 u64 64),Z3618,(R u65 Z441 65)⟩,⟨Z683,(R Z2034 u56 56),(R Z3938 u126 126),Z683⟩,⟨Z989,(R Z2589 u116 116),(R Z4050 u96 96),Z989⟩,⟨Z1325,(R u60 (R u57 Z2947 57) 60),Z1325,Z1325⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
