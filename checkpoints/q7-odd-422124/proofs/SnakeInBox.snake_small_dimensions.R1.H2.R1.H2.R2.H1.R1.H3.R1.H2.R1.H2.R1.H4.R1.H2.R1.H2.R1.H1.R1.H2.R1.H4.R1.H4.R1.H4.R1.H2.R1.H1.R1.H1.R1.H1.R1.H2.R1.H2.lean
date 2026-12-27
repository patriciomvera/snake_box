import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1884139 : Store4 := (node (node (node (node (node (lf 17314136068) (lf 35738222026805) (lf 132506789388489) (lf 17314136068)) (node (lf 30238650327047) (lf 15302492357) (lf 140754267521214) (lf 30238650327047)) (node (lf 35736342700049) (lf 53331750395977) (lf 3318163) (lf 35736342700049)) (node (lf 4228259887) (lf 14967070879) (lf 4228259887) (lf 4228259887))) (node (node (lf 1122313) (lf 139101174472885) (lf 13429788191944442740780) (lf 1122313)) (node (lf 119307280490633) (lf 114912455614661) (lf 3187075) (lf 119307280490633)) (node (lf 106113677893777) (lf 132506252353681) (lf 86871887822876) (lf 106113677893777)) (node (lf 62125695639569) (lf 9445746397716005191840) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 109961364504713) (lf 12819292319) (lf 131957436235982) (lf 109961364504713)) (node (lf 3394471143134332092428) (lf 14027432133) (lf 3309861) (lf 3394471143134332092428)) (node (lf 10773348927599370608644) (lf 16846135515) (lf 1474612) (lf 10773348927599370608644)) (node (lf 134153036562613) (lf 60480119693382) (lf 134153036562613) (lf 134153036562613))) (node (node (lf 7674638256168252833928) (lf 9445602264933595545776) (lf 2056411) (lf 7674638256168252833928)) (node (lf 8191210140627843072142) (lf 7449862223) (lf 3350935) (lf 8191210140627843072142)) (node (lf 128105521160329) (lf 139103322218653) (lf 131954281152576) (lf 128105521160329)) (node (lf 101717107974313) (lf 7584161893) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 4630585349) (lf 35738221977645) (lf 1080992019110232232) (lf 4630585349)) (node (lf 12282175639) (lf 1468216364308684806) (lf 17249050865) (lf 12282175639)) (node (lf 87045020344130017658339344) (lf 62127843385361) (lf 3309933) (lf 87045020344130017658339344)) (node (lf 7449468967) (lf 1843297) (lf 7449468967) (lf 7449468967))) (node (node (lf 13745036271621) (lf 138551351550108) (lf 139104127590605) (lf 13745036271621)) (node (lf 7969714099905612644488) (lf 22146564172) (lf 3260675) (lf 7969714099905612644488)) (node (lf 123705863905425) (lf 6174572564) (lf 123155772080156) (lf 123705863905425)) (node (lf 106114751733905) (lf 1876069) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 13691486349) (lf 35738356162593) (lf 508967238012370992) (lf 13691486349)) (node (lf 6936696433977169445004) (lf 15906480325) (lf 3195179) (lf 6936696433977169445004)) (node (lf 56628540203047) (lf 6510321741) (lf 1835104) (lf 56628540203047)) (node (lf 1499191) (lf 131407277777095) (lf 1499191) (lf 1499191))) (node (node (lf 1677893637) (lf 9445602263833815416992) (lf 8389492796) (lf 1677893637)) (node (lf 35736342749213) (lf 14966989007) (lf 3342663) (lf 35736342749213)) (node (lf 127555698237576) (lf 1135030266232406172) (lf 138553901154406) (lf 127555698237576)) (node (lf 101717107875993) (lf 7047258153) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 4630814725) (lf 68723839311901) (lf 62129722662989) (lf 4630814725)) (node (lf 18143619768341) (lf 15503794375) (lf 17248952513) (lf 18143619768341)) (node (lf 88521357598865) (lf 132505178595473) (lf 3342703) (lf 88521357598865)) (node (lf 26941189333009) (lf 53332555735073) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 22541666230281) (lf 35738356211759) (lf 1957999) (lf 22541666230281)) (node (lf 7969822190145161560200) (lf 14631420108) (lf 3350935) (lf 7969822190145161560200)) (node (lf 29140078370853) (lf 14497136790) (lf 100066161770526) (lf 29140078370853)) (node (lf 131954281685160) (lf 57181383196708) (lf 131954281685160) (lf 131954281685160))) (node (node (lf 1187857) (lf 35738289045536) (lf 9445818464107209818288) (lf 1187857)) (node (lf 52229017165847) (lf 15906480269) (lf 3326251) (lf 52229017165847)) (node (lf 26940786663461) (lf 68725987057693) (lf 2064508) (lf 26940786663461)) (node (lf 3691298838) (lf 15973802182) (lf 3691298838) (lf 3691298838))) (node (node (lf 99516339658901) (lf 6778593349) (lf 9445872513900345131196) (lf 99516339658901)) (node (lf 35736342749201) (lf 13893165199) (lf 3293515) (lf 35736342749201)) (node (lf 163831125229612) (lf 15101321435) (lf 163831125229612) (lf 163831125229612)) (node (lf 106115288604825) (lf 62129453998121) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 4764803079) (lf 95507501207548606221221916) (lf 68726792429645) (lf 4764803079)) (node (lf 13745371906056) (lf 468418346611163204) (lf 141304224555201) (lf 13745371906056)) (node (lf 123708011454623) (lf 132505178579089) (lf 85771570872336) (lf 123708011454623)) (node (lf 62125695672361) (lf 53332488618016) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 92919001391241) (lf 34638307647519) (lf 16175194343) (lf 92919001391241)) (node (lf 14631010459) (lf 6241755205) (lf 3293463) (lf 14631010459)) (node (lf 55528894341157) (lf 14564270233) (lf 126454441230366) (lf 55528894341157)) (node (lf 3557064724) (lf 134155989721284) (lf 3557064724) (lf 3557064724))) (node (node (lf 114910844559503) (lf 106115691323553) (lf 16980549813) (lf 114910844559503)) (node (lf 105014032031887) (lf 7449747535) (lf 3178813) (lf 105014032031887)) (node (lf 468396903785332744) (lf 123709890977949) (lf 138550679928886) (lf 468396903785332744)) (node (lf 104465954168982) (lf 7584161895) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 1237015) (lf 11953940561512800755716) (lf 9445872510601273245884) (lf 1237015)) (node (lf 35736342732825) (lf 1712209) (lf 3244369) (lf 35736342732825)) (node (lf 4094009381) (lf 123710025097375) (lf 4094009381) (lf 4094009381)) (node (lf 4228358203) (lf 128108608659625) (lf 4228358203) (lf 4228358203))))) (node (node (node (node (lf 872488965) (lf 68723839311931) (lf 132506789388457) (lf 872488965)) (node (lf 1252017190694215686) (lf 1630279) (lf 140754267390142) (lf 1252017190694215686)) (node (lf 53328528744465) (lf 62128917192781) (lf 3178861) (lf 53328528744465)) (node (lf 3288719375) (lf 1827023) (lf 3288719375) (lf 3288719375))) (node (node (lf 22541666164743) (lf 139101174472861) (lf 139104396091621) (lf 22541666164743)) (node (lf 119309428007061) (lf 8560262142083443769540) (lf 3195139) (lf 119309428007061)) (node (lf 123705863938193) (lf 8855378520966094717072) (lf 1277980) (lf 123705863938193)) (node (lf 62126769446929) (lf 9445746397716005126304) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 109962438312073) (lf 105565935550622) (lf 1974385) (lf 109962438312073)) (node (lf 103914654638235) (lf 14832771277) (lf 3211559) (lf 103914654638235)) (node (lf 30239724216359) (lf 14832853147) (lf 1490998) (lf 30239724216359)) (node (lf 1098981675520925844) (lf 60480119693350) (lf 1098981675520925844) (lf 1098981675520925844))) (node (node (lf 1220629) (lf 9445602264933595545760) (lf 2072701) (lf 1220629)) (node (lf 8191210140077751713934) (lf 6375989263) (lf 3227973) (lf 8191210140077751713934)) (node (lf 101166882300040) (lf 139103053652125) (lf 138551351017536) (lf 101166882300040)) (node (lf 101717107974297) (lf 62129454227529) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 1409392645) (lf 35738221977629) (lf 1080992018976014504) (lf 1409392645)) (node (lf 12282224791) (lf 1468229558448218118) (lf 17249050849) (lf 12282224791)) (node (lf 88521357631641) (lf 101553901283135817486237712) (lf 3342701) (lf 88521357631641)) (node (lf 7449600047) (lf 53332690051153) (lf 7449600047) (lf 7449600047))) (node (node (lf 22541666164741) (lf 1564735) (lf 131957302001868) (lf 22541666164741)) (node (lf 7969822190145161576596) (lf 1695949) (lf 3293443) (lf 7969822190145161576596)) (node (lf 123708011454617) (lf 14899937478) (lf 131951865233436) (lf 123708011454617)) (node (lf 132504104607913) (lf 59930162274341) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 113810124972175) (lf 35738221944865) (lf 508966138500743216) (lf 113810124972175)) (node (lf 8117414157133615939724) (lf 13758931085) (lf 3244331) (lf 8117414157133615939724)) (node (lf 56628540137479) (lf 8389402717) (lf 1867876) (lf 56628540137479)) (node (lf 34638307581975) (lf 130857454854342) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 3556974613) (lf 1613893) (lf 8389361724) (lf 3556974613)) (node (lf 18144022437905) (lf 16040730831) (lf 3162443) (lf 18144022437905)) (node (lf 1044936280432255112) (lf 1826911) (lf 138554572243056) (lf 1044936280432255112)) (node (lf 106115288703145) (lf 57731139051561) (lf 106115288703145) (lf 106115288703145)))) (node (node (node (lf 2508919334607006007301) (lf 68723570810925) (lf 62129722662957) (lf 2508919334607006007301)) (node (lf 18143619768329) (lf 15503843527) (lf 17248821441) (lf 18143619768329)) (node (lf 106113677910169) (lf 123709085556937) (lf 3252619) (lf 106113677910169)) (node (lf 62125695688745) (lf 53332622934096) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 40133852274697) (lf 35738356211743) (lf 62129856897103) (lf 40133852274697)) (node (lf 155033153011739) (lf 1679437) (lf 3244301) (lf 155033153011739)) (node (lf 55528357437477) (lf 14899789974) (lf 105563719991326) (lf 55528357437477)) (node (lf 1482805) (lf 486445941139210276) (lf 1482805) (lf 1482805))) (node (node (lf 44533509398541) (lf 35738154827808) (lf 2056437) (lf 44533509398541)) (node (lf 52231030448159) (lf 1695823) (lf 3178801) (lf 52231030448159)) (node (lf 26940786663433) (lf 8389369933) (lf 105565330604086) (lf 26940786663433)) (node (lf 34088551759894) (lf 1908841) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 10470228117) (lf 4899512325) (lf 9445872513900345000124) (lf 10470228117)) (node (lf 53328528793617) (lf 16040845519) (lf 3342667) (lf 53328528793617)) (node (lf 3288703013) (lf 15101321423) (lf 3288703013) (lf 3288703013)) (node (lf 864792845495992488) (lf 7047028777) (lf 864792845495992488) (lf 864792845495992488)))) (node (node (node (lf 2617434119) (lf 95509714816837451367415836) (lf 68726792429613) (lf 2617434119)) (node (lf 17593863946248) (lf 468414498119122952) (lf 141303419248833) (lf 17593863946248)) (node (lf 88521223381137) (lf 132506252353737) (lf 1179664) (lf 88521223381137)) (node (lf 62126769446957) (lf 123710025212113) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 110511187435657) (lf 106115691372703) (lf 132507192058063) (lf 110511187435657)) (node (lf 14631026843) (lf 7315497029) (lf 3277083) (lf 14631026843)) (node (lf 55528894275589) (lf 123709622395033) (lf 131951999451166) (lf 55528894275589)) (node (lf 32988905898004) (lf 134156258156740) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 6493974569610265067656) (lf 141300197695665) (lf 16443547829) (lf 6493974569610265067656)) (node (lf 122608365592731) (lf 5436465167) (lf 3244349) (lf 122608365592731)) (node (lf 468400752277372936) (lf 139103053766813) (lf 109964048269376) (lf 468400752277372936)) (node (lf 12349530262) (lf 62129454243913) (lf 12349530262) (lf 12349530262))) (node (node (lf 17044108140551) (lf 125907840344261) (lf 17248805055) (lf 17044108140551)) (node (lf 53328528777241) (lf 53331750412361) (lf 3162463) (lf 53328528777241)) (node (lf 7315234853) (lf 15101321375) (lf 7315234853) (lf 7315234853)) (node (lf 4094124059) (lf 132506789404873) (lf 4094124059) (lf 4094124059))))) (node (node (node (node (lf 1409359877) (lf 68723570860085) (lf 128108474212521) (lf 1409359877)) (node (lf 1252030385236402182) (lf 56630151028807) (lf 140753462083774) (lf 1252030385236402182)) (node (lf 53330676293657) (lf 62128917192777) (lf 3195245) (lf 53330676293657)) (node (lf 7449485359) (lf 14966972575) (lf 7449485359) (lf 7449485359))) (node (node (lf 40133852209159) (lf 139100905971869) (lf 132507057823949) (lf 40133852209159)) (node (lf 119309428007049) (lf 7969930299079227113608) (lf 3227907) (lf 119309428007049)) (node (lf 123708011454621) (lf 565269) (lf 100066027552796) (lf 123708011454621)) (node (lf 91882494582086001678942224) (lf 9445746397715736690848) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 9887797121271134789636) (lf 1581121) (lf 508967238281003088) (lf 9887797121271134789636)) (node (lf 103914386186389) (lf 15906513101) (lf 3309863) (lf 103914386186389)) (node (lf 30239321546759) (lf 1126021967399051418) (lf 1572928) (lf 30239321546759)) (node (lf 134152768102548) (lf 57181517430822) (lf 134152768102548) (lf 134152768102548))) (node (node (lf 1946361877) (lf 9445602264933595480224) (lf 68726792364093) (lf 1946361877)) (node (lf 1318945) (lf 4058707078566841466894) (lf 3211591) (lf 1318945)) (node (lf 127555698294953) (lf 1135030266232520908) (lf 138551887888456) (lf 127555698294953)) (node (lf 106115288719529) (lf 62129454227497) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 2483200005) (lf 68723839311925) (lf 1941613) (lf 2483200005)) (node (lf 100066162573463) (lf 1468229558850871302) (lf 17249050817) (lf 100066162573463)) (node (lf 106113677910173) (lf 101553901350691461298487312) (lf 3211631) (lf 106113677910173)) (node (lf 1450033) (lf 53332690051105) (lf 1450033) (lf 1450033))) (node (node (lf 40133852209157) (lf 35738356244535) (lf 138554573168844) (lf 40133852209157)) (node (lf 7969822186296669536392) (lf 1794253) (lf 3318163) (lf 7969822186296669536392)) (node (lf 123708011454609) (lf 122060287819926) (lf 138548935098396) (lf 123708011454609)) (node (lf 132503030800529) (lf 59380608049220) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 13825605775) (lf 35738289143856) (lf 132507192107217) (lf 13825605775)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3260715) (lf 8117414157133615890572)) (node (lf 10847144907794660253702) (lf 6510321693) (lf 1884262) (lf 10847144907794660253702)) (node (lf 4161200166) (lf 15973810407) (lf 4161200166) (lf 4161200166))) (node (node (lf 3557007381) (lf 5167980613) (lf 68726725247036) (lf 3557007381)) (node (lf 35736342749209) (lf 14966972615) (lf 3195211) (lf 35736342749209)) (node (lf 385069) (lf 53332689936415) (lf 385069) (lf 385069)) (node (lf 106115288703129) (lf 7584161865) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 1543577607) (lf 68723570810909) (lf 68727060930637) (lf 1543577607)) (node (lf 18143619751945) (lf 126457663258823) (lf 141304224686305) (lf 18143619751945)) (node (lf 106113677910161) (lf 132506252353741) (lf 3187075) (lf 106113677910161)) (node (lf 62126769446959) (lf 53332622934048) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 40134926016521) (lf 35738356146207) (lf 62129856897071) (lf 40134926016521)) (node (lf 120407194837147) (lf 5436448837) (lf 3326221) (lf 120407194837147)) (node (lf 55528894308389) (lf 15101272265) (lf 109961766567966) (lf 55528894308389)) (node (lf 4026966052) (lf 134156258181349) (lf 4026966052) (lf 4026966052))) (node (node (lf 44533509529617) (lf 106115691421881) (lf 2048244) (lf 44533509529617)) (node (lf 3468267126628559306766) (lf 5436465223) (lf 3211569) (lf 3468267126628559306766)) (node (lf 26940786647049) (lf 8389369885) (lf 126456051843126) (lf 26940786647049)) (node (lf 34088551759894) (lf 7047274597) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 12080840853) (lf 6778626117) (lf 9445872513899808129212) (lf 12080840853)) (node (lf 53330676293663) (lf 16040714383) (lf 3178833) (lf 53330676293663)) (node (lf 4094042157) (lf 1843423) (lf 4094042157) (lf 4094042157)) (node (lf 833265998702641304) (lf 132506789404901) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 4764917767) (lf 95509714830349899516968988) (lf 13429734148748914294828) (lf 4764917767)) (node (lf 17593863929864) (lf 468418346611163144) (lf 1157563658807279808) (lf 17593863929864)) (node (lf 106113677893785) (lf 123709085524113) (lf 100065222246416) (lf 106113677893785)) (node (lf 35737416572945) (lf 9445746397716005191888) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 110512261177481) (lf 12953575607) (lf 16175194319) (lf 110512261177481)) (node (lf 1286173) (lf 5167947789) (lf 3211553) (lf 1286173)) (node (lf 10773132750418941878276) (lf 123159866572952) (lf 138549069316126) (lf 10773132750418941878276)) (node (lf 134702591025301) (lf 1892455) (lf 134702591025301) (lf 134702591025301))) (node (node (lf 7674638256168252850316) (lf 141300197630113) (lf 2072827) (lf 7674638256168252850316)) (node (lf 7010483411371519295630) (lf 6375989319) (lf 3277117) (lf 7010483411371519295630)) (node (lf 468400752277356552) (lf 139103322218701) (lf 125357211287616) (lf 468400752277356552)) (node (lf 12752183446) (lf 7047274569) (lf 12752183446) (lf 12752183446))) (node (node (lf 30238650343447) (lf 13691846853) (lf 16040845503) (lf 30238650343447)) (node (lf 53328528777233) (lf 62127843434569) (lf 3211615) (lf 53328528777233)) (node (lf 7315365933) (lf 1827035) (lf 7315365933) (lf 7315365933)) (node (lf 34088887476250) (lf 132506789404841) (lf 34088887476250) (lf 34088887476250))))) (node (node (node (node (lf 2483101701) (lf 68723570860061) (lf 132506789159081) (lf 2483101701)) (node (lf 10671562903) (lf 56629748359175) (lf 137454927200446) (lf 10671562903)) (node (lf 53330676293649) (lf 53331750363153) (lf 3244397) (lf 53330676293649)) (node (lf 4228243495) (lf 1826975) (lf 4228243495) (lf 4228243495))) (node (node (lf 40134925950983) (lf 138551351550132) (lf 139104396091597) (lf 40134925950983)) (node (lf 6789122479188201341064) (lf 8560262142083443753096) (lf 3252619) (lf 6789122479188201341064)) (node (lf 106113677861009) (lf 6241689621) (lf 105563585773596) (lf 106113677861009)) (node (lf 91882494649641645491191824) (lf 9445746396616225063072) (lf 91882494649641645491191824) (lf 91882494649641645491191824))) (node (node (lf 112710479126669) (lf 35738356260897) (lf 508967238281003056) (lf 112710479126669)) (node (lf 121506572230805) (lf 14832738501) (lf 3162411) (lf 121506572230805)) (node (lf 56628540153895) (lf 1810525) (lf 1638472) (lf 56628540153895)) (node (lf 134153036538004) (lf 495453140528185382) (lf 134153036538004) (lf 134153036538004))) (node (node (lf 29138736029701) (lf 9445602264933327044768) (lf 8389492828) (lf 29138736029701)) (node (lf 18144022470681) (lf 14027448519) (lf 3227975) (lf 18144022470681)) (node (lf 127555161366664) (lf 1135030266232520860) (lf 138553766936676) (lf 127555161366664)) (node (lf 106115288719513) (lf 7047258185) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 4630683653) (lf 68723839311917) (lf 68727060930661) (lf 4630683653)) (node (lf 1253401) (lf 13893181639) (lf 17248952545) (lf 1253401)) (node (lf 123705863954589) (lf 123709085573321) (lf 3285391) (lf 123705863954589)) (node (lf 35737416622121) (lf 53332689952801) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 40134925950981) (lf 35738356244511) (lf 138554371768524) (lf 40134925950981)) (node (lf 7969822190145161576584) (lf 1794255) (lf 3326211) (lf 7969822190145161576584)) (node (lf 7084274890716363292816) (lf 14899937430) (lf 1294366) (lf 7084274890716363292816)) (node (lf 132504104607889) (lf 59380608049188) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 13825720463) (lf 35738289143840) (lf 132507057856721) (lf 13825720463)) (node (lf 1302559) (lf 14832738445) (lf 3309867) (lf 1302559)) (node (lf 1384489) (lf 68725987057741) (lf 1966192) (lf 1384489)) (node (lf 4161200150) (lf 15571148998) (lf 4161200150) (lf 4161200150))) (node (node (lf 3556941829) (lf 55530505183301) (lf 9445872513900345131228) (lf 3556941829)) (node (lf 53328528793625) (lf 16040714439) (lf 3244363) (lf 53328528793625)) (node (lf 483375) (lf 192420910841886) (lf 483375) (lf 483375)) (node (lf 101716973658265) (lf 7584161833) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 2617319431) (lf 68723570745373) (lf 68727060930605) (lf 2617319431)) (node (lf 17593863946260) (lf 1646665) (lf 141304224686273) (lf 17593863946260)) (node (lf 123705863954577) (lf 123709085556881) (lf 3219847) (lf 123705863954577)) (node (lf 35737416605737) (lf 53332622835744) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 40134926082057) (lf 34638576148511) (lf 1648379043718479918) (lf 40134926082057)) (node (lf 10604478619) (lf 7315529805) (lf 3277079) (lf 10604478619)) (node (lf 55528088969221) (lf 15101272217) (lf 125354929586206) (lf 55528088969221)) (node (lf 4026966036) (lf 129757943210180) (lf 4026966036) (lf 4026966036))) (node (node (lf 2951623176328392572936) (lf 106115691389105) (lf 16980549861) (lf 2951623176328392572936)) (node (lf 88521357615255) (lf 6376005711) (lf 3244337) (lf 88521357615255)) (node (lf 468400752277372964) (lf 139103322218715) (lf 131953610063926) (lf 468400752277372964)) (node (lf 12752191671) (lf 57731273498665) (lf 12752191671) (lf 12752191671))) (node (node (lf 12080873621) (lf 6778560517) (lf 9335178535360133824700) (lf 12080873621)) (node (lf 18143888220177) (lf 8781650092566125265038) (lf 3211601) (lf 18143888220177)) (node (lf 7315267629) (lf 15101321375) (lf 7315267629) (lf 7315267629)) (node (lf 864792845495894168) (lf 128108608659657) (lf 864792845495894168) (lf 864792845495894168)))) (node (node (node (lf 4765048839) (lf 106115557138589) (lf 13429788193594314162220) (lf 4765048839)) (node (lf 101715094446217) (lf 468418346611146760) (lf 3162371) (lf 101715094446217)) (node (lf 123705863938201) (lf 132505178546321) (lf 1245208) (lf 123705863938201)) (node (lf 62126769446953) (lf 8302034753247350751392) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 110512261243017) (lf 12953575583) (lf 16040911055) (lf 110512261243017)) (node (lf 51129237020685) (lf 7315628109) (lf 3227941) (lf 51129237020685)) (node (lf 10773348923201055662084) (lf 14967087323) (lf 1376296) (lf 10773348923201055662084)) (node (lf 103366442524820) (lf 61029808136231) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 7674638256168252850312) (lf 7121298999747529801888) (lf 16980599003) (lf 7674638256168252850312)) (node (lf 8191210140627843104918) (lf 7449731143) (lf 3309885) (lf 8191210140627843104918)) (node (lf 128105521225897) (lf 123709890863261) (lf 126456722931776) (lf 128105521225897)) (node (lf 106115288719541) (lf 7047274537) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 30238247673863) (lf 15302459589) (lf 140754267521246) (lf 30238247673863)) (node (lf 53330676293661) (lf 62128917192783) (lf 3293535) (lf 53330676293661)) (node (lf 3288719399) (lf 14967070879) (lf 3288719399) (lf 3288719399)) (node (lf 1548349) (lf 128108608430249) (lf 1548349) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b60748233049d 0x11d22b7c493074d 0x6da23ac47908a6 0xe0c195447980d6) (w 0x15ce03580968ae3 0xcb22bac087065d 0x11ca2bbc373051e 0x13b22bcc45d091a)) (q (w 0x1174239457b8a2e 0xdec24983a08afb 0xf6422441198232 0x8f421c84808aff) (w 0x14e429e853b08ba 0xddc197453b8a62 0x160e22e84708b03 0x3722c2c48b0af9))) (q (q (w 0x103423b40dd8216 0xe1c1964587868e 0x12b625684b88b13 0xaa4267850109e1) (w 0x12c426844b982e2 0x116423944d182e2 0xe1c2ba458b844a 0xd8c21384748aeb)) (q (w 0x162e22e858a884f 0x11d20b5c1ab02d5 0x117c1a2458d881a 0x133e26781708b1f) (w 0xac22c8c361074d 0xe9c176833f058e 0x21c29742ed874a 0x76e0ed8542867f)))) (q (q (q (w 0x2a20b5c40702d5 0x68c12945938076 0x165e13582988b2b 0x12922ccc45d08fd) (w 0x4265859b8a26 0x42cd84ee8b3b 0x144c277459b8552 0x2d41ad83448b3f)) (q (w 0x168621483b486b7 0x1152257c4b1095d 0xfac1d844b188be 0x9c42ad45a3826a) (w 0xc141cc45a58aba 0x16a620b84688b4f 0x119a2d5c0790135 0x43413145ad881a))) (q (q (w 0x129c2528000821b 0xdc1f5829a894b 0x16be106846a894f 0xca22d8c079012d) (w 0x1ac0dc45b380c6 0x16762ce81708b6b 0x272265c4cb02e1 0x13bc15445b781ca)) (q (w 0x9c41f1829889df 0xe0405a83448b73 0x3ec29340b588c2 0x127c0004345820a) (w 0xd341ca43818942 0x128603f809a893f 0x2722ddc45d0901 0xdac197406780ce))))) (q (q (q (q (w 0x6da2dec39500f2 0x7322dfc21500da 0x103c23345c18466 0xaa42bd84fc8b87) (w 0xddc1cf457b86de 0xee416483b48b8b 0x171e173839e8593 0x172610880f904a5)) (q (w 0x120a2e5c3710655 0x173e11e85cd86ea 0xeea2e8c37b0905 0xc4c1d345d384d6) (w 0xddc1d245d586ba 0x176604481da8baf 0xa7a2edc40f08d1 0x8f40eb45dd8612))) (q (q (w 0x173e24985ce8bbf 0x2238c42308e1 0xdd419644af895e 0x178e1fa83ce8bc3) (w 0x112a2f2c035053d 0xdd419745e78612 0x17ae11e81d88bd3 0xac22ecc1c90bb1)) (q (w 0x138a2f6c47f08c2 0x167e13c82a90b3e 0x159e2b282710acd 0x17aa2bbc3350aed) (w 0x115c2d045eb83be 0x12ae25580008b43 0x2251c4a30001 0x131c0b840018952)))) (q (q (q (w 0x131e26481708953 0xaa20b8c4cd02e1 0x13b415444c989d6 0x13ae27882a8899b) (w 0x13ea154c4f30551 0x145425444ed8a2a 0x132628a84c88953 0x128a278c5170a09)) (q (w 0x145c26344a38a2e 0x133628b84cc898f 0x138a25fc513097d 0x144c27344e38a26) (w 0x6287800089cf 0x13fa0b8c50f02e1 0x140425544f38a02 0x13ae28084ea8957))) (q (q (w 0x6e225ac4e10969 0x10341dd44e1826a 0x14b227fc46d09f7 0x942280c20b041a) (w 0x8442b645058346 0x144e1f685e68a1f 0xca228ac1050b4d 0xc1414f451780ca)) (q (w 0x179e032809c8b4f 0x6fa2f7c3030731 0x166a2f8c32900c6 0x117424145f38046) (w 0xf44148840a8907 0xbfc18182a88beb 0x56c0e580988bef 0x17ee20884448bf3)))))) (q (q (q (q (q (w 0x112a2fec1470785 0xf322c3c3990b0e 0x110c218814f0bea 0x17fe0cf82528beb) (w 0x180617f83030b35 0x1672301c02b0046 0x4cc09b8605828a 0xd6a303c15d02b6)) (q (w 0x12da1adc45f06fe 0x216042837f8002 0x26c0ad80690036 0xac2f9445f813a) (w 0x1492304c065013a 0x486304851d0242 0x56c03481450b35 0xbfc18186030bf2))) (q (q (w 0x182e03181c68bf3 0x183627585090841 0x26c034807f095d 0x8c257460f813a) (w 0x184e30786118056 0x77c045823b03b1 0x1a403d84ae83b3 0x185604e809b08be)) (q (w 0x12ec10e80b303f9 0x12ac00084df099e 0x56c09b81450286 0x2ce23181b302ba) (w 0x150a0fec0e50b61 0x876072826303be 0x14dc25dc3870905 0x184e30985f689bf)))) (q (q (q (w 0x182c30080110651 0x180c0ae815b028a 0x8fc29846038722 0x3bc10e8617847a) (w 0x17dc3088614843b 0x18560ef81c08c23 0x160c23982cd0855 0x123422c844308ba)) (q (w 0x186603e8096859b 0x17e424384310891 0x24c0e745f98456 0x180c22584130166) (w 0x3ec22e84590bf2 0x772059c0ef020a 0x17e604584138482 0x14cc1c380b30aa6))) (q (q (w 0x2ce08280ef0aba 0x2cc2c386130c21 0xfbc166845908ba 0x86c0b884dc8167) (w 0xb361a485ee82e3 0x12341c3823f0905 0x17be0a383c48b0f 0xd3430482ff0731)) (q (w 0x7fc1298527059a 0x2cc1108225068a 0x180e04981588167 0x184601b8271053d) (w 0x151230dc14503a1 0x18761c38483091a 0x14cc30fc48d04c9 0x188e24684828c43))))) (q (q (q (q (w 0x187e072861f0689 0x67c0c6861d0c41 0x188607280ef0c3b 0x24419482770c01) (w 0x1882300c39100fe 0x180630081cf0456 0x1112310c23f0a89 0x12342fa8583081a)) (q (w 0x51c31085330a72 0xfbc30e822b039a 0x14e6072819f08b2 0xd14290823f0c3d) (w 0x14e22fac0ef01f6 0x99229cc0ef0c02 0x18762468601847e 0x14dc246823f09bd))) (q (q (w 0x3bc0cf85390aba 0xd140ec852489bf 0x123410e452581f6 0x2cc0cf84df0a8a) (w 0x8841128344843b 0xd1c2bc421d843a 0x77c246826889bf 0x4a29bc18d0a86)) (q (w 0x4dc015806904ee 0x8c03d809a8027 0x67c29b85448a73 0x25c03c85ea8a6f) (w 0x4840ef81c300c6 0x137c1cc82ff0606 0x1512090c4590342 0x48629b8121033e)))) (q (q (q (w 0x184c22c84df0731 0x137e17084448387 0x4840cf81c30a89 0x17ca090c21d0166) (w 0xca400182bd05fe 0x1940608399013a 0x8841128527069a 0x67c10e812103fe)) (q (w 0x1fc25240038166 0x30601b809a8167 0xeb2090c07d039d 0x149429041c3881e) (w 0xe6210ec0fb01de 0x136410c42bd8696 0xd2c23344a98952 0xeba292c40f0a43))) (q (q (w 0x7e42544537881e 0x152a2aec1cf08d6 0xe00185510a4a 0x1302103c20708d5) (w 0x12342c145f38956 0x89422c8583881a 0x17d2309c1050a8a 0x184c2fac3450442)) (q (w 0x13242814613831a 0xadc16b861f883e 0x1542310c399072a 0x184e0bb86210c26) (w 0x39429782250c39 0x17d4082854501de 0x13d626484f48beb 0x1ec2cd461d8616))))))) (q (q (q (q (q (q (w 0x188603e852e80f7 0x187401883250139 0x272312c2d704ea 0x13d418580310c16) (w 0x26c00d81588c17 0x89430546278046 0x184c1d68275052e 0xe641ca82d708b2)) (q (w 0x182e001818d0bea 0x274314c0650a45 0xb5c27a830b0062 0x18b612084828c57) (w 0xe641ca860b0c55 0x9d414b818d0bea 0x15440018613075a 0x107c27884d48beb))) (q (q (w 0x161c29a44f1834e 0x3bc2c183ad04e2 0xcc229ac22108b2 0x17c414181f70116) (w 0x16942998225094e 0x53c29a83450ab6 0x4141c4808f067a 0x186c2ac434581de)) (q (w 0x76403480910b36 0x184418082fb0652 0x15942b385630a7a 0xd1608280ef068a) (w 0x14d60bb82b70c3d 0xe641d682710c49 0x11641108583072a 0xe5416b85348ab7)))) (q (q (q (w 0x67430e45358732 0xb5c13a855b0b4a 0xeb41388399072a 0x14d41d685670a6a) (w 0xd1600185f5068a 0x187a29ac02b02b1 0x1244300455b82ee 0x160e00783b28acf)) (q (w 0x166220fc177083d 0x155c2aa84390912 0x26c0a981d08aab 0x17d6007809c8b4b) (w 0x157a300c45d090d 0x166421884390bfa 0x15ea2afc5610912 0x159c298407b80f6))) (q (q (w 0x87c12f81df0aae 0x39410e85450c2e 0x74a10ec0ef020a 0x1574305c18102fe) (w 0x13540bf81a68abb 0x9dc1d584a302b2 0x24c048807f0652 0x87423381770aba)) (q (w 0x41407d818d0366 0x5d4236455d8206 0xeb230dc41b0c27 0x11aa312c41904ea) (w 0x13640d3816f0432 0x186c30484c909a6 0x5be312839905ae 0x12e2264c20308d5))))) (q (q (q (q (w 0x63c264839905ae 0x5be312861b02de 0x14c04d801300f5 0xb5c312816f0062) (w 0x4542b340138732 0x6cc2ae801280a7 0x14ca009c3450006 0x15741ca4115870e)) (q (w 0x4e00183450026 0x14ea0b7c5550ab1 0x741e241d983b2 0x158c3168532868b) (w 0xf0a0ecc16f03b2 0x169229dc18502fe 0x69c26a84a300fe 0x156611081c68aab))) (q (q (w 0x2722aec55f0ac5 0x166a2afc02b00d2 0x76a13ac32904ea 0xb841e0456783be) (w 0x13b41b785a585ba 0x134e29d81a709a6 0x12ba276c02b0be9 0x87c29645f5826e)) (q (w 0x6c1a2452d8442 0x4dc00783b0868b 0x26c04e8345010a 0xe1c29e400f83b2) (w 0x186e14883ce8c13 0x8fc297462b87f6 0x160a317c4830c5b 0x17d429a4583826e)))) (q (q (q (w 0x140e281850b0702 0x70229ac5670a89 0x17d22b3c4590442 0x1e429a45f58a72) (w 0xafc1d946318136 0x5dc27846338572 0x22c0ef853289e3 0x128a31ac1dd03ae)) (q (w 0x2fc022463780fe 0x2fe22c8558808b 0x142a2acc2bf0ab5 0x15a31cc41f09a2) (w 0x142c17184b5008a 0xafc20f855b09e2 0x12242468560896b 0x15c25980448ab7))) (q (q (w 0x27403f8555094a 0x17ac2b140458136 0x114007816f0ab6 0x4dc0a881730786) (w 0xb8c0aa809b00f2 0xdac03d836d05c2 0x55404d81370716 0x5ba007c349071a)) (q (w 0x5440e640458c62 0x6440c084d3008a 0xd2403d836d001e 0x5cc0aa81370136) (w 0x1ea007c38d06d6 0x15a022c5590b06 0x5dc25a84f10016 0x11417183270766)))))) (q (q (q (q (q (w 0x2e319809b013a 0x154202bc327012d 0x7660ec807b8ab6 0xc4171c4f1075d) (w 0x18cc1c6838b0016 0x7340ec400b801e 0xac2cd836d09a6 0x6440c0817f02b2)) (q (w 0x189c319800b02da 0x2e1c6836b001e 0x40c0d384cd09a9 0x1fc2cd400f82e6) (w 0x63410e800f0c16 0x18dc0e8400f826e 0xa2a0c8c1a709aa 0x61400782e50c22))) (q (q (w 0x12bc274853b0306 0x5440c8860b00fe 0xe4410e810302e6 0xeb2007c137031a) (w 0x3e00782b9057e 0x182a0a8c63305c5 0x3c0a8817f0c06 0x2c0c68103043a)) (q (w 0x150a005c0030026 0xaa2007c5ab0a6a 0x11640e341518692 0x60e21c848482ff) (w 0x6462b585690c12 0x17f208ac1150ab9 0x8fc0c884850862 0x2fc0d3c53d0c12)))) (q (q (q (w 0x27403e8063022a 0x1ec0aa800f0136 0x107c19383b2801f 0x18cc31384a50a0e) (w 0xeba05fc55f013a 0x54c28181d9883e 0x2fe3138633017e 0xc009800b001e)) (q (w 0x26c022809c8017 0x894244852a801f 0x1592022c459038e 0x1142b585690c56) (w 0x148a022c063069a 0x14f2145c17f044a 0xa2a0c8c1910482 0x5bc0228191069a))) (q (q (w 0xb74042829d068a 0xdac1c5800f06da 0x18c09b80130006 0x4140aa809b013a) (w 0xc9c253400f8016 0xaa2145c085003a 0x27409b828b0bea 0xa2e08281550136)) (q (w 0x5be0b783870a61 0x7fc127822b03b9 0xd140b7819102fe 0x18720b7c079010a) (w 0x1120bfc19d0516 0x352022c085068a 0x132c117824f03f6 0x5ba042c539094a))))) (q (q (q (q (w 0xbec16d8085008a 0xc007839702fe 0x4dc0cb818f0026 0x55404d809d00c6) (w 0x4c1a4800b020a 0x12bc28581d8801f 0x11608286330c4e 0x3c02284ed0761)) (q (w 0x2c08280130006 0x11624484ba801f 0x7fc127822d0995 0x1fc03184a5037e) (w 0x55409b809b013a 0x7dc05f8197031e 0x53c047800f0392 0x41412280130006))) (q (q (w 0x5d4234400b8016 0xdc04e400f8836 0x4c1a5800a810b 0x4e01184a08017) (w 0x71a005c00b0a95 0x5dc30940bf844a 0x5560be83ae81ab 0xac0ae416f8266)) (q (w 0x5bc0b8402b826e 0x6cc1a6834b03f2 0x5c603c81dc82df 0x117c26c80230701) (w 0x5bc0b682350436 0x94c12881f90366 0x2c1a6834b0056 0xecc0e5805682db)))) (q (q (q (w 0x86c099817d02ae 0x5b4009800109ba 0x7e4015834b069a 0x2c0d9825304a2) (w 0x15e11085508027 0x149c2b1807b0b15 0x15e42a84133868e 0x11642a8416d8a5a)) (q (w 0xd2c1a6813302da 0x4e1a380030026 0x5b2099c1050a89 0x4cc2a8845901f6) (w 0x4e1a380130696 0xc418584a509f1 0x7fc23541338046 0xad415b83ac82db))) (q (q (w 0x56c00d859a82df 0xb5c2af81330136 0x4ce1cc839502de 0xdc19e85bd0135) (w 0xe240478133052e 0x4ce009800b0006 0x18d42ab81af0a39 0x90431a416f8c2e)) (q (w 0x7e40e7855302ff 0x12940be84db0432 0x8c049846708d6 0x64601585330366) (w 0x72e30b86350a85 0x136c10c81f9039e 0x119c23584a502fa 0x3ec0d980230126)))))))) (q (q (q (q (q (q (q (w 0x8e01580ef020a 0x2440e781f90c0d 0x119c1d5832908d6 0xae0ae815b0286) (w 0x3bc082816f0439 0x8e011802b0206 0x14ba048c07d03a1 0x69c317815d870e)) (q (w 0x5fe0bf853282df 0x154c08a81910055 0x41407780fb02fe 0x4cc00180130016) (w 0x4c00180228057 0x2e005802b0266 0x2c03d816f0395 0x4cc07781050006))) (q (q (w 0xa4c17b40038056 0xe1402583110876 0x1164244857c8017 0xe001854a8027) (w 0x1072011c2b708cd 0x13ba015c4eb0a12 0xd2c1ca407b89ce 0xc1f4854a822b)) (q (w 0x63c0cb84ce8007 0x17f416f83c48267 0x12920b7c14707ae 0x121a0bfc5390abe) (w 0x1394146419185de 0x1e41418332832f 0x72e0b685f0834f 0x7020ecc21f037d)))) (q (q (q (w 0xcaa0fdc523043e 0xac210cc28f070a 0x11042cc421b8962 0x74e03c81d2843b) (w 0xe5a11ac0470199 0xa2e17d829905ba 0xeb215cc53b04a1 0x73a16dc26f0832)) (q (w 0xe5a171c07d0466 0x7c14442e58b4a 0xc2e010816685ef 0xc4611881490399) (w 0xf021c0c14b03a1 0xb941c5c2d905aa 0xe361be832a85cb 0xca21c8c17b0279))) (q (q (w 0xa521ebc27700d2 0xd9a1e4c3c905de 0xe921b3c369055a 0x9c40e54369861e) (w 0x1066138829a8397 0x107619b80870b01 0x16ea20fc40d076d 0xc141cb443b891a)) (q (w 0x12861b5839288bf 0x12c61aa82710a2d 0xca2259c1a30891 0x35412944b584e2) (w 0xc6c1d240d5841e 0x179a269c3350977 0xd3419444d581f6 0xcd41ce44d980ca))))) (q (q (q (q (w 0x122423744db8636 0x137619083a288df 0x171a272c43908fd 0xc3c1cf44e986e6) (w 0x82c0db430f86e6 0x11d2278c06d09db 0x44c05544f98446 0xfc05640ab83e2)) (q (w 0x8941b08584815b 0x44608885928a07 0xe8a283c0f50729 0x108c1da4509824a) (w 0x14760f880a68a2f 0x1212293c12700bd 0xc4c1cf452b887a 0x14b61ba84d28627))) (q (q (w 0x14c611980ed049d 0xe82299c0310139 0xdc42c7453586ea 0x11c622b84708a73) (w 0x112229ec20f0b51 0x3d41274553833e 0x155e1be832e8aab 0x173a083c1070a09)) (q (w 0xc6c153450588ba 0x1174211846e8ab3 0x62421b446f88ae 0x156e22d81c48313) (w 0x156a2aec03f015d 0x8b42ce455f83c2 0x11d22b0c1cd0622 0x12ba24bc223092e)))) (q (q (q (w 0xd2c235456380de 0x14e61ab85388acb 0x3ce18380f3072d 0x15a604483370659) (w 0x11022b5c17b08d9 0x15ac0da42f585ea 0xdd42b4456b8426 0x15f613883b08ad3)) (q (w 0x16ea2c0c211049d 0xd441cc45838872 0x12441334351860e 0x10ae168842a8b0b) (w 0xe9a2c5c03f0151 0xc841d242e985d2 0xb44216458f8252 0x160e24485828b4b))) (q (q (w 0xd122d4c3d50789 0x6bc02945ab87aa 0xc3e19a830e80a7 0x18422dec3d5075d) (w 0xf840e143eb87d6 0x8e1a980228387 0xf861ea81350761 0x171e23a842b0199)) (q (w 0x6040fc83450b39 0x7340e88157036a 0x5d40da45cf828e 0x5d60a385cf02ae) (w 0x5640ba80050371 0x173e245859882eb 0x73226ec48f09b9 0x6141e145e783f2)))))) (q (q (q (q (q (w 0xdd419b858e8bd7 0x13e624684f88b1f 0xeb20f4c1e90bb1 0x2e2137c26f0822) (w 0x2e607080e30216 0x166a071c2e90741 0x119420a832904e6 0x17d61ba833285d3)) (q (w 0xc5618a835f0745 0x177a2e8c23f0ba1 0xfa429b45fd83ca 0x5dc3064537826a) (w 0x11aa301c4450892 0x6c0414607841e 0x172a304c1cf039a 0x13140a645cb8522))) (q (q (w 0xe40b144c58956 0x18362f9813e8c17 0x1832308c3050891 0x18360da81b7001a) (w 0x164a309c1e10381 0x9b42cd45938672 0x141e1a585068c2f 0x56a30ec3f50799)) (q (w 0x51c0e64627828e 0x18c6075809a8c5f 0x166a319c06b0131 0x5e40aa463585ae) (w 0x18de10784b882ab 0x9420b8c22b02e1 0x10d425c463b820a 0x18fe1df86108c7b)))) (q (q (q (w 0x72a320c02d0165 0xe441d646438696 0x130409e43918762 0x130627a830c827b) (w 0x4de09b82770761 0xa7a27ac3350b89 0xc741cf45c5806e 0x70e13881c28c8b)) (q (w 0x12e2323c45b0775 0x62c1e14649832a 0xdfc304418b830e 0x2b619c80ac86ff) (w 0x5d22d1c2710b45 0xce42ae4175826a 0x162e19c858a8abb 0x1122325c4570769))) (q (q (w 0x120a326c2e105ae 0xdec26e464f8916 0x1164281437b822e 0x19460ef85de8a07) (w 0x194e09a820b0375 0x195622b82230af1 0x6ee10481390375 0x195e1fd831b0545)) (q (w 0x15040f685670aa1 0x7b403881d88acf 0x44619d811083b3 0x132a32cc23d0a89) (w 0x13ba0c9c1990326 0x19640ee465b86a6 0x115c21183ba8cbb 0x19860f681be8cbf))))) (q (q (q (q (w 0x75a25dc33b0975 0x1872331c23d03ce 0x51c1e3461d8872 0x199e0cf844a8ccb) (w 0x153a334c4290775 0x19ae2a5854d0c3a 0x14a608e812b0a51 0x150a336c231099d)) (q (w 0x10ac23b466f8cc6 0x117422c80cd0026 0x4e038810b044a 0xa620b5c03f02d5) (w 0x152a215c2dd05ae 0x18b413144778ab6 0x13fe0ff84fe8ab7 0x171a338c0150539))) (q (q (w 0x11d422b85cf089a 0x11ce1d1845d08e6 0x19ce1008209099d 0x93a323c40d0c8d) (w 0xcec32246758406 0x19e61a585508cef 0x6d233dc0390151 0x12ca09cc2090272)) (q (w 0x4a428c44b38612 0x6541284519823e 0x9cc30b467d8462 0x19fe03484ae8c2f) (w 0x1512340c179027d 0x100c1da41fb83f6 0x168413e46838846 0x109413d83b68b43)))) (q (q (q (w 0x1a1e01280988d0b 0x121a20fc26b083d 0x4042ca42f585ea 0x171e1b185c68b2b) (w 0x153a336c22d0cd9 0xc1c2f246898d06 0x120417984828d17 0xfd41da42f388ba)) (q (w 0x120e22b84230903 0x145a346c4570771 0x14fc1f4854b08ae 0xfc0b4451787a6) (w 0x7c4348c5470d1f 0x7c434746938a3e 0x1a4e349853e8d1f 0xfbc0a785170a9d))) (q (q (w 0x16d434084788a2f 0x1a560f581c08d03 0x19aa2fec5fd0a85 0x1a5e1f683e707ba) (w 0xbce17984410b75 0x1a322ddc40d0ccd 0x10cc31e45a18b42 0x172e19a85ca8c7b)) (q (w 0x1a12346c37d0665 0x123c2c746858802 0x9be1f1826e8b1f 0x19da2e8c4930ba1) (w 0x115c34146778252 0x5de0bb86388d07 0x1a3a313c3df0c4d 0x5242f5463987fe))))))) (q (q (q (q (q (q (w 0x11ce1b084728293 0x11ca2f5c4570d11 0xcc04e44738916 0x8ac31746898202) (w 0x18a6314851e8d1f 0x9f228bc5170a7d 0x1532150c2a10582 0xf3234cc54b07aa)) (q (w 0x7bc348469b8872 0x5de10081768d23 0x12e1bc804b01c1 0xf421bcc0090761) (w 0x13b4291469d85d6 0x174e20685d289db 0x145e28b85eb0d31 0x9820b5c1f102d5))) (q (q (w 0x1a52130c1ab03e2 0x51c0ba45eb8442 0x7060e0854082eb 0x55c25f80070281) (w 0x10d40a386270996 0x93c0cd866c8283 0x96c02f415784a6 0x17942e9844a80bf)) (q (w 0x5ac2a345e58342 0x1a7e0d481628d2b 0x55a305c60b0a35 0xde20abc4eb0ce6) (w 0xeca033c0670276 0xe8a003c0070012 0x17ac2a04379822e 0x17ae09186448767)))) (q (q (q (w 0x19162a583e70a8d 0x4ec26382010369 0x4e40a684c50986 0xbbe1778440829b) (w 0xcaa1a1c34306c9 0xe8a1b2c375066a 0xffc1e744c38246 0x126c28444c58522)) (q (w 0x50e0a18604898f 0x7721f8c3f10c21 0xf9422345098112 0x35c19743e5881e) (w 0x35e29c83570742 0x35c05bc0b70a71 0xd5c1d0811f088f 0xabc2e5821c8c0b))) (q (q (w 0x8761ab839d0636 0x113419583cd0529 0x14e40618475089e 0xd5c1ce83a1055e) (w 0x87406b83a1025e 0xd5c1ce83210c0a 0x30c09284468187 0x2da061c3570742)) (q (w 0x87406183230246 0xe841ce82ad055e 0xeb205bc0d706ae 0xdcc1b440c384e2) (w 0xc431840d7866a 0x87617585ce825f 0x14d2191c2e70529 0xda624c83370256))))) (q (q (q (q (w 0xcdc09583750749 0x87415844478932 0xda41ab835d0736 0xdc405b421d888e) (w 0x35c0fe8576816f 0x10fc14983ca83fb 0x105c207860c86af 0x35426484ca86bb)) (q (w 0xe6e1ba864e86d3 0xca400a80090b35 0xf121e5c097013a 0x16ac04d80170032) (w 0x11ac2648636888f 0xd2c2c78548889b 0x1266115839a88eb 0x179229ac2430735))) (q (q (w 0x142c21045398612 0xc0c2fd442189a2 0x142e10681b68607 0x5921acc3590561) (w 0x68c305458f8356 0x83412645cb831a 0x78e0f185d88bcb 0x148c24583370b21)) (q (w 0x13c407282f90a92 0x150412884490c22 0x5a40b381ef031a 0xfb4259851b0072) (w 0x17ee19b83a48b23 0x3942a483750916 0x154c12883f105f2 0xfb42c8853f033e)))) (q (q (q (w 0x66c136842087e3 0x184422282990b72 0x1524118822d060a 0x8ac284839b0a86) (w 0x10e42a783ed07e2 0xf3c1e682830862 0x1522118c5470aa2 0xd7c1ac43f1883a)) (q (w 0x1086108846a86b3 0x16461a383590a46 0x16e421683b70a95 0xe7c17c83170542) (w 0xdd419b81290b22 0xf3c149828308c6 0x10c42a784b30a36 0x107c2a54605879a))) (q (q (w 0xc140e184450532 0xa0c3028549083f 0x10c434d854f079e 0x1a6c2a783ed079a) (w 0x634185853e879f 0xc143088553053a 0x8c41e785468617 0x1922118c5450a9a)) (q (w 0xff42a5854f001e 0x13ac099853f07f2 0x13cc145836e801f 0x91c3368271072a) (w 0x110c23586070cd6 0x15442a4849d0696 0x121c242845d083a 0x150c119852f070e)))))) (q (q (q (q (q (w 0xf4c2a2822b0a12 0x71a099c5470462 0x8340e085410146 0x114c197846b03fe) (w 0x9c17d859a8147 0x189420c8299005e 0xff4335853f04e2 0x28c23f849d0886)) (q (w 0x151414183890696 0xf4c2a3854d07a2 0xe1c1f884630462 0x14fa013c52f067e) (w 0xfe422b83bb0b76 0xa642dc826b0a96 0x12242a4854f060a 0x9c2a885990b9e))) (q (q (w 0xf441418545070e 0x151c11883d30a9a 0x174c14c40278a5e 0x153c0cf83050896) (w 0xfe41fa84570a7e 0xdd42e7402f87a6 0x109c1be82b08147 0x7fc2a7848909ca)) (q (w 0x152407a855508be 0xf44149845d0146 0xf3e22d8540848f 0x67c20685e50776) (w 0x152c1fc853f0cce 0xbe4150854f0b72 0xd641d0839f091e 0x15241ba8337023e)))) (q (q (q (w 0xf4c12385510a0e 0x91e1e882930506 0x1544051849f0a91 0x91c29180e90b02) (w 0x7a4017840a848f 0x121c2a484890486 0x151422e80a30b32 0xbe2a383d10506)) (q (w 0x9441cc8023001d 0xd2c07a836d0992 0x28e2dc854a801f 0xbe40e3854f08b6) (w 0xe841cf8071091e 0x83408f83590a82 0x1604127852303fe 0x121c044824287e3))) (q (q (w 0xc5c1588461065e 0x148c28d8359073e 0xfc407280e901e2 0x15440078549066e) (w 0x33c123836b005e 0xa0c1498133004e 0x151c2a6854507a2 0xc5c1cf400f8462)) (q (w 0x143c28d85190b22 0xcfc15885430966 0xe342b483750a9e 0x10c421c843f0bc2) (w 0xfe42a54027866e 0x111429f840f005f 0x153c2a483050aa6 0x10c41e98439004e))))) (q (q (q (q (w 0x14bc07a845e804f 0xdac1ba83870a92 0x73c00d814c81d3 0x150c2a58541039a) (w 0x14bc0f483f90026 0x3d429f83470a46 0x154c1c9819501fe 0x1534182861108be)) (q (w 0xb0c158401387a6 0x2dc00dc3a50742 0x4a624583370252 0x73c0ab80d10af5) (w 0x150c0ca80130856 0xfe42a5841103d2 0x7bc2a084450a9a 0x154c29f86110b96))) (q (q (w 0x55a009c3d3060a 0x150400982490516 0x152c0f782710822 0x7a41fc85cb0a86) (w 0x154c22281950a7e 0x4a42a483050c22 0x153c259851b01d2 0x9c2a88439087e)) (q (w 0x10c41e985470a8a 0x1534118800f0792 0x14fc0cf83e4801f 0xfec1ff854b0a9e) (w 0x15342a2861b07ee 0xcfc2c44013801e 0x150c11980278a5e 0x1522074c22b0a12)))) (q (q (q (w 0x94407a82430736 0x4a606785450392 0x1424044847d0659 0x3a401381290a86) (w 0x14fc2a7819f0a8a 0xce414884c507f6 0x10c400985510c36 0x4e007854d0a8a)) (q (w 0x4c013c29107a1 0xa62007c54d001e 0x86a009c38b050a 0x15d429a4129851e) (w 0x1142a74133866e 0x93c2ff852f0456 0x4cc2a480ff0ada 0x150c2a285230452))) (q (q (w 0x8b4126404583fe 0x14f40cf85530282 0x123c17c854f081e 0x11ac1a383a1073e) (w 0xcdc1ba83df08d2 0x15442b28549023e 0x7bc29f8045044a 0x3c0e381c503fe)) (q (w 0x150c2a0851f0a8a 0x3fe1aa8420808b 0x1544099c45d08a9 0x1c42a2852301fe) (w 0x1a4429f41418a82 0x5361e983dd07be 0x14bc2a383390ae9 0xd54108856d0396))))))))) (q (q (q (q (q (q (q (q (w 0x116c0de85510a96 0x1c40a0852308b2 0x5062a185410a8a 0x3c4058803b0a35) (w 0x14bc119824f01ca 0x146a01dc3390aea 0x11d4297824f01e2 0x1524275841d0cda)) (q (w 0xb6c2a7841b0026 0x30c13881cb0c86 0x7fc01d85470386 0x3c0a68551037e) (w 0xa1c2cd403b8a8a 0x74a058c5a905b6 0x151c19c833101d2 0x5bc2d482830162))) (q (q (w 0x7bc29f8147026e 0x116c2a8854b0076 0x150c0a0804508b2 0x3c2a0814d0a8a) (w 0x147c2a081e30a3e 0x164c03181b68077 0x934072819d0a36 0x8ac044820d049e)) (q (w 0x1160f4853f0a12 0x2c622b827b0cd1 0x4a605884570251 0xcc209bc3830561) (w 0xe0c19641298252 0x67c0bb4141851e 0x94412785bd031e 0x15220abc13501ea)))) (q (q (q (w 0x90429781570bd2 0x7a429f82b30456 0x1142a881290a96 0x22419c800f0a8a) (w 0x155c15840458a12 0x22419c8141008a 0x4a61be8136808b 0x153c22e848908e1)) (q (w 0x7fc106819f0aa2 0x152407a855504a2 0x14bc094832f066e 0x4de29f822b0a8a) (w 0x5062d0865f0811 0x14240448413026d 0x1142a385a30a96 0x322044c1e90a7e))) (q (q (w 0x18402780d9013e 0x153c023831900ba 0x6340ce819f0a36 0x93c126852301ca) (w 0x118c10685bf044e 0xaac11581b30a8a 0x1024163846e80bb 0x1742a885a10282)) (q (w 0x151c2d1854b0112 0x17640f4853f008a 0x11600783bd0a12 0xbd202ec68f0a85) (w 0x11741c380b908de 0x5d4297833f0a96 0x1740a383bd0b82 0x82c2a8852306c6))))) (q (q (q (q (w 0x1142a18545041a 0x17600783df055a 0x67c14e82d9086d 0x164c31386650a8e) (w 0x134010801d0a22 0x42c053856109a2 0xcfc09883870172 0x7440da822d0a5e)) (q (w 0x148c31783110b82 0x6dc031806d00de 0x51c1ef82ad0556 0x14fc0f9805d0d1e) (w 0x150c0d98545001e 0xd7c189401d808a 0x226037837e80bb 0xce404fc2950665))) (q (q (w 0xaac00783bd065e 0x1141218387010e 0x109a043c51f0076 0x15442a780a78912) (w 0x8cc0ff820d020e 0x46c297851b036e 0x3662a184ed0216 0xe6c08f8501036d)) (q (w 0x153a06cc0d90a92 0x1a642a3810b8d0a 0x4c61de83dd07b2 0x32c08380470a35) (w 0xe1c29780bb0466 0x11741cd84870a92 0x29c2a7844101b2 0x82c2a8852306c6)))) (q (q (q (w 0xef40db81ff041a 0x2ee2a182ad0556 0x170429783870c01 0x12ac053814b0882) (w 0x7fc10686730aa2 0x742053c2ab077a 0x129409f814b0b56 0x27a065c4cb097e)) (q (w 0x14bc19f858b070e 0x934129823301ca 0x13c067808881b3 0x11c0e6805b0296) (w 0x146c116811b0072 0x6340b981a30196 0x6d400e814f0556 0x1bc2788523014e))) (q (q (w 0x3c04383110176 0xec02285430a8a 0xef42a780d90a3e 0x29c031801d0556) (w 0x2ec03784f10a46 0x1142a180870622 0x151428f800f0076 0x3c426b81a480b7)) (q (w 0x93c0a58089094a 0x5cc065822d039a 0x29c0da801d029e 0x2ec03784f10a46) (w 0x151400780870622 0x147c01d80450a86 0x59a067c05b0886 0x13420181ad0072)))))) (q (q (q (q (q (w 0x4e41c380b90a96 0x8cc065852f067e 0x16c067824d045a 0x1bc29180a7036a) (w 0x21c18880bb09e2 0xaac156801d029e 0x1142a18545001e 0xcca00ec03b0a3e)) (q (w 0xce414a405b85e2 0x4a4158832f0d1a 0xabc02d80b8810f 0x29e1158129010e) (w 0x22202dc05b01c1 0x29c0db81cd0296 0x150c00e852f067e 0x3c1de803b008a))) (q (q (w 0x1e433d40b98a3e 0x18c31781cf0a7e 0x152428d8337036e 0x93c07280f501e2) (w 0x151400780b90466 0xec28f80450a86 0xac424580b68173 0x122c07140bb866e)) (q (w 0xcdc1b0811f0176 0x73c03c832e8177 0x8ac0c880e88197 0x1544094845d0196) (w 0x2e40228543041a 0x151401d851f003a 0x73c03c80868197 0xac41ad852f0466)))) (q (q (q (w 0x82c2918543077a 0x11405c820d0aa2 0x151400e800f0076 0xc0425c40cf8a3e) (w 0x13440a880f50732 0x19cc256860881b3 0x32c19c854701b2 0x150c18880cf05a6)) (q (w 0x148c05d8549001e 0x11410685510416 0xec05c82010412 0x38e2a2851f003a) (w 0x14bc071833f014d 0x32c19c854701b2 0x152418880cf05a6 0x8242a885230176))) (q (q (w 0x2e4106820b0402 0xec0228543003a 0x147c2a2800f077a 0x14fc010851c803b) (w 0x7428f868b053e 0xa1c1e3403b860e 0xe1402d40458296 0x8ac00e851f0226)) (q (w 0x16e28f83bd010e 0x5e4053c18b0971 0x2e60db81b903f2 0xec11182350a35) (w 0xd1c1a583270aa2 0x38205dc063003a 0x146c02683070942 0x42426684bc8197))))) (q (q (q (q (w 0x33e00e8245072a 0x52c143867103a1 0x4241c784bd0946 0x184052858481b3) (w 0xbe4182854f035e 0xcb406780d90732 0x32c028804702ba 0xef42a382950176)) (q (w 0x1bc155822b0226 0x4c405c806d0a46 0x147c19f805b0566 0x11e00e82450a5e) (w 0x5d40d0810b0a95 0x146c29f80210c4e 0xce42c9858b0152 0x4c405c8063008e))) (q (q (w 0x14bc089805b0566 0x11e28f833f003a 0x44433b80c700ed 0xcb4178804d052a) (w 0xcdc1bb80e101be 0x37c1c2804c80b7 0x11c2a4404d81ba 0x6cc1de822b00b6)) (q (w 0xcfc00e852f0226 0x18fc14e40478a3e 0x6ac183854f07b6 0x16c12f8549031a) (w 0x842ae8547077a 0x147c08981f1015e 0xf7414e405b803a 0x2a6138854a814b)))) (q (q (q (w 0x13a42a483070149 0x36c1968283052a 0xef406380c500b6 0x8403b855d0a8e) (w 0x147c08981f1015e 0x8fc026405b803a 0x74297811300b6 0x1dc28d851f067e)) (q (w 0x8fc21d404d8366 0x6dc21882e90aa2 0x6ac2a786110a26 0x15240b183dd031a) (w 0x52c02683370142 0x44c0f8855d0a8e 0x147c19f801d0a5e 0x185c01d404d8a36))) (q (q (w 0x2ac19b854907ba 0x151c0a5851b009a 0x44c29f81f10aba 0x147c19f801d0a5e) (w 0x1440d4860a8077 0x52c0f880890076 0x11c31781cd0a7e 0x1a4a01dc01d0a3e)) (q (w 0x177428d404787be 0x58a01cc0210072 0x7c401f855d04ba 0x18bc0e7853f00f2) (w 0xe62026c01d0a3e 0x17dc028c39301a6 0x16e1a5856b09a2 0x12442a885490a9e))))))) (q (q (q (q (q (q (w 0x8dc11c848d0926 0x13601d801d009a 0x16e11c823700b5 0x35c1ba83590741) (w 0x148c08e805b0a92 0x8ac17985510b7e 0xce401d83bd003a 0x2262a7804d0a3e)) (q (w 0x2b42ae811d00ed 0x73c29f807903e2 0x7428f80890c5e 0x4a429540778366) (w 0x1e42a58685010e 0x18bc0e881750456 0x5ac29f814707be 0x7428f804d00ee))) (q (q (w 0x10f404f404d877a 0x1bc2cd4077890a 0x1dc09482b30172 0xf741de80790102) (w 0x226248822b0a8e 0x4740db806d0a45 0x6ac130826703fe 0x7440a3853f03e2)) (q (w 0x147c11584910112 0x226026803b003a 0xa7c15b813b0b35 0x8413880c30afa) (w 0x6ac20181630a96 0x14fc04081f10b1e 0x147c044862f039e 0x151c1ee803b003a)))) (q (q (q (w 0x185c01c4089809a 0x204044854f02c6 0x14fc0f8803b039e 0x1342a383dd0c5e) (w 0x166201cc51f003a 0x18441b58431091a 0x147c10e854901e6 0xc94174409f803a)) (q (w 0x144c1df835d0532 0xc2404f85510892 0xe40c681a90a36 0x73c0e6853f0102) (w 0xf7401d801d0c5e 0x2242a7804d0a8e 0xe9417583588073 0x124c1ba83a1090a))) (q (q (w 0x15242948523066e 0x7428f805b0b7e 0xe411580890a9e 0x1234179403b8076) (w 0xe4115803b0aa2 0xe61de801d0112 0xee00e83d3008d 0x1104158834108fd)) (q (w 0x147c01c866e808f 0xc8c1954039803a 0x4ac2498375074a 0x13628f801d066e) (w 0x116c02dc16d0381 0x15241a586430a96 0x740f68297009a 0x1362a885410a3e))))) (q (q (q (q (w 0x1592044c6950a7d 0x29c0ea409f83fe 0x81c0a58081042e 0x9dc291859b08d6) (w 0x27c0df85f100e2 0x15d42a5852f0c4a 0x150c1a5805b08b6 0x1342a383390bb2)) (q (w 0x7b41de814d0aa2 0x147c01c8541003a 0x11e161804680b7 0xe9426980d70742) (w 0x1524095849306ea 0x1342a3833900b6 0xe428f801d077a 0x88422c81c0809b))) (q (q (w 0x7b4026805b8a82 0x7428f80390a82 0xdb41c583928073 0xd2c19c85750a5e) (w 0x151c01c805b0aa2 0x13601d801d0a3e 0xb542a786650111 0xd2c1c982ff05b2)) (q (w 0xec01c801d0a3e 0x14fc089855c8103 0xb74332852f067e 0xe404082e106da) (w 0x147c337803b0a8e 0x18b43114089803a 0x58a050c36b06da 0x14fc01f855d04b2)))) (q (q (q (w 0x8ac0e7862f00f2 0x152a01fc01d0a3e 0x1a54058853f02ea 0xfc31182f30252) (w 0x1340448551091a 0x19bc2a383bd0076 0x15fa01dc01d0a3e 0x6340d5854f0866)) (q (w 0x6bc133403f82c6 0x10cc093854f0922 0x18bc332851b0456 0x8401f853f006a) (w 0xa1417d83dd014a 0x147c33780390076 0x11c1d2403b803a 0x124c1ba84bb0742))) (q (q (w 0xb4c1de85470676 0xec2a4812b0072 0x6a01fc51f003a 0x124c19b8375071a) (w 0x7401d85490256 0xfc14b82950a3e 0x6e1de803905a6 0x152405880810aa1)) (q (w 0xb7419c85e1010e 0x151c16983bd0506 0x152c0a381d100f2 0x150c0f8853f02de) (w 0x147c00e801b03ce 0x1a14043403b8072 0xec1e384330a9e 0x7440b780790a96)))))) (q (q (q (q (q (w 0x51c01c82d3077a 0x150c0f8853f07be 0x147c00e801b03ce 0xa141e2403b8a8e) (w 0x150c0a383df0076 0x6c0f881e70a7e 0x6e00e851f0072 0xe624983750bf5)) (q (w 0xee1da82c90859 0x11941dd84570aa1 0x180424e403f881a 0x8ac1b58431090a) (w 0x12e4117857a808f 0xc2c2dc802e809b 0x13416982dd0882 0xdac221845d090e))) (q (q (w 0x14fc115810508be 0x18440ca819b0aa6 0xc141f68445057e 0x19e4122801d0a2a) (w 0x117c1c48443008e 0x91400e8515020a 0x119426f84b8805f 0x4141278675069e)) (q (w 0x7431d81950336 0x190404e4047848a 0x184c0318543012e 0x19cc2a08459038e) (w 0x91400e84eb09de 0xfc051404d83fe 0xb74215844504d6 0x13201fc30505c2)))) (q (q (q (w 0x11c2a8803f0692 0x18ec0cf81950a7e 0xfb4127845f0a2a 0x91400e8105060a) (w 0xf44149821a807f 0xbe017803e808f 0x14bc29f80ef0181 0x1e4045851f03ca)) (q (w 0x15140ee850903ae 0xbc2a18659005e 0xa0c2cb83ba807f 0x1954291404d8852) (w 0xd1c1a5834d0aa2 0x151418283930103 0x2e40e64087805e 0xaa42a68563077e))) (q (q (w 0xa0c21882df07a2 0x111420684f88113 0x15e422c85410112 0x154429180190446) (w 0x16e41a4834d0b4e 0xbc2a282710386 0x21c2a58393068e 0x21e182803f07da)) (q (w 0x12d413780050b35 0x16e400c80870856 0x152c13883e3053e 0xb42cd4089860a) (w 0x13bc273828d0036 0xa7c00c80890692 0xf8c13885b90856 0x22604383050a96))))) (q (q (q (q (w 0x11e1e8804d008d 0x22401780810a89 0x11e22b8046809b 0x153400d80ef06dd) (w 0x133421884fd008e 0xea404383050c06 0x65a023c5510112 0x25400284a30036)) (q (w 0x9b414c83290032 0xc140268399008e 0x161c297400587da 0x154405080048033) (w 0x160178545010e 0xe6402880d1039d 0x15ec20a8466808f 0xccc19f833c80a3))) (q (q (w 0x114c24383c90656 0x9ac206823f0776 0xb742158445083e 0xc1414b838905c2) (w 0x21c1b5802f0a8a 0x14429783ed0112 0xfc1828005008e 0x15ea002c04d010e)) (q (w 0xa7c136834b008e 0x1401f829d05ba 0xfe043830507da 0x6c0a786810765) (w 0x10c41e8854d0812 0xee42778603097e 0xb7401f855108ae 0x9ac13682730506)))) (q (q (q (w 0x110c1f6829f053a 0xbc2a28305052e 0x1404483a9010e 0xbe03d8288800b) (w 0xc0c1e1801f05ba 0x150200fc0050782 0x18c0358629017e 0x115c22a403f811e)) (q (w 0x151200fc01f0a96 0x6608280ef0032 0x139c1e182f70781 0xbfc166800509de) (w 0x7c00d8019072e 0x150200fc3d908ba 0x1ac01f804788b2 0x117422c8454807f))) (q (q (w 0x6c3398478809b 0x14621984eb086a 0x19742c386210a85 0x1342a080510a8a) (w 0x7c01f809700f2 0x6600d8019059a 0x7e00184e10a81 0x152c1ff853f007e)) (q (w 0x642a6861b07ee 0x16a026c0050a8e 0xac2028c54103da 0x10fc246838d0b8e) (w 0x1b40ff8523023a 0x4d427081b500c6 0x147c00e833900a2 0xfdc29f854b009a)))))))) (q (q (q (q (q (q (q (w 0x186c148802707fe 0x151c22180190a9a 0x14dc29f4019800a 0x7400d854d0c72) (w 0xfdc30d40278a3e 0x19840138540809b 0x18c00c855103fe 0x147c00e804d0a96)) (q (w 0x142a3801b0a9a 0x1534026854b0bb6 0x154400285470036 0x14942a840278032) (w 0x27c0e3405b8032 0x152c035854108b6 0x1544031802700b6 0x13ec23340278032))) (q (q (w 0x116c1a5832904d6 0x16e01380190aa2 0x14fc1c981930c99 0xf4c20282ff09c6) (w 0x441db859f04f2 0x151c0dc832904d6 0x10340db8205000a 0x15041a58467082a)) (q (w 0x1544013854b00b6 0x642a885250032 0xb2c1608060800b 0xb14030401184fa) (w 0x441dd842d0b4a 0x1cc0e340118246 0x93a013c4590033 0x152401381ff0932)))) (q (q (q (w 0x7407c808f000a 0x62013c523048a 0x9c2a2805700a2 0x9e22c84630366) (w 0x1544291835502d9 0xa441b24051804e 0x116c047801880af 0x154402885c30a96)) (q (w 0x15442918355004e 0x124c2eb4019804e 0x14bc19a831d025a 0xc403e85470a36) (w 0x152404e8097010a 0x2a42a3405b800a 0x15c22d83550652 0x19842a681c100c6))) (q (q (w 0x6428f801b03da 0x148c0d980050a92 0x6602880270aa2 0x154400c80ff0a89) (w 0x4200cc523004e 0x9e0fb816102be 0x14622d85db0a95 0x25c12781710a85)) (q (w 0x166a036c0ed0a62 0xa64016802505fa 0xcd414185470536 0x142a485e90bea) (w 0xac413d854680f7 0x12e425582d3005a 0x61c00b822d0cda 0x1e404c81d1039e))))) (q (q (q (q (w 0x14bc2fc854300f6 0x9ac22a846100da 0x11a420684170776 0x176c2a5846b06a6) (w 0x10c008401780a2 0x1b6013855f0362 0xc741cf834708d5 0x146c091806d066a)) (q (w 0x18c23b83750b2a 0x176c2a5803b002e 0x1524221824500a2 0x118c0478019000a) (w 0x11ac1a3856e802f 0x64092831d066a 0xe8a028c0050a92 0xddc070805980b2))) (q (q (w 0x96c03c807d0a5e 0x441a3809904ae 0x14fc021846b006e 0x18540f580630a86) (w 0x152c22d81c1038e 0x23c0d984430bb6 0x64092821f08c6 0x142a480510a8e)) (q (w 0x1532028c0170a8a 0x6842a38627009a 0x150c29f85390062 0x116c0e0861503d6) (w 0x14428d85db0a96 0x6cc00b8545043e 0x52425440178032 0x24c0e840518332)))) (q (q (q (w 0x51c2f380510c4e 0x14600c80bd0366 0x12c070835900b1 0x95c12d852f06ee) (w 0x264008807900fa 0x10c29c80370a36 0x1442a6804d0a8e 0x7ac2a1853f00b6)) (q (w 0x110c12281250c2a 0x23c00c80050a92 0x7040e3806308c6 0x6cc00b81ff08b6) (w 0x9c344851a8023 0x23c0fb84050a8e 0x40429940278a8a 0x3b42fc852e8097))) (q (q (w 0x25c0b8825080a3 0x184c29f819f00a2 0x18c0088545004e 0x116c01d81c1038e) (w 0x6cc00285490886 0x5c0ff84630032 0x1fc003859c8023 0x1e04b809d0cfa)) (q (w 0xbe427a81c30a8d 0x3b4125852f0896 0x142a4800701ca 0x119c1a3820f0406) (w 0x2d41584007881e 0xcd410c805d06b2 0x43c1bb82710a8e 0x150c171852f075a)))))) (q (q (q (q (q (w 0x103c00c80050a92 0x102c1e640278a8a 0x18f42a6405780ae 0x67c1f2843100ae) (w 0x110c01381e10a7e 0x152c31280050a92 0x9e2a2820f0406 0x22c04b80ed0a5d)) (q (w 0x1c2a181db00f2 0x151401381bf00c6 0x15ba003c54b03fe 0xdc2a38335063a) (w 0x3ac28d869f0a7e 0x1f404c80970042 0x150c00285490a5e 0x119c1a385df0ba2))) (q (q (w 0x7040df845300c6 0x152c20781ff0366 0x152400c8007024a 0xfac2a34027800a) (w 0x4641d1833505f2 0x142a483770926 0x15e2078467068e 0xc741d3804f00bd)) (q (w 0xdc2a38335061e 0x4bc04c851b0042 0xd1c02b852f00fa 0x103c002854908ce) (w 0x8ac24985cc80af 0x174429740598242 0x18c0e3845300b2 0x77c29f854300ae)))) (q (q (q (w 0x1c092802703d6 0x7fc00c80050a92 0x1e00b80110a96 0x152400385030aa1) (w 0x14fa003c019000a 0xfbc2a68547098a 0x72008c3d907da 0x1a00bc51f03b2)) (q (w 0x1e00c80170022 0x152a008c2e70d39 0x1314026853f0a6e 0x147a00bc0070a82) (w 0x14bc1d08059066e 0x148c2e8812506b2 0xec1ab85bf08a6 0x124c1ba85fd07f2))) (q (q (w 0x441ac40198aa2 0xdd419b80390742 0x156a008c1250926 0x7d423c81ff00fa) (w 0x9e28f85410392 0x1e4013865d0a85 0x147c03580370132 0x16fc29181250022)) (q (w 0x70c2a580190a7e 0x110c2a880170a8e 0x124c12280070a82 0x14ba008c0050a92) (w 0x147c2a1822b0242 0x874282839b0b0e 0x12141778332802f 0x14bc04681210456))))) (q (q (q (q (w 0x6c047849306ea 0x146a00cc1c90a9a 0x15fc0d485470612 0x11040c681f503fa) (w 0x121413282630862 0x6dc0ff8019047e 0x124c1ba84430392 0x6c04780050a92)) (q (w 0x6600385410a9a 0x2640fe80370a8d 0x14fc24280790882 0x150c2fe823d0cba) (w 0x16fc29181250032 0x442a6801b00d6 0x124c12283750886 0x1c2a080170aa2))) (q (q (w 0x146a008c0050a92 0x39409182510346 0x148c1cd84730456 0x7fc106820b0aa2) (w 0x23c0358075036e 0x15040088545003a 0x142a48375000e 0x1e2c683ac800b)) (q (w 0x46045823b03b9 0x18ca00cc0690955 0xd2c1c94027806e 0xee1aa81ca8073) (w 0x50a02bc18b0571 0x3f41a84059840a 0x11e40ff800680b7 0x1761b8832e800f)))) (q (q (q (w 0x195a02fc1eb0b1d 0x8c1cc406d8522 0xdc26a40238696 0x20633f868880f7) (w 0x1292043c123074d 0xe02044c02d004a 0xa0c1e0408b868a 0x1a42cd408d8656)) (q (w 0x25624881828127 0x27e29d84470b39 0x153a050c2cb04f9 0x28e2a880050906) (w 0x153a052c0050cd5 0xadc25c40a7800a 0x94c127846d0302 0x149a054c0d50992))) (q (q (w 0xd417c851b035e 0x9c420c82990042 0xa4c2a3853f009e 0x18ac1e983fd0506) (w 0x19ac34d843907a2 0x153c28f801b0a9a 0x129c29f4035800a 0x19ac1fe828304e2)) (q (w 0x13e34d843907a2 0x14bc11581210069 0xd611e8543047e 0x2ae002862b0a9d) (w 0xe741ac828f0ae1 0x123c18d8375066a 0x27a056c0050a9e 0x71c22d854b0d32))))))) (q (q (q (w 0xb5c1e5806300d2 0xd2c08a82bd0046 0x2b42a4863b020a 0x84410785410a46) (w 0x15340ff8203041a 0x2b429140af8156 0x93c08280f90a92 0x742a2822b015e)) (q (w 0x2c60028516815f 0x153c21184010c95 0x19c04f40b5800a 0x2b42a4863b020a) (w 0x6dc10582010a46 0x115422c85410376 0xfc05880b50a96 0x1534057855108ba))) (q (q (w 0x742a2822b0156 0xca41a3800680cf 0x15042a5864504e2 0x151c22a845908ae) (w 0x153c22e8489007e 0x13c2a64007800a 0xf02027c0050a9e 0xa7a04fc5a90312)) (q (w 0xca41a58089061a 0x27c143867f0d12 0xaa426684f70a1a 0x9c4312801309de) (w 0x113 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910703620),(1,1026920227352682521),(2,113),(3,16980181017),(5,1085494517682135185),(7,12886155366),(8,12953510047),(9,468430991397560388),(11,16980385985),(12,222652782518278),(13,843800),(14,1572888),(15,8412170214502985572372),(17,68725986926624),(19,328791912607850518),(21,4132561619851139448876),(23,351322557209174022),(26,1581247),(28,68725987065936),(29,6789217039383924383773),(31,16978747413),(34,4058752127207096115207),(35,16980549684),(37,292756517445337105),(38,15504023753),(39,6845702169),(40,100609676288025),(41,1085473625686139025),(43,468430990457823264),(44,309503447969474754900004233220),(45,563003284634443793),(46,123709756735638),(47,1085495066498605225),(51,13490454719),(54,8892371098751481749700),(59,77380144821929768694300822),(61,436889298781052953),(64,15089765450803017031686),(66,328785314934104084),(67,77379554481080115716661393),(68,309518863581680971965115408409),(69,57181517307911),(70,999917871914877031),(72,30239120154649),(73,351322554054647814),(74,1085494518689046718),(80,13423386765),(81,15504023676),(82,835684),(83,240),(84,37782326428701179400126496),(85,1892553),(86,15101141149),(89,1787959290313760772),(90,16980418761),(91,1153060607929049304),(106,563000535318634528),(127,8389140509),(134,77378373754336014710857885),(138,68725987065888),(153,2072820),(158,14905203422929881440260),(170,57181383139373),(183,463926292258414633),(191,1787951594202193945),(211,14898749463),(224,134153036562484),(229,6789217039383924539465),(253,1098979476295385116),(314,3726656676937343221764),(325,3837359659931050475552),(336,14027382981),(340,27381055564),(356,134155989721293),(365,563007134804582473),(369,35737819144217),(370,468430992605569056),(374,77379554463061318557016224),(394,77380144799411770892746909),(417,1135030266232406171),(428,123709890871453),(435,138553499295900),(436,14610384306913283522592),(444,77379554490089513994674321),(445,1085491220019667089),(456,88255422209536210590040068),(485,3394552232117081939988),(487,16443547700),(491,55531511422981),(496,463926291520200745),(501,454907547728814105),(524,468429891483254792),(547,3837386693620690788359),(550,4612100392479160279086),(571,101167217672292),(572,4026966041),(576,1099010816069132517),(587,9335137998564367016093),(591,53332622442525),(594,26642268164),(597,27179139076),(599,27447574532),(600,563005483657699353),(602,55531511816212),(608,4132503062610623168528),(609,77379554490089513994657937),(611,72846082666534654589804701),(612,68725651284027),(613,217707194990636),(615,222105241501740),(617,9445818456959444656288),(620,53330877587481),(621,9445818456959444811977),(622,8892344075504718184593),(629,27179728972),(634,8302025739450019217567),(639,9003042540049753153628),(645,68723839246356),(656,8389492833),(662,1153054010859135136),(665,184665178586120209),(684,72846340934460285912645768),(690,8389402684),(691,106113140752436),(697,29139205824534),(699,123708951306390),(702,57181383237668),(705,139104396042430),(707,16980123807),(711,1085495066498629801),(717,42886053806084),(721,55530236583977),(724,56631627399206),(726,15905824860),(727,68725651284021),(728,83015275585556),(729,9999974468),(730,3557064729),(731,88512363921416),(735,8389042205),(738,3837283095438514528281),(740,562985690770677785),(746,77380587521266241387438240),(753,132506655170758),(756,15101264022),(757,68010268698602296885616785),(758,1153052361390407884),(759,468430990793433129),(761,19662946308),(775,1842002486311985160),(779,42885852995590),(780,247715573772001300),(781,15571149001),(782,16175128805),(783,4575296993366853124140),(786,68726456885325),(787,463901001410486280),(788,10470227989),(789,16175128777),(791,56629010030633),(794,427886499921444868),(797,436884902143983641),(801,6789217039383924580425),(802,15302459497),(803,125907236200557),(808,12953510069),(809,3726535066004918345748),(813,217711691669582),(814,12282150976),(815,139104396026052),(817,12953510041),(823,12953264182),(833,139104396026025),(835,328776518169952263),(836,328798508603834385),(843,860233),(844,15436906601),(845,16175136999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1884139,get4 s1884139 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1884139 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xd1c04fc3210985 0x3fc194851b0a46 0xd2c2a483750d12 0x2be002854f0652) (w 0xd1c1ba84dd0a35 0x11ac2a480e50202 0x71c0ff8565049e 0x18c035854108b6)) (q (w 0x2242a5854f015e 0x2be0028697009e 0x150422d84ff038d 0x9ac031806b064e) (w 0x119c32385408163 0x48c26e40b98b5e 0xd1c1a5854906ea 0x3fc28d85230172))) (q (q (w 0x153c13580b10d12 0x1a5c02780890a96 0x6140464089800a 0xd2c1458023089a) (w 0x152419e863b020a 0x224057848f08f6 0x142a7822b009e 0x1c2a88697011e)) (q (w 0x742a280670a8e 0x19e0498328809f 0x29a044c69b014d 0x163c053408d8cbe) (w 0x1b619a806c8127 0x111a057c3e70831 0xd402740b187aa 0xb401284ae8173)))) (q (q (q (w 0x17cc1c840258c1e 0xca2006c3b1001a 0xd4c260402d8c2e 0x2f6168842e8177) (w 0xe6205fc0eb02fd 0x69c1e240a98152 0x1fc34340c183a2 0xd2c1eb82748187)) (q (w 0xad403f8634818b 0x25c1cc809d0012 0xd3403284d9093e 0x1e42b9400981f6) (w 0x8c1b683ca80ff 0x3bc035834b022a 0x31e0ef85408047 0x39403c8629012d))) (q (q (w 0x17602e82b08197 0x4b431485330a35 0x14b428f80e5024a 0x24a067c53f0936) (w 0x198c06781e5080e 0x1502049c547014e 0xc2a040cf8ca2 0x3261a180c88007)) (q (w 0x162043c361010d 0x3460da80598426 0x74202cc06f00b1 0x87c2a040d181a2) (w 0x35e2d6845081a7 0x1502038c0710a81 0x71c2a040d983da 0x1d60d9807481b7))))) (q (q (q (q (w 0x150206ec1eb0a81 0x6cc0fa40df83c2 0x38e0e5854081c3 0x1502074c6430a81) (w 0x11dc2a040eb83f6 0x17e02f854081e3 0x56201dc03b0a81 0x133a079c1b900b2)) (q (w 0x12dc04182370472 0x29a000c0010956 0xc52041c37509a6 0xc841bc40f5821e) (w 0xe6182803881f7 0xd9c05082c70191 0x3f62d980da8193 0x4f207fc20d0ac9))) (q (q (w 0x2ba00cc0690032 0xca2034c29f05aa 0x7c429f40af88ca 0x42613e808c820f) (w 0x14fa064c0c90199 0x29c1e983f300be 0x44600d854c8217 0x23c1ba8035012a)) (q (w 0x442089c549014e 0xaa08ac0ab011e 0xadc01c84b505f6 0x14c29740398726) (w 0xac01c851b06da 0x29c2a3803b00b6 0xaec06c8523000a 0x11ac0be81ff0652)))) (q (q (q (w 0xd2c031811308ce 0xae08a811300e2 0x151c06c80e901e1 0x159c08981150056) (w 0xe60b4853e8057 0xee02882450039 0x4ca027c04f03ad 0x16dc2ea4047808e)) (q (w 0x1460538495007e 0x14e1b883730561 0x30202dc48f09b5 0xba038c27b00a6) (w 0x18940b785a90116 0xa5c1ef80710a96 0x29c315854d028e 0x154012402f8a7e))) (q (q (w 0x9f415982a90982 0x9fc2f1854d0c4e 0x171414d82d50506 0xbc2a3803707e6) (w 0x9ac29f8005014e 0x15dc02e40258712 0xdd402d402f866a 0x16e0538281058e)) (q (w 0x20c05680cb005d 0x18ac088808f091e 0xbe053805b04f6 0xf3c19980e500fd) (w 0xb0416482950746 0x123c01782ab058e 0xbc13e8375014e 0xbb202dc0a70c3a)))))) (q (q (q (q (q (w 0x126c09585e30542 0x147c00e8111066e 0xaa202dc0a700b6 0x17603380bb0102) (w 0x154401f86890981 0x44297405d80ba 0x2ec32d8543017e 0x151400b8551004a)) (q (w 0xb54143806700ba 0x9f415985c50536 0x14fc088854d006e 0x16c1e9840307ea) (w 0xe241358005014e 0xbc13f802f0a8e 0xbe1f08002804b 0x2c430f80190189))) (q (q (w 0x17c2a2810505ca 0x187a00cc53f02f6 0x3341a580e505ca 0x1d403581ff0652) (w 0x14fc203801908f2 0xeb4291817b005e 0x1a6404784d90762 0x29c31581110a9a)) (q (w 0x152c13f826b000a 0xa0416582c70566 0x1a6200cc0250a92 0xbe1e986450c36) (w 0xd2c2b281ff01f9 0x1ac240811080b7 0x119c02d8329081a 0x125c2a2405b8696)))) (q (q (q (w 0x1ec0428523020a 0x151c29f82c7007e 0x1a0c21181090222 0x29c2a880a3016a) (w 0x17600c80250a92 0x47402680a10191 0x1514291851f0222 0x83410a806300d6)) (q (w 0xf3c2b2832903fe 0x174231834b00b6 0x942a4826b014e 0x1c00e40198032) (w 0x148c3298046804b 0x152c24a8335010e 0x146c18f8019011a 0x29c2a2801d0096))) (q (q (w 0x11c00f8548808f 0x152c29f803f004a 0x742a88019011a 0x7740598542803f) (w 0x8ac0fc80290996 0x94c31d851b02aa 0x840b3818d035a 0x29c04b809d00f2)) (q (w 0x960828057020a 0x8414780510561 0xc6c2ac80b70546 0x942a48495066a) (w 0x101c2a6802f007e 0x2342a580a70c56 0x151400f80070032 0x1972003c551003a))))) (q (q (q (q (w 0x91430c85430b62 0x5c2a480ef007e 0x160a00bc5870a5e 0x5c0538111006a) (w 0x14fa003c551000e 0xf9c0344017880e 0x960d5853e803f 0x14fa014c4030a7d)) (q (w 0x37429f403f87fa 0x12e0d6853e808f 0x14fa01ec03d0a7d 0x59429f404d81be) (w 0x16e0b3853e80a3 0x382021c14f0085 0xf3c1dc405d829e 0x41c01f805080bf))) (q (q (w 0x23c00d800f0222 0x3e047801d004a 0x7202fc02900bd 0x29200ec08f0056) (w 0x151a00dc08f0036 0x29c088806d0afa 0x4d41f4808f0032 0x2015c01b003a)) (q (w 0x16406881cd002a 0x15140be866f01e6 0x1bc07f83af08d6 0xac2a4834b0372) (w 0x1c00d83e9026a 0x29c007801d011e 0x9c03c865c8003 0x14bc01185490126)))) (q (q (q (w 0x151400385430022 0x14ba007c0010a3e 0x2441158491021a 0x7240a3862f00ba) (w 0x428f80a7001e 0x148c106854503fe 0x1ac0db8007042a 0x151a007c0010a3e)) (q (w 0x153405385a30c56 0x3e00780a5001e 0x126c029809f0081 0xd2c012854900b6) (w 0x142c2338545068e 0x16fc291842500d6 0xa400c83b7081a 0x428f80a7001e))) (q (q (w 0x126c26d4011800e 0xd1c28580110a8a 0x119c1a5854900a6 0x428f806b081a) (w 0x641db8425000e 0x3e053800f0052 0x16d41d580af08f1 0x2b42a3401180d6)) (q (w 0x148c29082710a92 0xbc00885bf075a 0x152c000851f000e 0xfc044400f801e) (w 0x26c28f4011814e 0xcd42f440158002 0x123c242843900ee 0x1e403e852f06ee))))))) (q (q (q (q (q (w 0x147c053822b002a 0x20c2a340158002 0x5600a81cc8037 0x2742a582710019) (w 0x51c0a583dd00be 0x428f8019014e 0x1212006c015001e 0x342a684390172)) (q (w 0x36053848f06ea 0xd64297810f09e9 0x26c147862900fa 0x51c00b82a3013a) (w 0x1b418d83350a9a 0x29c00a800d0a8e 0x36000851f0032 0x342a180b903b9))) (q (q (w 0x428f809b00f2 0x3c026804e801b 0x428f800d006e 0xb6c14284ea802b) (w 0x132402b83c1099e 0xd1c2a6843101aa 0x123c1bd801108a2 0x18405e802f0a96)) (q (w 0x12c1908021022e 0x1c23180330a36 0x147c006803700be 0x29c00c800f0002) (w 0x542a182e30a5e 0x56000851f0a8a 0x18416780d30091 0x11c09683a304d2)))) (q (q (q (w 0x8400780150936 0xcc28d804b0642 0x428f800d006e 0x17aa00ac375014e) (w 0xdd42e4852306b2 0x54c2a180930a8a 0xc428d83c50bde 0xa0c14783d3002e)) (q (w 0xcd4152854d054e 0x542a3806d0636 0x428f8019014e 0x360068021000e) (w 0x3c200ac03504c5 0x34c03985230962 0x428f8007002a 0x29c24d800d01ca))) (q (q (w 0x1e403b4015801e 0x1941ba80950132 0x126c06982550a46 0x11c01b8297014e) (w 0x5400780010a3e 0x3ec1678048803b 0xddc19081af00c2 0x39c07b852f0a36)) (q (w 0x34072851f0a46 0x11c02180a70936 0x540078001052e 0xd64169802c8043) (w 0x18c26380c3068e 0xee41dd80db089e 0x5140334023879e 0x131c02a834702b6))))) (q (q (q (q (w 0xfac00f82f90982 0xdc1c482710c4a 0x7c011854a803f 0x147c00c80a7000a) (w 0x11c00680070002 0x3c08580c70a86 0xdd4010801d002a 0x394053849b0036)) (q (w 0x123c2694005801a 0x14bc1bb80a701ca 0x34000851f01da 0x10e400585ec802b) (w 0x3d4080851b0a9a 0x29c07c8523091e 0x1514076852f06ee 0x34000851f000a))) (q (q (w 0xf740a380c08017 0x4c022859a8037 0x9c431283d70862 0x17c025854b01ae) (w 0xd1c00583dd0036 0x542a3848f06f6 0x146c297832106ee 0xec08080ed0a86)) (q (w 0x6405380050a8a 0x1c00780010a3e 0xb5c0544005801a 0x33c027400b8732) (w 0x1034290400d801e 0x4e00183cf0776 0x3c00c800d009a 0x147c0028549000e)))) (q (q (q (w 0x64009400d8002 0x1c0028549001e 0xda2009c0010a3e 0x560588057094a) (w 0x41400a80110a99 0x152c017854507ae 0x29c009805f008e 0x1524007834b0032)) (q (w 0x1c000851f000a 0x151408180148023 0x153401e80250a36 0x5c055803900a2) (w 0xbc07183d70a8e 0xd2c053854b0006 0x147c0028549001e 0xe00880070002))) (q (w 0x7fc082800b0729 0xc1e781c101d6 0x342a180090022 0x147c00285490696) (w 0x3800f0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h41 h44 h60 h64 h81 h106 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u41 Z2917 41) 57)
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u42 := (R (R u81 Z3996 81) u106 106)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u107 := (R u81 (R Z3998 u43 43) 81)
  have u123 := (R u127 (R u121 (R u107 Z3037 107) 121) 127)
  have good : Claims4 f s1884139 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z1501,Z2685,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z529,(R (R (R Z1763 u66 66) u97 97) u106 106),(R u127 (R Z3259 u123 123) 127),Z529⟩,⟨Z794,Z2022,Z3756,Z794⟩,⟨(R u21 Z1131 21),(R u127 Z2424 127),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z141,Z1539,(R Z2778 u53 53),Z141⟩,⟨Z606,Z1845,Z3318,Z606⟩,⟨Z817,Z2057,Z3940,Z817⟩,⟨Z1201,Z2484,Z1201,Z1201⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u127 Z1598 127),(R (R Z2855 u87 87) u117 117),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z697 u142 142),(R u101 Z1932 101),Z3495,(R Z697 u142 142)⟩,⟨(R Z908 u17 17),(R u101 Z2310 101),(R u81 Z3984 81),(R Z908 u17 17)⟩,⟨(R (R Z1336 u82 82) u89 89),(R (R (R Z2615 u49 49) u59 59) u179 179),(R (R Z1336 u82 82) u89 89),(R (R Z1336 u82 82) u89 89)⟩⟩,⟨⟨Z405,Z1654,(R u127 (R u121 Z3143 121) 127),Z405⟩,⟨Z775,(R u37 Z1972 37),Z3613,Z775⟩,⟨Z1035,Z2371,Z4075,Z1035⟩,⟨Z1422,(R u60 Z2658 60),Z1422,Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1511,(R Z2698 u124 124),(R u1 Z39 1)⟩,⟨(R u107 Z548 107),(R (R Z1787 u33 33) u43 43),(R u127 Z3292 127),(R u107 Z548 107)⟩,⟨Z798,Z2030,Z3816,Z798⟩,⟨(R u21 Z1142 21),Z2435,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z152,(R (R Z1550 u86 86) u93 93),Z2796,Z152⟩,⟨Z613,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),Z3323,Z613⟩,⟨Z821,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3952,Z821⟩,⟨Z1225,Z2541,Z1225,Z1225⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z1614,(R (R Z2884 u64 64) u184 184),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z718,(R u101 Z1937 101),Z3519,Z718⟩,⟨Z954,(R u42 Z2340 42),(R u81 Z4000 81),Z954⟩,⟨Z1341,Z2626,Z1341,Z1341⟩⟩,⟨⟨(R u42 Z474 42),Z1658,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u42 Z474 42)⟩,⟨Z780,(R u101 Z1986 101),Z3651,Z780⟩,⟨(R (R Z1039 u82 82) u83 83),(R Z2381 u106 106),Z4152,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1428,(R u60 Z2662 60),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1516,Z2765,(R u1 Z45 1)⟩,⟨Z566,(R u107 Z1799 107),(R u127 Z3299 127),Z566⟩,⟨Z808,Z2047,Z3825,Z808⟩,⟨Z1188,Z2450,Z1188,Z1188⟩⟩,⟨⟨Z158,Z1558,Z2806,Z158⟩,⟨Z617,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3328,Z617⟩,⟨Z894,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3965,Z894⟩,⟨(R (R Z1230 u86 86) u87 87),(R (R (R Z2565 u49 49) u58 58) u178 178),(R (R Z1230 u86 86) u87 87),(R (R Z1230 u86 86) u87 87)⟩⟩,⟨⟨Z353,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2909,Z353⟩,⟨Z731,(R u101 Z1941 101),Z3525,Z731⟩,⟨Z990,Z2345,(R u81 Z4014 81),Z990⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2646 u83 83) u113 113) u123 123),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z497,(R u42 Z1726 42),Z3206,Z497⟩,⟨Z785,(R u101 Z1997 101),Z3668,Z785⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u107 Z2409 107),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1437,Z2666,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1521,Z2770,(R u1 Z92 1)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1839 u44 44) u164 164),Z3306,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z813,Z2053,Z3896,Z813⟩,⟨Z1195,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1195,Z1195⟩⟩,⟨⟨Z184,Z1570,(R u127 Z2837 127),Z184⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R u37 Z1910 37),Z3428,(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨Z901,(R u107 Z2258 107),Z3974,Z901⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R Z2591 u82 82) u113 113),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z389,Z1640,(R u121 Z2979 121),Z389⟩,⟨Z764,(R u37 Z1961 37),Z3598,Z764⟩,⟨(R (R Z1013 u28 28) u148 148),Z2359,Z4063,(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u60 Z2652 60),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z512,(R Z1735 u33 33),Z3210,Z512⟩,⟨Z789,Z2011,Z3691,Z789⟩,⟨(R u21 Z1081 21),Z2417,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1449 21),Z2677,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1504,Z2686,(R u1 Z36 1)⟩,⟨(R (R Z534 u9 9) u43 43),Z1765,(R u127 (R Z3260 u123 123) 127),(R (R Z534 u9 9) u43 43)⟩,⟨Z795,Z2025,Z3810,Z795⟩,⟨(R u21 Z1132 21),(R u127 (R u107 Z2425 107) 127),(R u21 Z1132 21),(R u21 Z1132 21)⟩⟩,⟨⟨Z149,Z1542,Z2790,Z149⟩,⟨Z607,Z1865,Z3319,Z607⟩,⟨Z818,Z2060,(R u81 Z3942 81),Z818⟩,⟨Z1202,Z2485,Z1202,Z1202⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1600 u87 87) u93 93),Z2859,(R (R Z191 u66 66) u67 67)⟩,⟨Z700,(R u101 Z1933 101),Z3500,Z700⟩,⟨Z941,(R u101 Z2311 101),(R u81 Z3986 81),Z941⟩,⟨(R Z1337 u89 89),(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z1337 u89 89),(R Z1337 u89 89)⟩⟩,⟨⟨Z459,Z1655,Z3158,Z459⟩,⟨Z776,(R u37 Z1973 37),Z3635,Z776⟩,⟨(R (R Z1036 u82 82) u83 83),Z2375,Z4077,(R (R Z1036 u82 82) u83 83)⟩,⟨Z1423,Z2659,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1512,(R Z2699 u124 124),(R u1 Z40 1)⟩,⟨(R u107 Z557 107),(R (R Z1789 u33 33) u43 43),(R u127 Z3293 127),(R u107 Z557 107)⟩,⟨Z804,Z2034,Z3817,Z804⟩,⟨(R u21 Z1144 21),Z2437,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z155,Z1553,(R (R Z2802 u86 86) u117 117),Z155⟩,⟨Z614,(R u101 Z1889 101),Z3325,Z614⟩,⟨Z822,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3957,Z822⟩,⟨Z1226,Z2560,Z1226,Z1226⟩⟩,⟨⟨Z335,Z1620,(R (R Z2885 u64 64) u184 184),Z335⟩,⟨Z721,(R u101 Z1938 101),Z3521,Z721⟩,⟨Z956,(R u42 Z2341 42),(R u81 Z4002 81),Z956⟩,⟨Z1358,(R (R Z2641 u113 113) u123 123),Z1358,Z1358⟩⟩,⟨⟨(R u42 Z475 42),Z1712,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u42 Z475 42)⟩,⟨Z782,(R u101 Z1987 101),Z3661,Z782⟩,⟨(R Z1041 u82 82),Z2382,Z4163,(R Z1041 u82 82)⟩,⟨Z1431,Z2663,Z1431,Z1431⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1518,Z2766,(R Z61 u130 130)⟩,⟨Z570,(R u107 Z1808 107),(R u127 Z3300 127),Z570⟩,⟨Z809,Z2048,Z3854,Z809⟩,⟨Z1189,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1189,Z1189⟩⟩,⟨⟨Z159,Z1559,Z2812,Z159⟩,⟨(R (R (R Z640 u5 5) u9 9) u45 45),Z1905,Z3375,(R (R (R Z640 u5 5) u9 9) u45 45)⟩,⟨Z896,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3966,Z896⟩,⟨Z1288,(R (R Z2567 u58 58) u178 178),Z1288,Z1288⟩⟩,⟨⟨Z369,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2931 121),Z369⟩,⟨Z734,Z1958,Z3545,Z734⟩,⟨Z995,(R u42 Z2346 42),Z4050,Z995⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2647,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R u42 Z1727 42),Z3207,(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨Z786,(R u101 Z1998 101),Z3670,Z786⟩,⟨(R u21 Z1077 21),(R u107 Z2413 107),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1442 u124 124),(R u60 Z2667 60),(R Z1442 u124 124),(R Z1442 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1525,Z2771,(R u1 Z102 1)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1842 u44 44) u164 164),Z3310,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z814,Z2054,(R u81 Z3899 81),Z814⟩,⟨Z1197,Z2463,Z1197,Z1197⟩⟩,⟨⟨Z185,Z1585,Z2838,Z185⟩,⟨(R (R (R Z670 u69 69) u73 73) u93 93),(R u37 Z1911 37),Z3446,(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨Z903,Z2267,Z3977,Z903⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2592 u82 82) u113 113),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z400,Z1650,(R u121 Z2981 121),Z400⟩,⟨Z766,(R u37 Z1962 37),Z3601,Z766⟩,⟨(R (R Z1014 u28 28) u148 148),Z2365,Z4067,(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),Z2653,(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩⟩,⟨⟨Z517,Z1750,(R u127 Z3247 127),Z517⟩,⟨Z790,Z2016,Z3750,Z790⟩,⟨(R u21 Z1083 21),(R u127 Z2418 127),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u21 Z1455 21),Z2679,(R u21 Z1455 21),(R u21 Z1455 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1507,Z2689,(R u1 Z37 1)⟩,⟨(R (R Z538 u9 9) u43 43),Z1771,(R u127 (R Z3262 u123 123) 127),(R (R Z538 u9 9) u43 43)⟩,⟨Z796,Z2028,Z3811,Z796⟩,⟨(R u21 Z1133 21),(R u107 Z2426 107),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z150,Z1545,Z2791,Z150⟩,⟨Z611,Z1866,Z3321,Z611⟩,⟨Z819,(R u42 (R u41 Z2126 41) 42),Z3945,Z819⟩,⟨Z1205,Z2486,Z1205,Z1205⟩⟩,⟨⟨(R Z272 u5 5),Z1606,(R (R Z2880 u64 64) u184 184),(R Z272 u5 5)⟩,⟨Z703,(R u101 Z1934 101),Z3505,Z703⟩,⟨Z944,(R Z2325 u105 105),(R u81 Z3988 81),Z944⟩,⟨(R (R Z1338 u82 82) u89 89),(R (R (R Z2618 u49 49) u59 59) u179 179),(R (R Z1338 u82 82) u89 89),(R (R Z1338 u82 82) u89 89)⟩⟩,⟨⟨(R u42 Z472 42),Z1656,Z3178,(R u42 Z472 42)⟩,⟨Z777,(R Z1983 u167 167),Z3644,Z777⟩,⟨(R (R Z1037 u82 82) u83 83),(R Z2376 u106 106),Z4112,(R (R Z1037 u82 82) u83 83)⟩,⟨Z1425,Z2660,Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1513,Z2753,(R u1 Z43 1)⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1791 u33 33) u43 43),(R u127 Z3294 127),(R (R Z559 u67 67) u73 73)⟩,⟨Z806,Z2035,Z3820,Z806⟩,⟨Z1182,Z2439,Z1182,Z1182⟩⟩,⟨⟨Z156,Z1554,(R (R Z2803 u86 86) u117 117),Z156⟩,⟨Z615,(R u101 Z1891 101),Z3326,Z615⟩,⟨Z823,(R u107 (R Z2218 u105 105) 107),Z3959,Z823⟩,⟨Z1227,(R (R (R Z2562 u49 49) u58 58) u178 178),Z1227,Z1227⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2888,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z723,(R u101 Z1939 101),Z3522,Z723⟩,⟨(R Z959 u17 17),(R u42 Z2342 42),(R u81 Z4004 81),(R Z959 u17 17)⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2642 u83 83) u113 113) u123 123),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u42 Z478 42),(R u42 Z1723 42),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u42 Z478 42)⟩,⟨Z783,(R u101 Z1995 101),Z3663,Z783⟩,⟨(R u21 Z1044 21),Z2391,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1432,(R u60 Z2664 60),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1519,Z2767,(R u1 Z90 1)⟩,⟨Z576,(R (R Z1814 u67 67) u97 97),Z3304,Z576⟩,⟨Z811,Z2051,Z3866,Z811⟩,⟨Z1191,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1191,Z1191⟩⟩,⟨⟨Z160,Z1561,Z2813,Z160⟩,⟨Z648,(R u37 Z1906 37),Z3380,Z648⟩,⟨Z898,(R u107 Z2254 107),Z3969,Z898⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R Z2589 u82 82) u113 113),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z373,Z1633,(R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123),Z373⟩,⟨(R Z748 u143 143),(R u37 Z1959 37),Z3546,(R Z748 u143 143)⟩,⟨Z1001,(R u42 Z2348 42),Z4058,Z1001⟩,⟨(R (R (R Z1367 u25 25) u59 59) u155 155),(R u60 Z2649 60),(R (R (R Z1367 u25 25) u59 59) u155 155),(R (R (R Z1367 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u42 Z1729 42),Z3208,(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨Z787,(R u101 Z2000 101),Z3689,Z787⟩,⟨(R u21 Z1078 21),(R u127 (R u107 Z2414 107) 127),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R Z1444 u124 124),Z2674,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1526,(R Z2776 u53 53),(R u1 Z103 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1843 u44 44) u164 164),(R Z3316 u124 124),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z815,Z2055,Z3902,Z815⟩,⟨Z1199,Z2482,Z1199,Z1199⟩⟩,⟨⟨Z186,(R u127 Z1586 127),(R u127 Z2840 127),Z186⟩,⟨Z671,(R u37 Z1912 37),Z3470,Z671⟩,⟨(R Z904 u17 17),(R (R Z2275 u106 106) u124 124),Z3979,(R Z904 u17 17)⟩,⟨Z1330,Z2594,Z1330,Z1330⟩⟩,⟨⟨Z403,Z1652,(R u127 (R u121 Z3132 121) 127),Z403⟩,⟨Z771,(R u37 Z1969 37),Z3602,Z771⟩,⟨(R (R Z1015 u28 28) u148 148),Z2369,Z4071,(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),(R u60 Z2655 60),(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩⟩,⟨⟨Z518,(R (R (R Z1760 u66 66) u97 97) u106 106),(R u127 Z3257 127),Z518⟩,⟨Z792,Z2017,Z3752,Z792⟩,⟨(R u21 Z1085 21),(R u127 (R u107 Z2420 107) 127),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R (R Z1470 u25 25) u61 61) u157 157),Z2680,(R (R (R Z1470 u25 25) u61 61) u157 157),(R (R (R Z1470 u25 25) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1510,Z2692,(R u1 Z38 1)⟩,⟨(R u107 Z545 107),Z1775,(R u127 (R Z3263 u123 123) 127),(R u107 Z545 107)⟩,⟨Z797,Z2029,Z3813,Z797⟩,⟨(R u21 Z1140 21),(R u127 (R u107 Z2427 107) 127),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z151,(R (R Z1548 u86 86) u93 93),Z2793,Z151⟩,⟨Z612,Z1870,Z3322,Z612⟩,⟨Z820,(R u42 Z2135 42),Z3946,Z820⟩,⟨Z1206,Z2487,Z1206,Z1206⟩⟩,⟨⟨Z288,Z1609,(R (R Z2881 u64 64) u184 184),Z288⟩,⟨Z704,(R u101 Z1936 101),Z3517,Z704⟩,⟨Z945,Z2329,(R u81 Z3994 81),Z945⟩,⟨(R (R Z1339 u82 82) u89 89),(R (R Z2619 u59 59) u179 179),(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩⟩,⟨⟨Z473,Z1657,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z473⟩,⟨Z778,(R u101 Z1985 101),Z3645,Z778⟩,⟨(R (R Z1038 u82 82) u83 83),(R Z2378 u106 106),Z4146,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1426,(R u60 Z2661 60),Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1515,Z2764,(R u1 Z44 1)⟩,⟨Z565,(R u107 Z1796 107),(R u127 Z3298 127),Z565⟩,⟨Z807,Z2042,Z3823,Z807⟩,⟨Z1187,Z2444,Z1187,Z1187⟩⟩,⟨⟨Z157,Z1556,(R (R Z2804 u86 86) u117 117),Z157⟩,⟨Z616,(R u101 Z1895 101),Z3327,Z616⟩,⟨Z824,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u81 Z3962 81),Z824⟩,⟨Z1228,(R (R (R Z2563 u49 49) u58 58) u178 178),Z1228,Z1228⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2897,(R (R (R Z352 u67 67) u69 69) u87 87)⟩,⟨Z724,(R u101 Z1940 101),Z3524,Z724⟩,⟨Z989,Z2343,(R u81 Z4010 81),Z989⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2644 u83 83) u113 113) u123 123),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u42 Z479 42),Z1724,Z3205,(R u42 Z479 42)⟩,⟨Z784,(R u101 Z1996 101),Z3665,Z784⟩,⟨(R u21 Z1050 21),(R (R (R Z2408 u43 43) u45 45) u63 63),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1434,(R u60 Z2665 60),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1520,Z2768,(R u1 Z91 1)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1818,Z3305,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z812,Z2052,Z3868,Z812⟩,⟨Z1193,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1193,Z1193⟩⟩,⟨⟨Z161,Z1565,(R (R Z2830 u53 53) u63 63),Z161⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R u37 Z1908 37),Z3427,(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨Z899,(R u107 Z2256 107),Z3973,Z899⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R Z2590 u82 82) u113 113),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z375 u136 136),Z1637,(R u121 Z2977 121),(R Z375 u136 136)⟩,⟨Z751,(R u37 Z1960 37),Z3547,Z751⟩,⟨(R (R Z1011 u28 28) u148 148),Z2358,Z4061,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),Z2651,(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u42 Z1732 42),Z3209,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z788,Z2009,Z3690,Z788⟩,⟨(R u21 Z1080 21),(R u107 Z2415 107),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1445 u124 124),Z2676,(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1538,(R Z2777 u53 53),(R u1 Z104 1)⟩,⟨Z605,(R (R Z1844 u44 44) u164 164),Z3317,Z605⟩,⟨Z816,Z2056,(R u81 Z3921 81),Z816⟩,⟨Z1200,Z2483,Z1200,Z1200⟩⟩,⟨⟨Z187,(R u127 Z1589 127),(R u127 Z2849 127),Z187⟩,⟨Z689,(R u37 Z1913 37),Z3491,Z689⟩,⟨(R Z906 u17 17),(R u101 Z2304 101),(R u81 Z3982 81),(R Z906 u17 17)⟩,⟨(R (R Z1335 u82 82) u89 89),Z2613,(R (R Z1335 u82 82) u89 89),(R (R Z1335 u82 82) u89 89)⟩⟩,⟨⟨Z404,Z1653,(R u121 Z3137 121),Z404⟩,⟨Z773,(R u37 Z1970 37),Z3603,Z773⟩,⟨Z1033,Z2370,Z4072,Z1033⟩,⟨Z1421,(R u60 Z2656 60),Z1421,Z1421⟩⟩,⟨⟨Z520,(R (R (R Z1762 u66 66) u97 97) u106 106),(R u127 (R Z3258 u123 123) 127),Z520⟩,⟨Z793,Z2019,Z3755,Z793⟩,⟨(R u21 Z1130 21),(R u107 Z2421 107),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1500,Z2683,Z1500,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
