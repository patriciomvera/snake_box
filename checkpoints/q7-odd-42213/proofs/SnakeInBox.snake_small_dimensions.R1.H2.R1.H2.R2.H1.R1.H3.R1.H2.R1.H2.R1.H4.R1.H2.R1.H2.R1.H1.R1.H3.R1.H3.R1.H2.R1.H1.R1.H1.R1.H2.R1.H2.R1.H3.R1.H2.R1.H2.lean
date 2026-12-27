import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2610518 : Store4 := (node (node (node (node (node (lf 1106053) (lf 9076870068535266394310) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 16712130791) (lf 12148121765) (lf 12148121765)) (node (lf 16711622839) (lf 3383707) (lf 16711622839) (lf 16711622839)) (node (lf 1053962173398220994) (lf 12885590080) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 7231862348606289805445) (lf 16712016041) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433763) (lf 17114833147) (lf 1433763) (lf 1433763)) (node (lf 139101174472861) (lf 12080021539) (lf 139101174472861) (lf 139101174472861)) (node (lf 1974481) (lf 16107044948) (lf 1974481) (lf 1974481))) (node (node (lf 927837190414786694) (lf 9298240007368015970476) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040452263) (lf 9445881521099733975230) (lf 16040452263) (lf 16040452263)) (node (lf 9371810785588751483038) (lf 16912449571) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16980353181) (lf 136355548954736) (lf 16980353181) (lf 16980353181))) (node (node (lf 981886983818403986) (lf 2056439) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571348) (lf 3424567) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15503843527) (lf 12080283700) (lf 15503843527) (lf 15503843527)) (lf 140752388325584))) (node (node (node (lf 1335431) (lf 9076870068535266164902) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 17114783927) (lf 56628540153895) (lf 56628540153895)) (node (lf 136901614280873) (lf 117657408552976) (lf 136901614280873) (lf 136901614280873)) (node (lf 14832738445) (lf 136352327729216) (lf 14832738445) (lf 14832738445))) (node (node (lf 891803995215036551) (lf 16175145129) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11879686309) (lf 2072701) (lf 11879686309) (lf 11879686309)) (node (lf 1564735) (lf 12885426211) (lf 1564735) (lf 1564735)) (node (lf 6376054855) (lf 126458199326806) (lf 6376054855) (lf 6376054855))) (node (node (lf 12147925139) (lf 140203907735727) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446953) (lf 141304358969585) (lf 62126769446953) (lf 62126769446953)) (node (lf 1441187619047604256) (lf 98967321215016) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 69825364418591)) (node (node (lf 104464276209806) (lf 2056419) (lf 104464276209806) (lf 104464276209806)) (node (lf 1499191) (lf 3522881) (lf 1499191) (lf 1499191)) (node (lf 13356277897) (lf 15772057652) (lf 13356277897) (lf 13356277897)) (lf 17181671632))) (node (node (node (lf 873787397950718084) (lf 66527500754985) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 2039929) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819341499) (lf 117658213859356) (lf 12819341499) (lf 12819341499)) (node (lf 14966989007) (lf 15436636262) (lf 14966989007) (lf 14966989007))) (node (node (lf 11342520453) (lf 1925347) (lf 11342520453) (lf 11342520453)) (node (lf 15906218149) (lf 1153060608667254972) (lf 15906218149) (lf 15906218149)) (node (lf 69823216705591) (lf 14362001443) (lf 69823216705591) (lf 69823216705591)) (node (lf 122060220809414) (lf 138552827412566) (lf 122060220809414) (lf 122060220809414))) (node (node (lf 810733704834072708) (lf 9372026984762365821102) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855301943827497320616) (lf 17249050865) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1614019) (lf 117659019165736) (lf 1614019) (lf 1614019)) (lf 14967038159)) (node (node (lf 35736342749213) (lf 1859763) (lf 35736342749213) (lf 35736342749213)) (node (lf 855785096552530086) (lf 3359079) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 127556637982856) (lf 139650057355316) (lf 127556637982856) (lf 127556637982856)) (lf 129757943185604))) (node (node (node (lf 13221568645) (lf 16712016103) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 1153058410315186360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 139101174472891) (lf 10603888670) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040714383) (lf 17047249022) (lf 16040714383) (lf 16040714383))) (node (node (lf 1384585) (lf 16175177901) (lf 1384585) (lf 1384585)) (node (lf 12819243183) (lf 210015244501054) (lf 12819243183) (lf 12819243183)) (node (lf 106115691372719) (lf 16107044899) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108007568553951430) (lf 16108052592) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 1507464) (lf 13577312605488242360368) (lf 1507464) (lf 1507464)) (node (lf 12148170899) (lf 17249018049) (lf 12148170899) (lf 12148170899)) (node (lf 1679557) (lf 100067638165556) (lf 1679557) (lf 1679557)) (lf 17114587295)) (node (node (lf 1368227) (lf 1024085) (lf 1368227) (lf 1368227)) (node (lf 1107989974287311014) (lf 3375473) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1679555) (lf 15772074038) (lf 1679555) (lf 1679555)) (lf 1892455)))) (node (node (node (node (lf 1335429) (lf 9076870068535266394278) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 16712130775) (lf 12148056197) (lf 12148056197)) (node (lf 12953526453) (lf 3441023) (lf 12953526453) (lf 12953526453)) (node (lf 7315529805) (lf 117660629778496) (lf 7315529805) (lf 7315529805))) (node (node (lf 11208302727) (lf 1908905) (lf 11208302727) (lf 11208302727)) (node (lf 1532079) (lf 16980599003) (lf 1532079) (lf 1532079)) (node (lf 139100905971885) (lf 12080930868) (lf 139100905971885) (lf 139100905971885)) (node (lf 1712273) (lf 16643981396) (lf 1712273) (lf 1712273))) (node (node (lf 936828446616682632) (lf 1957999) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819226767) (lf 141304359002361) (lf 12819226767) (lf 12819226767)) (node (lf 1581121) (lf 16912769148) (lf 1581121) (lf 1581121)) (node (lf 139103053652125) (lf 138555109113976) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 121506572181645) (lf 2023651) (lf 121506572181645) (lf 121506572181645)) (node (lf 828761849185206420) (lf 3473719) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15503909063) (lf 117659824472116) (lf 15503909063) (lf 15503909063)) (lf 14899970256))) (node (node (node (lf 1597575) (lf 1908841) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 16577781975) (lf 127005338427527) (lf 127005338427527)) (node (lf 16711622837) (lf 136349106503696) (lf 16711622837) (lf 16711622837)) (node (lf 15906480269) (lf 139650862661696) (lf 15906480269) (lf 15906480269))) (node (node (lf 9731907719) (lf 16712016041) (lf 9731907719) (lf 9731907719)) (node (lf 11879686285) (lf 1153060609606910172) (lf 11879686285) (lf 11879686285)) (node (lf 35738356211743) (lf 12886237248) (lf 35738356211743) (lf 35738356211743)) (node (lf 6376054807) (lf 15772336214) (lf 6376054807) (lf 6376054807))) (node (node (lf 10537312389) (lf 140203773452463) (lf 10537312389) (lf 10537312389)) (node (lf 132503030849705) (lf 17249067257) (lf 132503030849705) (lf 132503030849705)) (node (lf 1153027620231151800) (lf 105564391079976) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 14967070935)) (node (node (lf 122056462254222) (lf 2056403) (lf 122056462254222) (lf 122056462254222)) (node (lf 170428463505446) (lf 3547567) (lf 170428463505446) (lf 170428463505446)) (node (lf 15637979273) (lf 131953475846196) (lf 15637979273) (lf 15637979273)) (lf 1892579))) (node (node (node (lf 9463472261) (lf 16175145191) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 141303956299961) (lf 1384489) (lf 1384489)) (node (lf 1548349) (lf 15771861020) (lf 1548349) (lf 1548349)) (node (lf 16040730831) (lf 16107724912) (lf 16040730831) (lf 16040730831))) (node (node (lf 1122437) (lf 1941613) (lf 1122437) (lf 1122437)) (node (lf 15906349229) (lf 2089087) (lf 15906349229) (lf 15906349229)) (node (lf 69823216672815) (lf 14362632278) (lf 69823216672815) (lf 69823216672815)) (node (lf 135254830145746) (lf 139652339056726) (lf 135254830145746) (lf 135254830145746))) (node (node (lf 47832447049751) (lf 1974385) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 141304224686273) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1630403) (lf 15771959336) (lf 1630403) (lf 1630403)) (lf 17114587351)) (node (node (lf 35736342732817) (lf 1024121) (lf 35736342732817) (lf 35736342732817)) (node (lf 9076653869361651925158) (lf 3424615) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 127557309087880) (lf 13087719478) (lf 127557309087880) (lf 127557309087880)) (lf 129757943185572))) (node (node (node (lf 10000375941) (lf 16712081641) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380318609442) (lf 140754200477880) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 139100906021045) (lf 117658348077086) (lf 139100906021045) (lf 139100906021045)) (node (lf 1712209) (lf 14362001492) (lf 1712209) (lf 1712209))) (node (node (lf 918828891648401540) (lf 16980484301) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468655) (lf 1720444884026638398) (lf 16040468655) (lf 16040468655)) (node (lf 105015911309471) (lf 16107462768) (lf 105015911309471) (lf 105015911309471)) (node (lf 8120885333) (lf 16644923512) (lf 8120885333) (lf 8120885333))) (node (node (lf 12349243528) (lf 141303419347121) (lf 12349243528) (lf 12349243528)) (node (lf 12282388627) (lf 3547567) (lf 12282388627) (lf 12282388627)) (node (lf 1613957) (lf 105565196386356) (lf 1613957) (lf 1613957)) (lf 140202699612375)) (node (node (lf 1466531) (lf 1024053) (lf 1466531) (lf 1466531)) (node (lf 106115288719541) (lf 3482023) (lf 106115288719541) (lf 106115288719541)) (node (lf 1695939) (lf 131953610063926) (lf 1695939) (lf 1695939)) (lf 1612349146718330918)))) (node (node (node (node (lf 1597573) (lf 8781695141208057757862) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 16712130743) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 136902151184565) (lf 3539327) (lf 136902151184565) (lf 136902151184565)) (node (lf 14027432133) (lf 15772155968) (lf 14027432133) (lf 14027432133))) (node (node (lf 13355786375) (lf 16712081641) (lf 13355786375) (lf 13355786375)) (node (lf 1532067) (lf 16980598971) (lf 1532067) (lf 1532067)) (node (lf 139100905971869) (lf 12214255651) (lf 139100905971869) (lf 139100905971869)) (node (lf 14698602707) (lf 16912449620) (lf 14698602707) (lf 14698602707))) (node (node (lf 936845489248256136) (lf 69826572574823) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16040583343) (lf 141304359002353) (lf 16040583343) (lf 16040583343)) (node (lf 1441187619047702576) (lf 17046683683) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826911) (lf 139654620758136) (lf 1826911) (lf 1826911))) (node (node (lf 990895282651873428) (lf 2023635) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 846776247694688404) (lf 3522871) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430036103) (lf 126455917625396) (lf 14430036103) (lf 14430036103)) (lf 17181688028))) (node (node (node (lf 1335443) (lf 66528037642343) (lf 1335443) (lf 1335443)) (node (lf 127005875298439) (lf 16577781943) (lf 127005875298439) (lf 127005875298439)) (node (lf 16711688377) (lf 98966515908636) (lf 16711688377) (lf 16711688377)) (node (lf 6376005711) (lf 1597524) (lf 6376005711) (lf 6376005711))) (node (node (lf 11342520455) (lf 1941739) (lf 11342520455) (lf 11342520455)) (node (lf 15906250925) (lf 1153060609606910140) (lf 15906250925) (lf 15906250925)) (node (lf 69823350956087) (lf 688163) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232641372183) (lf 131955757547606) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 12147990677) (lf 9372026984762366017742) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607919) (lf 141304224751857) (lf 132504104607919) (lf 132504104607919)) (node (lf 1153027620231119024) (lf 13087604776) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17114587355)) (node (node (lf 122058542669978) (lf 2056371) (lf 122058542669978) (lf 122058542669978)) (node (lf 170428463505430) (lf 3293515) (lf 170428463505430) (lf 170428463505430)) (node (lf 127557309087940) (lf 136351522422836) (lf 127557309087940) (lf 127557309087940)) (lf 15906709669))) (node (node (node (lf 10000343173) (lf 16712016103) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123428) (lf 141303956185273) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 68723839311925) (lf 136349911810076) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040714439) (lf 16644595832) (lf 16040714439) (lf 16040714439))) (node (node (lf 11342585993) (lf 68727060930605) (lf 11342585993) (lf 11342585993)) (node (lf 15906218125) (lf 210015244632158) (lf 15906218125) (lf 15906218125)) (node (lf 69823216672799) (lf 15435874339) (lf 69823216672799) (lf 69823216672799)) (node (lf 135254360342726) (lf 15772467302) (lf 135254360342726) (lf 135254360342726))) (node (node (lf 1212552) (lf 13577312605488510992464) (lf 1212552) (lf 1212552)) (node (lf 12282405043) (lf 17249050817) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 136350717116456) (lf 1728707) (lf 1728707)) (lf 17114587343)) (node (node (lf 319523) (lf 991317) (lf 319523) (lf 319523)) (node (lf 1107989974287311026) (lf 3457383) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 127557309071496) (lf 12214501430) (lf 127557309071496) (lf 127557309071496)) (lf 127558517031076))) (node (node (node (lf 11074183301) (lf 1974505) (lf 11074183301) (lf 11074183301)) (node (lf 1417379) (lf 136905708339384) (lf 1417379) (lf 1417379)) (node (lf 139101174472885) (lf 136350046027806) (lf 139101174472885) (lf 139101174472885)) (node (lf 1712335) (lf 15435874388) (lf 1712335) (lf 1712335))) (node (node (lf 918828892453707908) (lf 16980484269) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226791) (lf 9445881521099734106334) (lf 12819226791) (lf 12819226791)) (node (lf 140200551866551) (lf 16643981347) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980353243) (lf 16913358972) (lf 16980353243) (lf 16980353243))) (node (node (lf 87421711769747) (lf 9445818464107210014928) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 3309867) (lf 1482805) (lf 1482805)) (node (lf 1630279) (lf 12080144436) (lf 1630279) (lf 1630279)) (lf 140202699579599)) (node (node (lf 1859747) (lf 696373) (lf 1859747) (lf 1859747)) (node (lf 12416639157) (lf 3449251) (lf 12416639157) (lf 12416639157)) (node (lf 1794255) (lf 136351656640566) (lf 1794255) (lf 1794255)) (lf 1612345848116068390)))) (node (node (node (node (lf 1204359) (lf 9076843046387410583718) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 17114783959) (lf 1368103) (lf 1368103)) (node (lf 12416622761) (lf 9664364560) (lf 12416622761) (lf 12416622761)) (node (lf 15906480325) (lf 131954281152576) (lf 15906480325) (lf 15906480325))) (node (node (lf 13356032135) (lf 136905372803241) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064430754) (lf 17114816731) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 9298023808194401632412) (lf 12215148598) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 14430134419) (lf 17046683732) (lf 14430134419) (lf 14430134419))) (node (node (lf 10537312403) (lf 132507192058031) (lf 10537312403) (lf 10537312403)) (node (lf 35737416572945) (lf 17249067261) (lf 35737416572945) (lf 35737416572945)) (node (lf 1441187619047702560) (lf 17046986878) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 69825364451415)) (node (node (lf 990895282651824268) (lf 2023603) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 846777897163456660) (lf 3375425) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15503777927) (lf 12080472116) (lf 15503777927) (lf 15503777927)) (lf 17181688016))) (node (node (node (lf 1597587) (lf 62129454243881) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 16577650871) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16711622825) (lf 10469670940) (lf 16711622825) (lf 16711622825)) (node (lf 14027448519) (lf 14362894422) (lf 14027448519) (lf 14027448519))) (node (node (lf 1122439) (lf 1958123) (lf 1122439) (lf 1122439)) (node (lf 12684992677) (lf 1153060609606779068) (lf 12684992677) (lf 12684992677)) (node (lf 69823350956063) (lf 1335380) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108007568553951430) (lf 136353804124246) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 12147925125) (lf 8855513644349823500462) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607917) (lf 17249050873) (lf 132504104607917) (lf 132504104607917)) (node (lf 1153027620096901296) (lf 11274977320) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 14967070879)) (node (node (lf 122058542669966) (lf 1859795) (lf 122058542669966) (lf 122058542669966)) (node (lf 1396149973036613654) (lf 3318163) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 114362498449544) (lf 138550545711156) (lf 114362498449544) (lf 114362498449544)) (lf 15906414757))) (node (node (node (lf 11074084997) (lf 1908967) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 140754200477928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 68723839311901) (lf 98966650126366) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040845519) (lf 16913031292) (lf 16040845519) (lf 16040845519))) (node (node (lf 1187977) (lf 16980517101) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 210015244632126) (lf 11879702695) (lf 11879702695)) (node (lf 106115691405495) (lf 15436374118) (lf 106115691405495) (lf 106115691405495)) (node (lf 135254830145734) (lf 136354877866086) (lf 135254830145734) (lf 135254830145734))) (node (node (lf 1507476) (lf 13577312605488510992432) (lf 1507476) (lf 1507476)) (node (lf 12550840499) (lf 17249018097) (lf 12550840499) (lf 12550840499)) (node (lf 1859779) (lf 138549740404776) (lf 1859779) (lf 1859779)) (lf 14966972575)) (node (node (lf 1351843) (lf 991285) (lf 1351843) (lf 1351843)) (node (lf 1107986675685277862) (lf 3539303) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12175328519692063703106) (lf 117659958689846) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 129757540286628))) (node (node (node (lf 13221798021) (lf 2040041) (lf 13221798021) (lf 13221798021)) (node (lf 1925293) (lf 140754200363192) (lf 1925293) (lf 1925293)) (node (lf 139101174472877) (lf 11275624488) (lf 139101174472877) (lf 139101174472877)) (node (lf 1712333) (lf 1925204) (lf 1712333) (lf 1712333))) (node (node (lf 87420906365063) (lf 15906480301) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745419407) (lf 9445881521099734106302) (lf 11745419407) (lf 11745419407)) (node (lf 140200551833775) (lf 16644333688) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980353229) (lf 17047576702) (lf 16980353229) (lf 16980353229))) (node (node (lf 120407194820755) (lf 9445818463007429755056) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 3359031) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430101703) (lf 13087703092) (lf 14430101703) (lf 14430101703)) (lf 140202699579551)) (node (node (lf 12148088997) (lf 17114800375) (lf 12148088997) (lf 12148088997)) (node (lf 12953526455) (lf 3359103) (lf 12953526455) (lf 12953526455)) (node (lf 1794243) (lf 13087801408) (lf 1794243) (lf 1794243)) (lf 13208364209916567142438)))))
set_option maxRecDepth 65536 in
private def p2610518 : Prog := (q (q (q (q (q (q (q (q (w 0x51e038812b028d 0x3c6078826701f1 0x6ba07cc0d501e9 0xb7a1e3c28703ba) (w 0x91415b42df8602 0x99413582bc8793 0x6ce14381b284d7 0x6da1e5c30105fd)) (q (w 0x57c0d8c1b104ca 0x43c1a541b783a2 0x8ac14f42658712 0x434132422b821e) (w 0x42c1aa4265853e 0xb0c14b434b820e 0xa60b280288587 0xdb21e6c163040d))) (q (q (w 0xd2e1a58349021e 0xae21e7c1650361 0xc0417343d1825a 0xf56112829e87a7) (w 0xbe21ebc1a103d1 0xf6e17883d98602 0x5dc16e82ef05d9 0xa0c14d409b8136)) (q (w 0xb7614480f482ef 0x6ca176c2a5014d 0x6140b941df83be 0x2a4053418582e2) (w 0xcfc1ca80108153 0xe5609280e085df 0xbfa09ec13d014d 0x72c1e743d387a6)))) (q (q (q (w 0xf7618082f0879f 0xa6a1efc23704b9 0x7640f343e184fe 0xbfe1ec82fe83b3) (w 0x1ec193828f01ed 0x3541ca428f80f2 0xf6600e81f4872b 0xd821f1c03700a9)) (q (w 0x42c1ac43e58216 0x4b407543e78202 0xfae0c3824087d3 0xb821f6c2a10579) (w 0x3ac170c30305fa 0x2c412043ef8572 0x29a058c1f103ea 0x7c21f8c11b0246))) (q (q (w 0x1fc0f943f38476 0x2b412d83ea87eb 0x1fc0f9809903ea 0x2bc05341098212) (w 0x3e407180e10276 0x35406f413b81aa 0xb6e16d82e484b7 0x7ca172c0af01c1)) (q (w 0x42c14e43eb847a 0xfe6140829687ef 0xae21fdc1010539 0xa7a15cc1c9025e) (w 0xffe16c83fd843e 0x99c15681ed01bd 0x100614f829b04c2 0x81a201c2fd0605))))) (q (q (q (q (w 0x1016140821503d6 0x942203c2d902ed 0x86414e4409832a 0x4cc0e3809a8817) (w 0x6340c182350262 0x96412b82b7056a 0xc0417e82f90606 0x2240ff82f105e6)) (q (w 0x8c02c409b848a 0x1a40e780608263 0x6fc0cf81e880c3 0x4ce20182f280d3) (w 0x15a0c1c2fb05e9 0x102a00ac059002a 0x9d41d2418d8502 0xab211ac273038f))) (q (q (w 0x9141ce4257846e 0x2e405442b58742 0xbc601282068153 0x38407380d70151) (w 0x9c406f40e7829e 0x506088814085eb 0x4f212fc21d04bd 0x304079413d827e)) (q (w 0xa24150813f057e 0x3e405e80f681e7 0xf4c15d413f81aa 0xa9409f80a6857f) (w 0x4fc0a042f984c2 0xb9407140f981f2 0x6ce0e981b28283 0x3c2172c2eb05d1)))) (q (q (q (w 0x4ec07c42e9816e 0x3e606a80e1027e 0x3ce06a80f307e1 0xa3a09dc2fd05e5) (w 0x464053413f81d2 0xba40a64119823e 0x8b4156411f8272 0x52c07080e704da)) (q (w 0x8bc12640e7823a 0x936117824e829b 0x242047c079011d 0x8bc128409180f2) (w 0x9061168240849f 0x2a2042c0770109 0x8bc20440a980ee 0x94616b83d4845f))) (q (q (w 0x26a132c29104c9 0x5ec008409b841e 0x5560aa801082f7 0x420a8c1510021) (w 0x55c008415382a6 0x5e60bc801082af 0x420bfc17f0021 0xe34008426d869a)) (q (w 0xba61bf8010851f 0x42175c3970021 0xe4c00842f38732 0xbf61c7801085f7) (w 0x42180c3730021 0xd7c008434d8722 0x3e00781808023 0x602002c0050301)))))) (q (q (q (q (q (w 0x1f40ab400b8016 0x60618f826c82af 0xba2136c32f051d 0xd0c175428f8656) (w 0xbae1a382f285d3 0xbf2179c33b05f5 0xc9c18042fb8666 0xc0619b834c85fb)) (q (w 0x422008c3230021 0x3c17741098442 0xc7e1dd80050016 0x8740d0815b02e9) (w 0xc1416d80ec864f 0x4f609e82dc8657 0xb761b5824506c9 0xbb200ec01d01bd))) (q (q (w 0x2b615882af015a 0x96a0fec08903f9 0x802158c0fb023a 0x3c0a942ed82c6) (w 0x1400582fa869b 0x5221afc3ab001e 0x4cc15d42bf857e 0xdce16f80ec8267)) (q (w 0x29a152c2a50559 0xd32067c0cf019a 0xbca1a6c15f02ca 0xdfe1dc800f0016) (w 0x6c21b9c37305cd 0xac0b9438d82c6 0x804060808e8057 0x74070438f840e)))) (q (q (q (w 0x936062824c803b 0xb2613f82c9052d 0x79a0d7c1db035d 0xe460eb81db833a) (w 0x1b403580c30081 0xa6a020c17d039e 0xb2c1f0406b859e 0x624031803c80db)) (q (w 0x10c02280ab0036 0xcc027805a8037 0x16e16a80e6807b 0xbc2031c28500d5) (w 0xbc0aa40c38046 0xbc610f829c8313 0x7ca15dc2450575 0x7ca11cc2390102))) (q (q (w 0x7ac0f8439383d6 0xbfc12a4397842a 0xbfe0d081e684ab 0x78a1ccc21f052d) (w 0x56c0b741e38346 0x19c00980548757 0x42c07040138096 0x89611282c881c3)) (q (w 0xfe2164c10d02ed 0xb3c14b43d58432 0x31e063814887c3 0xfe608682d9053d) (w 0x100e13f82cb052d 0xa72204c03900b1 0x694005440b821e 0x6140da81b10322))))) (q (q (q (q (w 0x8e011828302e6 0x61614182d7052d 0x212206c23703e5 0x63211fc1f5047e) (w 0x934160440f8216 0xb540f2424d857a 0x1540818050857b 0x5640b7405180b2)) (q (w 0xf3c005416f833e 0x8dc15241b7836e 0xc9e0198326854b 0xbc0b2816f036d) (w 0x2d605a824082cb 0x9620b7c2cf0731 0x8c1c741b78192 0x8640b18283080a))) (q (q (w 0x86601780548047 0x16212cc02f00b1 0x87c1fd416b82d6 0xa141fd43cf850a) (w 0x1fc02480e287f7 0x14007826c8823 0x9b2209c39f0016 0x37a20ac049009e)) (q (w 0x21206bc07f01ae 0x7c4057801f803e 0x67c005408583e6 0x44405340af833a) (w 0x2ce15782ab0166 0x4461dc800506fd 0x69614381a5035d 0xce20d7c2e70289)))) (q (q (q (w 0x6ec19642af8436 0xcb220bc33106ff 0x106e19e841984ea 0xb441ef441d879e) (w 0xcf4167817687bf 0x106e085841a82ef 0x5de20d841902ed 0x1d40fd8245055d)) (q (w 0xfa419442af8416 0xbdc16d8401023a 0xa041a28335055e 0xb3c035806d053e) (w 0xbde20e832500ea 0xbdc19e8177082d 0x42c1bf833c85ef 0x5de0bb833105ee))) (q (q (w 0xbb217bc08107d5 0x4cc0fd42ed83d6 0xcc617082b68267 0x1d403683e90689) (w 0xffc194841d064a 0xabc036834480eb 0xa62036c215066a 0xa7214cc27f0596)) (q (w 0xce412283350502 0x4b415b829f05ae 0xc140368299068a 0x1d417182db0306) (w 0x107419283ff0652 0x9cc1a0406d8216 0x1b6036833d02ee 0x1b6036827d0641))))))) (q (q (q (q (q (q (w 0xcb2031c10100c5 0x6440f4406d80da 0x2d60c580b480eb 0x8220bbc1070821) (w 0x5da0c1c20504c6 0xb1c1f6417781b2 0x64602480568317 0x6e203ac07503c9)) (q (w 0x6c20dcc28703a6 0x940d84205804e 0x4d402980ee804b 0x1b6036809a8413) (w 0xa204dc21705d9 0xf2012c205004a 0x22407540298206 0xa6614182f0840b))) (q (q (w 0xabe1dd8275073d 0x27c0f9801f03e1 0xfd200fc231045a 0x3ba04fc231045a) (w 0x9fc16140ef835a 0x38c0268126835b 0xb5c14f412781be 0x8b6026831283e3)) (q (w 0x7a077c2db01dd 0x8c614f810f0216 0xb3c11842c385b2 0x27c064835285c7) (w 0x8b4070409f828a 0xda41338113022e 0xe1417183bd04f6 0x9ec1b4809f0586)))) (q (q (q (w 0x4b41e4830505ca 0xa0414283b506f2 0xb5c1dc82c3070a 0xef411882cb077e) (w 0x102c00f409f85c6 0x7e10f809f07ee 0x27e1e483d30289 0xaba04dc28b0135)) (q (w 0xbc174401f803e 0x8b611b825e81c3 0x8c602680fd0729 0x29a12fc01f05f1) (w 0x3dc09b813900f2 0x7fa133c01f01ea 0x7c05341ff8112 0x42600f8108814f))) (q (q (w 0x2a2058c01f0161 0x7c08c40a9803e 0xabe00f83f08233 0x3ca07cc01f01f1) (w 0x7c09e40f3803e 0x1600f8004827b 0x2a056c01f0159 0x7c007400b803e)) (q (w 0x33e00f80ce801f 0x592161c01f0699 0x7c0594165803e 0x8e00f80228167) (w 0x4200fc01f015d 0x2c18040af800a 0x2ba171c005001e 0x38a057c00f0016))))) (q (q (q (q (w 0xaba172c07b00ee 0x4dc05342ed8176 0x1dc158834285f3 0x4e609c82f88627) (w 0x2be0e781d7015d 0x3e20ebc22f0405 0x8be06a814104ce 0x1be05f80bd00dd)) (q (w 0x29a020c05f0081 0xabc06b82f507d6 0x88c04b8099016e 0x7c202fc07f0072) (w 0x61c12040bd844e 0x102205fc1f503e6 0x35e04981bb0696 0xbba0c3c04905dd))) (q (q (w 0x43c0c6405d80ba 0x24605b809083e3 0xc7a05bc099012e 0x43c05e4227839a) (w 0x6f40df831e817b 0xe440de831e8483 0xc7a133c06903ca 0x99c0348391039e)) (q (w 0x2b605c80ac84cf 0xbba042c08504ad 0xbc177408d811a 0x56c04181f485f3) (w 0x33e15280ce8643 0x8b2133c2670639 0x5641f9422d8342 0xbe601982f8864b)))) (q (q (q (w 0x8dc13082630109 0xe4a042c21b059a 0x40414d42618426 0x70c155429b850a) (w 0xb8415d41c38476 0x5c0fa423b840a 0x6fc05740178032 0x6616781e903ce)) (q (w 0x66c0ff83db036d 0x2be031801906b2 0x1520dbc22703c9 0x7d6019815b07b2) (w 0xbfa0ffc10f0811 0xb44116422785ae 0x1e0038040845b 0x3e2020c10700bd))) (q (q (w 0x83c057405f85ca 0x3e616783d4815f 0x4ca113c1c5044d 0x9f41b84133848a) (w 0xc5a166c21f0806 0x4cc0e481a9015e 0x21416e836b041e 0xd641b2812d0112)) (q (w 0x18c14b827d0692 0x87c16680f9059e 0x6a610f83f8815f 0x87c1fc827d06b5) (w 0xb3c1fe40af815e 0x2be0ff80af0216 0x95c053826905ed 0x97405d82af054a)))))) (q (q (q (q (q (w 0x7fe1168237043a 0x95c06f808104bd 0x9640c340df81aa 0x3f402b8015030f) (w 0x86402e806484bf 0x1340e081250026 0x28c05c80608027 0x10c05580d103c6)) (q (w 0xbbc01f80450036 0xf8c0d18049009e 0x14c133401b806e 0x2bc13e836c806f) (w 0x37c176825c807f 0x3f410e8237045a 0xb440d0803706fa 0xde01f80af067e))) (q (q (w 0x59c18f800705dd 0xc840c1832502c2 0x3ac043821703d6 0x91417383b705be) (w 0x1cc15f81490486 0xdf418a830b025a 0x50c12f80130036 0x3241e2803f0356)) (q (w 0x2bc1aa80370782 0x124027808c800f 0xedc146822f01ee 0xc5403882bf048a) (w 0xdf406a80fd0462 0x1c18e812f00a6 0xfc01b83c10192 0xf141aa833f0356)))) (q (q (q (w 0x7fc01f4007815e 0x2bc19f82d10342 0x3b417083d0806f 0xf1412f837d025a) (w 0xdcc0a44043815e 0x6c1858073008b 0xd541e080c90286 0xc7412f837d025a)) (q (w 0xc7400983150392 0xfc02180af0392 0x2bc1e28007006e 0xfac0b581f6800f) (w 0x2a411e82ad04d2 0x53c0a581370272 0x47c08c401381fe 0x61a009c0ff0026))) (q (q (w 0xdb408180e70052 0x1c1c482d504fa 0x6da003c0af067e 0x7540ed401b80ea) (w 0x1a400d8241006f 0x1e0578007058e 0x2bc19f8041007d 0x22c2024007800e)) (q (w 0x92412e401b82ce 0xb1412b81a1055e 0xea01fc2370542 0x4940e0806707c6) (w 0x73c0f2403b809a 0x6ec0034041837a 0x1ec03c80f6800f 0x6f40df84128087))))) (q (q (q (q (w 0x52c056814e80bb 0x1960e0830e80c3 0x18609082d500c1 0x3aa033c1ab07a1) (w 0x90c0f58203010e 0xdac1e482b706ca 0x4ac16582d706e2 0x51c17382df0796)) (q (w 0x1bc0474087822e 0x7ac1008203004e 0xf4415b81c50486 0x5141b282e70796) (w 0xdac09680c9013e 0xc5c16582d706e2 0xd241f38117010e 0xa4c186835b06de))) (q (q (w 0x40414a810f021a 0x9f41d2406f8216 0x23a043c06f04f6 0x9e1018201004e) (w 0x72c045c1bd03c9 0xd840038362811b 0x20409c814a8147 0x2a615880fb023a)) (q (w 0x4a055c1d103b5 0x4fc199401385aa 0x4e07f80070026 0xe8c056c27706c1) (w 0x2a2009c01300c6 0xb5415480130626 0xd7c00384128027 0x2a6143818a80c7)))) (q (q (q (w 0xb2418f82750825 0xb54055808d00d2 0x2b613a80ac8157 0x2be1bb800706e9) (w 0xbf4096822707dd 0x91417982510202 0x2e60048003001a 0x1dc04e81ad017d)) (q (w 0x346112821f00fa 0x1dc03d809d024d 0x22405c40a5814a 0x60401182fd0602) (w 0xc006810f0202 0xd1c14c807d0012 0xc006828f01a2 0xcc410240b98012))) (q (q (w 0x8c17e8301025a 0xa6408781010302 0xc006828f00fa 0x3441a380b90012) (w 0x2dc01a80d28047 0x1dc004809d012a 0xd611080a100f2 0x2741548215017d)) (q (w 0x10a04ac07d00ee 0x3417e82850202 0x1052021c0090006 0x42c07180a5000e) (w 0xccc03b800900f6 0x9ec1a140238046 0x1dc10d81f3046e 0xcfc011801100fa)))))))) (q (q (q (q (q (q (q (w 0x8e00680030012 0x3a40fc810f0069 0xd6011833f0086 0x81416d83050791) (w 0x10c09680350302 0x340018009051e 0xd619f80230676 0xcfc01a80d105d5)) (q (w 0xd60048003001a 0x85420281ad03ad 0xcdc14080950686 0x1e419f8023006a) (w 0x982011c0a100fa 0x341364035846e 0x2a2001c0090006 0x9d4001400983a6))) (q (q (w 0x6a4006c0230007 0xcfa011c277067e 0xc8c081800307fe 0x9b2001c00d0046) (w 0x54c0da400d84ea 0xbba011c00302aa 0x8e0118283001a 0x81c10080c1049d)) (q (w 0xc7c10f80b08087 0x5fc0ab8253001a 0xc0bc817b02a2 0x18c174400d8552) (w 0x5e40bd8023001a 0xf0a006c00302fe 0x22a03bc00704f2 0x13c17d4079858e)))) (q (q (q (w 0xc417d407b8092 0x14006407d805a 0x67c00f800f0222 0x6540cb81b0803f) (w 0xb0c0af80048117 0x6413c836e812b 0x82200cc3610342 0xdc41b182b905c2)) (q (w 0x86c18b8403030a 0x8ac1a480890032 0xf541b2829b06b2 0x276051836e8033) (w 0x4cc03680ef0609 0xdac10780c90792 0x2241b3835d0032 0xf541b2822b0692))) (q (q (w 0x4b414b828306c6 0xa6c1ac840306e2 0x27410f83f906b6 0x6610f82970506) (w 0xd82036c08907d1 0xa74141836301ae 0xd2411082910696 0xf2418282db00da)) (q (w 0xdc416c835b025a 0x6416b836b0596 0x1b41e7835880db 0x30c0b4838e80db) (w 0x5cc0c98042813b 0x4400d8167004e 0x2c404e8055008e 0x7c414082cb05ae))))) (q (q (q (q (w 0x1bc10a83fb03d6 0xb3c0368365031a 0x8fc1cb40118032 0x8540f8801102b2) (w 0x46036836503d6 0x44025801700a9 0x8540f5818d00de 0x64167806d06ca)) (q (w 0x5e141816e8023 0x7ea00cc36f0146 0x6e15b83030276 0x9e0668119019d) (w 0x64c0c7826b078d 0x9e16980268087 0x7ac10b80c1040d 0x534127828b02c6))) (q (q (w 0x64056836c808f 0xcc0c4404b8552 0x1be153824c80db 0xb0405980c507d9) (w 0x91400d409d8542 0x3417940a1825a 0x20409180e4801b 0x50409e805e8103)) (q (w 0x1c1d7405f81aa 0x9d403b40a38746 0x29614183f680ef 0x1e2054c105080d) (w 0x7740214079839a 0x1860e080608087 0xfa056c2e5045d 0xb9402f403f843a)))) (q (q (q (w 0x7ac10b83cc80bf 0x86c0c240b18516 0x1ce03980c68167 0x2de1d480070739) (w 0x2e616781c103d1 0x2e40cf807505c5 0x2dc167808d0382 0xedc13a839c811b)) (q (w 0x124070408d811a 0x42c02c8057002a 0x6613e80190173 0x28610780890141) (w 0xf0a00cc0190749 0xe9405fc0190376 0x3160d381b28183 0x2e60e380b90785))) (q (q (w 0xdb2015c1670055 0x12c1b7801104e6 0x12e0be806e8023 0x18a013c0270459) (w 0xde0348079006e 0x6e09680890035 0x1a60f582130471 0xf02037c0c10761)) (q (w 0x32044c1a904ee 0x40c01e819104b2 0xc3a01ec0890022 0x42044c3110376) (w 0x8c03140c1881e 0x6fc002800b001e 0x3e413d80188047 0x30c0b840638182)))))) (q (q (q (q (q (w 0x45c18840c182ce 0x73402540c38706 0xfb2025c06304fe 0xa1c0ee83c7032a) (w 0x7600e8010818f 0x26c02381970719 0x33613a834e808f 0x42026c04d0021)) (q (w 0xcbc01340cf81b2 0x40c0084027800e 0x34e085801081a3 0x4206bc0e30021) (w 0x12400840d981ca 0x13e02780108093 0x4206fc1070021 0x35400840e181fa))) (q (q (w 0x38e08d801081ab 0x4203fc07f0021 0x96c00840838106 0x39e084801081cb) (w 0x42074c2af0021 0xbd400840eb81e6 0x3be20a801081db 0x42079c1770021)) (q (w 0xa400840f78322 0x2b605680108053 0x4202dc05b0021 0x37404240f985ee) (w 0xee01d8010810b 0x4201fc03f0021 0x2a400840a5814a 0x17e02f80108153)))) (q (q (q (w 0x42040c0810021 0x1ec00840b98172 0x46034801080f7 0x1a61d180630739) (w 0x15c02c802f00f5 0x9d41cd40dd81a2 0x66c12a82ba81f7 0x9140f281e9038a)) (q (w 0x3fe13e839a81fb 0xc6a081c13105f5 0x7a082c319000e 0xf41c3401f833a) (w 0x6f40df8094807b 0x41e0698250812b 0x2f4042821b07c1 0x2161d181070746))) (q (q (w 0x3bc024802f00a1 0x344014805b00c2 0x1460348277065e 0x34412c80ef00ad) (w 0x18600380be80b7 0x402a80ff00f5 0x6a41d740018066 0xff407f80d28067)) (q (w 0x30c02680ac80ab 0x40a026c383022a 0x4a407a80f101b6 0x404142804d013e) (w 0x324122801b06ee 0xec41d983ad041e 0x15416782cb05ae 0xea41a880330706))))) (q (q (q (q (w 0x61d7800100c6 0x9ec079807d01cd 0xa7416782630762 0x40878221053e) (w 0xbc0a94001875e 0x782017c17502da 0x9e41a74033803e 0x1ac13e80d2809b)) (q (w 0xd441ab8283069e 0x3341aa834f00c2 0x87c052404d809a 0xb1c03c803280ab) (w 0x6f4011403383a6 0xecc00383a68047 0x1ee00380fa80d7 0xde05582d5006d))) (q (q (w 0xde01b80ab00d5 0x82c10682650745 0x50c02880fd0476 0x1ec000407d85aa) (w 0x4d403e407b800e 0x10415581050466 0x71401e801f0546 0x50c15e83d703d2)) (q (w 0x10603d803705aa 0x9c01e832b0575 0x4140e2813500a6 0x1740ce839103ce) (w 0x50c1cd80510082 0x2ac03d803705aa 0xc7c03182e2804f 0xdd40dd8376806f)))) (q (q (q (w 0xc1c0038308807b 0x14603f804c8083 0xeba02ec2910001 0x1ee1cd805d04ea) (w 0xbba03ec0990099 0x2ac07b80b904e6 0x37401480d10152 0x1fc068825880ff)) (q (w 0x12406780d680ff 0x96407b82ee8133 0x1fa014c02901a2 0xb4026407f8376) (w 0x16c03f8028805b 0x88402640298352 0x1fe04b804c80b7 0xc2418581bb060d))) (q (q (w 0x68410e83de812f 0x2960018150813f 0x7a054c2290099 0xb2c025401f8342) (w 0x2ae0ee838c8097 0x13200dc2110035 0x132056c29f021e 0x32c02640bd8446)) (q (w 0xe601c804c817f 0x132018c0310099 0x24c047404d81be 0x3610e800c811f) (w 0x54c052801f02d9 0x36001800d02fe 0xbc41cc81ad010d 0x7f2043c27f043e))))))) (q (q (q (q (q (q (w 0xe402c409387ba 0x16c0564039809a 0x1f4048807e80b3 0x1b41d5800c80b7) (w 0x32012c1a7004a 0x16002800b001e 0xe04013801306e9 0x31c02180248017)) (q (w 0x74c00480230332 0x3e0018033012a 0x4e19381650019 0x272012c04900bd) (w 0xb1c00740238046 0xce05f807c801f 0x8a002c1c30009 0xe2011c1d3058e))) (q (q (w 0x85c192403984ee 0x22c011404383d6 0xe92004c2870012 0x9d4001800904e6) (w 0x304125808e8013 0x26c058821703d6 0x7a2011c28702b2 0x7bc017405f80ca)) (q (w 0x39400e82ad03da 0x354070802501d6 0x7c15082c70512 0x14c022401d80f2) (w 0x1c400e83750256 0x76418c805f04ee 0x50c0648079003e 0xc1d282c70016)))) (q (q (q (w 0x9d4004839b0742 0x8d2004c2730072 0x240018277007e 0x761e783748013) (w 0x29a00fc27d0745 0xc07440258006 0x9ec00b80188007 0x1c005402f803e)) (q (w 0x7c017801900ba 0xfe16780588073 0x21c0354045803e 0x11405780b70142) (w 0x7c00c8063005e 0x64167829b0072 0x17400383a1003e 0x9ec00f802f0032))) (q (q (w 0x12c1508004800f 0x1d401f80a100d6 0xb3c00583a1003a 0x18400c81c1011a) (w 0x7c031802f00ba 0x62002c27b000e 0x9ec00f8005010a 0x1413d8060800b)) (q (w 0xe92000c02f0002 0x241c540058016 0x2e00483b2800f 0x2004c009074d) (w 0x38c152400184ee 0x402640198002 0x34018805a803b 0x58c0d28036803f))))) (q (q (q (q (w 0x8e1db80ab0046 0xacc02380a1076d 0xcc001402f8782 0x103400f80ed005a) (w 0x14404c80a9006a 0x402a40038002 0xc6030805c805b 0x402680030469)) (q (w 0x9cc04f80b88007 0x24001801b0486 0xe00080290702 0xce00083e504a1) (w 0x640128247013d 0x400880b905a2 0xe8c001839d04e6 0x362001c3a10066))) (q (q (w 0x402440118002 0xd6000804e8067 0x20a01bc001019d 0x41f340398002) (w 0x11600080f8807f 0x20201dc0010075 0x405c40498002 0x13600080ee8097)) (q (w 0x34a027c00101c1 0x402840538002 0xa6000802880a3 0x7a000c0010131) (w 0x7400080bd02ca 0x124012400180a2 0x6405d80370066 0xb44116809f0026)))) (q (q (q (w 0x12c001806100f6 0x9d400b83c08027 0x1840258013075a 0x14c12840138006) (w 0xc13c80128033 0x3401980568007 0x14c009c259002a 0x7600e8012802b)) (q (w 0x2cc00fc27506f9 0x96001837506f6 0x9401e801906f9 0x2001c00306f6) (w 0xacc0018253008e 0xe7415a801a8003 0x6e12982750033 0xc00d82750701))) (q (q (w 0x6e02580270002 0xc1298017005d 0xe22012c04b0002 0x12c0138025002e) (w 0x94c15980470036 0xeda00bc2730006 0xc0508017005a 0xc12980470002)) (q (w 0xb41c440018566 0x600080170052 0x5e03780310145 0x68c1f1802b0099) (w 0x22403980410037 0x9609682e70076 0x25c039806706e5 0xf2c01d80890036)))))) (q (q (q (w 0x85c02281f5004a 0x4b400c81eb0086 0xa44129806f000a 0x41cd801d0006) (w 0xe02002c27504e6 0x1a410f80a107f2 0x9e400b40198746 0x400e80050032)) (q (w 0x241d140018006 0x2600583ae800b 0x2e00082750009 0x5740958093035d) (w 0x77c0dc8113063a 0x7dc138826f0022 0xe40ad8021016a 0x83c17c800d006a))) (q (q (w 0x8c062800f02ca 0x4129800b078a 0xe00e80030192 0x22003c0070711) (w 0x401480070006 0xc03b80048007 0x7a000c0150002 0xe0008375005a)) (w 0xf41be803f0025 0x4a000c0010006 0x1009e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2610518 : (runProg 5 (evenMask 217) (s2610518,get4 s2610518 0) p2610518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h75 h76 h80 h100 h106 h112 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610518 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z927 114),(R u121 Z3027 121),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u76 Z1430 76),Z3881,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4068 u106 106),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z87,(R u114 Z2688 114),Z87,Z87⟩,⟨(R u85 Z1065 85),(R u121 Z3132 121),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1542,Z3983,Z1542,Z1542⟩,⟨(R u112 (R u100 Z2054 100) 112),(R Z4120 u106 106),(R u112 (R u100 Z2054 100) 112),(R u112 (R u100 Z2054 100) 112)⟩⟩,⟨⟨(R Z349 u69 69),Z2803,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1168 85),Z3260,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1603,Z4013,Z1603,Z1603⟩,⟨(R u112 Z2371 112),Z4162,(R u112 Z2371 112),(R u112 Z2371 112)⟩⟩,⟨⟨(R Z669 u69 69),(R u121 Z2935 121),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1337 u122 122),Z3575,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u100 Z1797 100),(R Z4039 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u112 (R Z2482 u108 108) 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R u121 Z3038 121),Z945,Z945⟩,⟨Z1435,Z3908,Z1435,Z1435⟩,⟨(R u101 Z1940 101),Z4076,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨(R Z139 u75 75),(R u100 Z2692 100),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1103 85),Z3158,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1553,Z3987,Z1553,Z1553⟩,⟨(R u44 Z2175 44),Z4126,(R u44 Z2175 44),(R u44 Z2175 44)⟩⟩,⟨⟨(R u76 Z488 76),Z2841,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1200,Z3295,Z1200,Z1200⟩,⟨(R (R Z1631 u28 28) u64 64),Z4017,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2401⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R u121 Z2939 121),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨Z1341,Z3619,Z1341,Z1341⟩,⟨(R u100 Z1848 100),Z4045,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u112 (R (R Z2487 u80 80) u108 108) 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z988,Z3052,Z988,Z988⟩,⟨(R u85 Z1475 85),Z3951,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1986 101),Z4090,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u76 Z181 76),(R u101 (R u85 Z2745 85) 101),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1109 85),(R Z3210 u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1566,Z3997,Z1566,Z1566⟩,⟨(R (R Z2218 u75 75) u108 108),Z4131,(R (R Z2218 u75 75) u108 108),(R (R Z2218 u75 75) u108 108)⟩⟩,⟨⟨(R Z510 u106 106),Z2856,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1230,(R u112 Z3304 112),Z1230,Z1230⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4024,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u112 Z2413 112)⟩,⟨⟨Z780,(R u121 Z2943 121),Z780,Z780⟩,⟨(R Z1388 u75 75),Z3784,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R u100 Z1868 100) u108 108),Z4049,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R (R u114 Z2588 114) u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u100 Z2681 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,(R Z3100 u122 122),Z1041,Z1041⟩,⟨Z1530,(R Z3970 u106 106),Z1530,Z1530⟩,⟨(R u101 Z2000 101),Z4102,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u114 Z2792 114),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u85 Z1157 85),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1584,Z4009,Z1584,Z1584⟩,⟨(R Z2222 u75 75),Z4155,(R Z2222 u75 75),(R Z2222 u75 75)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R Z2884 u64 64),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108)⟩,⟨(R u121 Z1271 121),(R u112 Z3309 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z4034,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,(R u112 Z2418 112)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R u58 (R u57 Z2952 57) 58),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1392 u75 75),Z3826,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u101 Z1890 101),Z4060,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z929 114),(R u121 Z3028 121),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R u76 Z1432 76),Z3883,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u37 Z1908 37),Z4069,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u65 Z117 65),(R u114 (R u100 Z2689 100) 114),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1066 85),(R u121 Z3137 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1544,Z3984,Z1544,Z1544⟩,⟨(R u112 (R u100 Z2055 100) 112),(R Z4121 u106 106),(R u112 (R u100 Z2055 100) 112),(R u112 (R u100 Z2055 100) 112)⟩⟩,⟨⟨(R Z401 u80 80),Z2806,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u85 Z1169 85),Z3291,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1606,Z4014,Z1606,Z1606⟩,⟨Z2375,Z4165,Z2375,Z2375⟩⟩,⟨⟨Z715,(R u121 Z2936 121),Z715,Z715⟩,⟨(R Z1338 u122 122),Z3577,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u100 Z1799 100),Z4040,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u112 (R (R Z2483 u80 80) u108 108) 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,(R u121 Z3039 121),Z981,Z981⟩,⟨(R u76 Z1436 76),Z3915,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u101 Z1941 101),Z4078,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u100 Z174 100),(R u100 Z2693 100),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u85 Z1105 85),(R Z3205 u122 122),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1559,Z3988,Z1559,Z1559⟩,⟨(R u44 Z2177 44),Z4128,(R u44 Z2177 44),(R u44 Z2177 44)⟩⟩,⟨⟨(R u76 Z496 76),Z2850,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1215,(R u112 Z3296 112),Z1215,Z1215⟩,⟨(R Z1655 u80 80),Z4019,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u112 Z2409 112)⟩,⟨⟨(R (R Z772 u75 75) u80 80),(R u121 Z2940 121),(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z3620,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u100 Z1860 100),Z4046,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u121 (R u114 Z2516 114) 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u114 Z2674 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z3085,Z989,Z989⟩,⟨Z1500,Z3956,Z1500,Z1500⟩,⟨(R u101 Z1987 101),Z4096,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z2753,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u85 Z1111 85),Z3211,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1571,Z3998,Z1571,Z1571⟩,⟨(R (R Z2219 u75 75) u108 108),Z4132,(R (R Z2219 u75 75) u108 108),(R (R Z2219 u75 75) u108 108)⟩⟩,⟨⟨Z531,Z2859,Z531,Z531⟩,⟨Z1232,Z3305,Z1232,Z1232⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4029,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u112 Z2414 112)⟩,⟨⟨Z791,(R u58 (R u57 Z2947 57) 58),Z791,Z791⟩,⟨Z1389,Z3787,Z1389,Z1389⟩,⟨(R (R u100 Z1869 100) u108 108),Z4052,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R (R u114 Z2589 114) u122 122)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u114 Z2684 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z3101 u108 108) u122 122),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1533,Z3971,Z1533,Z1533⟩,⟨Z2011,(R Z4114 u106 106),Z2011,Z2011⟩⟩,⟨⟨(R Z296 u69 69),(R u114 Z2796 114),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1159 85),(R (R Z3236 u59 59) u64 64),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1591,Z4010,Z1591,Z1591⟩,⟨(R u44 Z2226 44),Z4157,(R u44 Z2226 44),(R u44 Z2226 44)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z2900,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u121 Z1277 121),Z3339,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z4035,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,Z2420⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R u58 (R u57 Z2953 57) 58),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1421,Z3830,Z1421,Z1421⟩,⟨(R u101 Z1894 101),Z4061,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R Z2616 u49 49) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2643,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,(R u121 Z3029 121),Z930,Z930⟩,⟨Z1433,Z3886,Z1433,Z1433⟩,⟨(R u101 Z1932 101),Z4074,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u65 Z118 65),(R u100 Z2690 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1069 85),(R u121 Z3138 121),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1545,Z3985,Z1545,Z1545⟩,⟨(R u121 Z2102 121),(R Z4122 u106 106),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R Z404 u80 80),Z2811,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u85 Z1170 85),Z3292,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R Z1628 u28 28) u64 64),Z4015,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2382,Z4166,Z2382,Z2382⟩⟩,⟨⟨(R Z720 u80 80),(R u121 Z2937 121),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1339 u122 122),Z3579,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u100 Z1800 100),Z4043,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u112 (R (R Z2484 u80 80) u108 108) 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R u121 Z3040 121),Z982,Z982⟩,⟨(R u76 Z1439 76),Z3944,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u37 Z1960 37),(R Z4082 u106 106),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u76 Z175 76),(R u101 (R u85 Z2736 85) 101),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u85 Z1106 85),(R Z3206 u122 122),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1560,(R Z3995 u106 106),Z1560,Z1560⟩,⟨Z2188,Z4129,Z2188,Z2188⟩⟩,⟨⟨(R u76 Z497 76),Z2853,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1217,Z3301,Z1217,Z1217⟩,⟨(R Z1657 u80 80),Z4021,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u112 Z2411 112)⟩,⟨⟨(R (R Z773 u75 75) u80 80),(R u121 Z2941 121),(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3668,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R u100 Z1865 100) u108 108),Z4047,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R u114 Z2580 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u114 Z2675 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1037,Z3096,Z1037,Z1037⟩,⟨Z1513,Z3958,Z1513,Z1513⟩,⟨(R u101 Z1996 101),Z4098,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u76 Z184 76),Z2768,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u85 Z1112 85),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1572,Z4003,Z1572,Z1572⟩,⟨(R (R Z2220 u75 75) u108 108),Z4149,(R (R Z2220 u75 75) u108 108),(R (R Z2220 u75 75) u108 108)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),(R Z2880 u64 64),(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108)⟩,⟨(R u121 Z1265 121),(R u112 Z3306 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4031,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u112 Z2416 112)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R u58 (R u57 Z2949 57) 58),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1390 u75 75),Z3789,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z4054 u106 106),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R (R u114 Z2591 114) u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u114 (R u100 Z2685 100) 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1061 85),(R (R Z3102 u108 108) u122 122),(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1539,Z3978,Z1539,Z1539⟩,⟨(R u112 (R u100 Z2042 100) 112),(R Z4117 u106 106),(R u112 (R u100 Z2042 100) 112),(R u112 (R u100 Z2042 100) 112)⟩⟩,⟨⟨(R Z298 u69 69),(R u114 Z2797 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1166 85),Z3258,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1592,Z4011,Z1592,Z1592⟩,⟨(R u112 Z2358 112),Z4159,(R u112 Z2358 112),(R u112 Z2358 112)⟩⟩,⟨⟨Z645,Z2906,Z645,Z645⟩,⟨Z1288,Z3524,Z1288,Z1288⟩,⟨Z1765,Z4036,Z1765,Z1765⟩,Z2425⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R u58 (R u57 Z2956 57) 58),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u76 Z1423 76),Z3861,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u101 Z1895 101),Z4062,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2618 u49 49) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R u121 Z3037 121),Z936,Z936⟩,⟨(R u76 Z1434 76),(R Z3907 u106 106),(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨(R u101 Z1937 101),Z4075,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u65 Z130 65),Z2691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z3143 121),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1550,Z3986,Z1550,Z1550⟩,⟨(R u121 Z2106 121),(R Z4123 u106 106),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R u76 Z486 76),Z2839,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1199,(R u112 Z3293 112),Z1199,Z1199⟩,⟨(R (R Z1629 u28 28) u64 64),Z4016,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2394⟩,⟨⟨(R Z723 u80 80),(R u121 Z2938 121),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1340 u122 122),Z3614,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u100 Z1801 100),Z4044,(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u112 (R (R Z2486 u80 80) u108 108) 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,(R u121 Z3041 121),Z983,Z983⟩,⟨(R u76 Z1440 76),(R Z3950 u106 106),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u101 Z1985 101),Z4084,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u101 (R u85 Z2742 85) 101),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u85 Z1107 85),(R Z3207 u122 122),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1563,(R Z3996 u106 106),Z1563,Z1563⟩,⟨(R Z2217 u108 108),Z4130,(R Z2217 u108 108),(R Z2217 u108 108)⟩⟩,⟨⟨(R u76 Z499 76),Z2855,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1223,(R u112 Z3302 112),Z1223,Z1223⟩,⟨(R Z1658 u80 80),(R Z4023 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u112 Z2412 112)⟩,⟨⟨(R (R Z775 u75 75) u80 80),(R u121 Z2942 121),(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨(R (R Z1366 u28 28) u59 59),Z3756,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R u100 Z1866 100) u108 108),Z4048,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u114 Z2586 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u114 (R u100 Z2676 100) 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,(R (R Z3099 u108 108) u122 122),Z1039,Z1039⟩,⟨Z1516,Z3964,Z1516,Z1516⟩,⟨(R u101 Z1998 101),Z4100,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u114 Z2790 114),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u85 Z1156 85),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1580,Z4004,Z1580,Z1580⟩,⟨(R (R Z2221 u75 75) u108 108),Z4151,(R (R Z2221 u75 75) u108 108),(R (R Z2221 u75 75) u108 108)⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R Z2881 u64 64),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108)⟩,⟨(R u121 Z1268 121),(R u112 Z3307 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4032,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u112 Z2417 112)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R u58 (R u57 Z2950 57) 58),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1391 u75 75),Z3792,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4055,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R (R u114 Z2592 114) u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u114 (R u100 Z2687 100) 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1064 85),(R (R Z3104 u108 108) u122 122),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1541,Z3982,Z1541,Z1541⟩,⟨(R u112 (R u100 Z2048 100) 112),(R Z4119 u106 106),(R u112 (R u100 Z2048 100) 112),(R u112 (R u100 Z2048 100) 112)⟩⟩,⟨⟨Z331,(R u114 Z2798 114),Z331,Z331⟩,⟨(R u85 Z1167 85),Z3259,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1597,Z4012,Z1597,Z1597⟩,⟨(R u112 Z2369 112),Z4161,(R u112 Z2369 112),(R u112 Z2369 112)⟩⟩,⟨⟨Z657,Z2911,Z657,Z657⟩,⟨(R Z1336 u122 122),Z3572,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u100 Z1796 100),Z4037,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2427⟩,⟨⟨(R u114 Z924 114),(R u121 Z3026 121),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u76 Z1426 76),Z3880,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u101 Z1898 101),Z4066,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2619 u59 59)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2610518 ok2610518)
