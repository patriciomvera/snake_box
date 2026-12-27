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
private def s2610518 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200686117023) (lf 1711436585126035516) (lf 9518817198302440767492)) (node (lf 46732801122323) (lf 8707854109071898083468) (lf 3359031) (lf 46732801122323)) (node (lf 127004935774343) (lf 14967038159) (lf 16107044899) (lf 127004935774343)) (node (lf 1387141674136010772) (lf 69826572574767) (lf 138552827412566) (lf 1387141674136010772))) (node (node (lf 10000375941) (lf 1597507) (lf 141304359002353) (lf 10000375941)) (node (lf 12349243528) (lf 16174948559) (lf 3318163) (lf 12349243528)) (node (lf 1417379) (lf 1099008067021586596) (lf 100067638165556) (lf 1417379)) (node (lf 12416639145) (lf 13577312604388730732592) (lf 139654889193596) (lf 12416639145))) (node (node (lf 22541129293831) (lf 8486466157489704943750) (lf 9482770506747171700928) (lf 22541129293831)) (node (lf 1302559) (lf 1531274456545656852) (lf 136349106503696) (lf 1302559)) (node (lf 12819243183) (lf 1908967) (lf 138550679928886) (lf 12819243183)) (node (lf 16845856923) (lf 1126034062429536434) (lf 16845856923) (lf 16845856923))) (node (node (lf 113809185431687) (lf 1925327) (lf 3178773) (lf 113809185431687)) (node (lf 1351843) (lf 68725718605853) (lf 11274616867) (lf 1351843)) (node (lf 132504104607919) (lf 2056427) (lf 16643981379) (lf 132504104607919)) (node (lf 139101174472877) (lf 2039929) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 1597573) (lf 140200551833759) (lf 9445872513900345000124) (lf 1597573)) (node (lf 10537312403) (lf 100949364644900102929432590) (lf 3408193) (lf 10537312403)) (node (lf 8486285992611741450374) (lf 17114587295) (lf 16912449571) (lf 8486285992611741450374)) (node (lf 1396149973036613654) (lf 140203773452495) (lf 136354877866086) (lf 1396149973036613654))) (node (node (lf 13221798021) (lf 1859779) (lf 141304358969537) (lf 13221798021)) (node (lf 120407194837147) (lf 16174948557) (lf 3482023) (lf 120407194837147)) (node (lf 1053944579064430754) (lf 1099008067021340836) (lf 126455917625396) (lf 1053944579064430754)) (node (lf 12416622761) (lf 9445818464107209818288) (lf 12416622761) (lf 12416622761))) (node (node (lf 1122437) (lf 114362498449544) (lf 3227907) (lf 1122437)) (node (lf 86441664369572614550798358) (lf 14430126278) (lf 105563585773596) (lf 86441664369572614550798358)) (node (lf 16040452263) (lf 15638257833) (lf 126456722931776) (lf 16040452263)) (node (lf 35738221977645) (lf 2072821) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1187857) (lf 1679437) (lf 3359007) (lf 1187857)) (node (lf 1351717) (lf 16980353243) (lf 12214255651) (lf 1351717)) (node (lf 132504104607913) (lf 16980517101) (lf 17047249022) (lf 132504104607913)) (node (lf 69823350956091) (lf 140754200461496) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 1335443) (lf 1441187619047702560) (lf 2089087) (lf 1335443)) (node (lf 810733704834072708) (lf 14966972615) (lf 3244363) (lf 810733704834072708)) (node (lf 10920940892388331929608) (lf 9371950412022486253726) (lf 105564391079976) (lf 10920940892388331929608)) (node (lf 104465954168998) (lf 9372026984762365821102) (lf 16643981419) (lf 104465954168998))) (node (node (lf 9597689991) (lf 13758931077) (lf 17249050873) (lf 9597689991)) (node (lf 1286173) (lf 1712273) (lf 3391869) (lf 1286173)) (node (lf 15906250925) (lf 131407143297191) (lf 105565330604086) (lf 15906250925)) (node (lf 16711622825) (lf 2007267) (lf 16711622825) (lf 16711622825))) (node (node (lf 9887797121270329483268) (lf 127557309071496) (lf 3326211) (lf 9887797121270329483268)) (node (lf 122058542669966) (lf 6376104027) (lf 136349911810076) (lf 122058542669966)) (node (lf 1450033) (lf 16712016041) (lf 688195) (lf 1450033)) (node (lf 68723839311901) (lf 991319) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 936845489248256136) (lf 14027432133) (lf 3244331) (lf 936845489248256136)) (node (lf 6641602578041397330052) (lf 16980353181) (lf 1335363) (lf 6641602578041397330052)) (node (lf 12282405043) (lf 132507057627309) (lf 16107044948) (lf 12282405043)) (node (lf 69823350956063) (lf 16980599003) (lf 69823350956063) (lf 69823350956063)))) (node (node (node (lf 2483200005) (lf 9445602264933595545776) (lf 1153061709118423230) (lf 2483200005)) (node (lf 10256777044238822162438) (lf 16040714383) (lf 3359055) (lf 10256777044238822162438)) (node (lf 8560118005452542083208) (lf 17181688016) (lf 126455112319016) (lf 8560118005452542083208)) (node (lf 12416639157) (lf 62129722695761) (lf 136355548954736) (lf 12416639157))) (node (node (lf 13355835527) (lf 14430036103) (lf 17249018097) (lf 13355835527)) (node (lf 121506572181645) (lf 14430134419) (lf 3359103) (lf 121506572181645)) (node (lf 15906349229) (lf 1908841) (lf 117659958689846) (lf 15906349229)) (node (lf 12819341499) (lf 2056371) (lf 12819341499) (lf 12819341499))) (node (node (lf 112711552966797) (lf 1794253) (lf 3547567) (lf 112711552966797)) (node (lf 35736342732817) (lf 14698569883) (lf 117658348077086) (lf 35736342732817)) (node (lf 62126769446953) (lf 909419) (lf 15435874371) (lf 62126769446953)) (node (lf 139101174472891) (lf 1040439) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 12013756563) (lf 15906480325) (lf 3424565) (lf 12013756563)) (node (lf 100617059377319) (lf 69825364353055) (lf 14362632278) (lf 100617059377319)) (node (lf 1482805) (lf 9298240007368015970476) (lf 126458199326806) (lf 1482805)) (node (lf 106115691372719) (lf 9372081034554964132026) (lf 106115691372719) (lf 106115691372719))))) (node (node (node (node (lf 1106053) (lf 105015911309471) (lf 1711436585126035516) (lf 1106053)) (node (lf 46732801187861) (lf 1695823) (lf 3359035) (lf 46732801187861)) (node (lf 127005875364007) (lf 17114587351) (lf 16107462768) (lf 127005875364007)) (node (lf 9002857885867424759956) (lf 140203907735783) (lf 139652339056726) (lf 9002857885867424759956))) (node (node (lf 11074117765) (lf 1614019) (lf 17249067261) (lf 11074117765)) (node (lf 1507464) (lf 14027448465) (lf 3514795) (lf 1507464)) (node (lf 1532077) (lf 1062977070576468132) (lf 13087703092) (lf 1532077)) (node (lf 16711622839) (lf 141303419363537) (lf 16711622839) (lf 16711622839))) (node (node (lf 11342520455) (lf 13356277897) (lf 3162371) (lf 11342520455)) (node (lf 17044242358287) (lf 1761367) (lf 138548129792016) (lf 17044242358287)) (node (lf 11879702671) (lf 15638257833) (lf 139650191573046) (lf 11879702671)) (node (lf 1548349) (lf 16980582645) (lf 1548349) (lf 1548349))) (node (node (lf 113810124972175) (lf 1794243) (lf 3211543) (lf 113810124972175)) (node (lf 1368227) (lf 68725718556749) (lf 11275624488) (lf 1368227)) (node (lf 106114751766697) (lf 1941613) (lf 16644595832) (lf 106114751766697)) (node (lf 9298023808194401697964) (lf 141303956283577) (lf 9298023808194401697964) (lf 9298023808194401697964)))) (node (node (node (lf 1204359) (lf 9371810785588751483038) (lf 9445872513899808129212) (lf 1204359)) (node (lf 12147925139) (lf 14027448519) (lf 3440961) (lf 12147925139)) (node (lf 1384489) (lf 140202699612375) (lf 16912769148) (lf 1384489)) (node (lf 855785096552530086) (lf 140203773452463) (lf 138553901154406) (lf 855785096552530086))) (node (node (lf 1543577607) (lf 1679557) (lf 17249067249) (lf 1543577607)) (node (lf 120407060603027) (lf 14027432081) (lf 3449251) (lf 120407060603027)) (node (lf 11879686309) (lf 1892455) (lf 136351522422836) (lf 11879686309)) (node (lf 16711622837) (lf 9445818464106941382832) (lf 16711622837) (lf 16711622837))) (node (node (lf 11342585993) (lf 1044949476048404616) (lf 3252619) (lf 11342585993)) (node (lf 86441664369572614550798350) (lf 14899929286) (lf 10469670940) (lf 86441664369572614550798350)) (node (lf 12819226767) (lf 16712081641) (lf 136352327729216) (lf 12819226767)) (node (lf 35738221977629) (lf 2007221) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 82208726765350394861289480) (lf 6241787981) (lf 3424553) (lf 82208726765350394861289480)) (node (lf 29140078370853) (lf 14832853149) (lf 12215148598) (lf 29140078370853)) (node (lf 132503030800529) (lf 16175177933) (lf 14362001492) (lf 132503030800529)) (node (lf 35738356211743) (lf 136905574121656) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 1597587) (lf 1441187619047604256) (lf 1720444884026638398) (lf 1597587)) (node (lf 30238650327059) (lf 16040714439) (lf 3260747) (lf 30238650327059)) (node (lf 101716168335497) (lf 140752388325584) (lf 13087604776) (lf 101716168335497)) (node (lf 104465887019174) (lf 9372022478413690945710) (lf 16644923512) (lf 104465887019174))) (node (node (lf 11208302727) (lf 14430101703) (lf 17249050865) (lf 11208302727)) (node (lf 51129237069845) (lf 16174948497) (lf 3416479) (lf 51129237069845)) (node (lf 12684992677) (lf 1071984270166999238) (lf 12214362166) (lf 12684992677)) (node (lf 9150449853405433594024) (lf 2007251) (lf 9150449853405433594024) (lf 9150449853405433594024))) (node (node (lf 9887797121271134789636) (lf 12175328519692063703106) (lf 3350935) (lf 9887797121271134789636)) (node (lf 18144022470673) (lf 6241869851) (lf 138548935098396) (lf 18144022470673)) (node (lf 62126769446959) (lf 16712081641) (lf 1597524) (lf 62126769446959)) (node (lf 68723570810909) (lf 991287) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 936845489248239752) (lf 14832771277) (lf 3309867) (lf 936845489248239752)) (node (lf 1368103) (lf 139103053652125) (lf 688163) (lf 1368103)) (node (lf 12550856883) (lf 16980484301) (lf 16643981396) (lf 12550856883)) (node (lf 106115691405495) (lf 16980598971) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 10000343173) (lf 1153027620231151800) (lf 1153061708313116862) (lf 10000343173)) (node (lf 12416360585) (lf 1712209) (lf 3490133) (lf 12416360585)) (node (lf 8560118009301034123400) (lf 17181671632) (lf 136350717116456) (lf 8560118009301034123400)) (node (lf 136901614297269) (lf 13577312605488510992432) (lf 139654083887216) (lf 136901614297269))) (node (node (lf 13356032135) (lf 15503777927) (lf 141303956250817) (lf 13356032135)) (node (lf 990878240020267148) (lf 14698569875) (lf 3383707) (lf 990878240020267148)) (node (lf 15906218125) (lf 62129454243881) (lf 126456051843126) (lf 15906218125)) (node (lf 12685107355) (lf 1859795) (lf 12685107355) (lf 12685107355))) (node (node (lf 918828892453707908) (lf 1925325) (lf 3178765) (lf 918828892453707908)) (node (lf 1335331) (lf 9224371956933029675162) (lf 136350046027806) (lf 1335331)) (node (lf 62125695639569) (lf 1941739) (lf 15436636262) (lf 62125695639569)) (node (lf 106115557138605) (lf 843863) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 14161240211) (lf 15906611405) (lf 3473717) (lf 14161240211)) (node (lf 127005338443943) (lf 12913288357382577635358) (lf 15435874339) (lf 127005338443943)) (node (lf 169328817643556) (lf 1957999) (lf 15772336214) (lf 169328817643556)) (node (lf 140200686117047) (lf 2072701) (lf 140200686117047) (lf 140200686117047))))) (node (node (node (node (lf 1204357) (lf 140200551866551) (lf 9445872513900345131228) (lf 1204357)) (node (lf 46732801122309) (lf 6376005711) (lf 3391803) (lf 46732801122309)) (node (lf 127005875298439) (lf 14967038111) (lf 16643981347) (lf 127005875298439)) (node (lf 9002839869819446395028) (lf 140203907735759) (lf 15772467302) (lf 9002839869819446395028))) (node (node (lf 11074183301) (lf 1630403) (lf 141304358969585) (lf 11074183301)) (node (lf 12349243528) (lf 1712333) (lf 3285391) (lf 12349243528)) (node (lf 1925293) (lf 1099005867595432100) (lf 12080283700) (lf 1925293)) (node (lf 12953526453) (lf 9445818464107210014928) (lf 12953526453) (lf 12953526453))) (node (node (lf 1122439) (lf 15637979273) (lf 3187075) (lf 1122439)) (node (lf 52228882915351) (lf 122060220809414) (lf 139647641436176) (lf 52228882915351)) (node (lf 12819226791) (lf 16175145191) (lf 12885590080) (lf 12819226791)) (node (lf 35738222026805) (lf 2040053) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 927837190414786694) (lf 1925339) (lf 3293463) (lf 927837190414786694)) (node (lf 1466531) (lf 68725718556701) (lf 12080021539) (lf 1466531)) (node (lf 132504104607917) (lf 68727060930637) (lf 16913031292) (lf 132504104607917)) (node (lf 9298010295745849426076) (lf 141303956185273) (lf 9298010295745849426076) (lf 9298010295745849426076)))) (node (node (node (lf 1335431) (lf 1581121) (lf 9335178535360133824700) (lf 1335431)) (node (lf 10537312389) (lf 14966989007) (lf 3473729) (lf 10537312389)) (node (lf 10920688686960707141640) (lf 140202699579599) (lf 17046683683) (lf 10920688686960707141640)) (node (lf 104465954169010) (lf 9372026984762366017742) (lf 139653412798566) (lf 104465954169010))) (node (node (lf 1543626759) (lf 13758931077) (lf 141304358904001) (lf 1543626759)) (node (lf 981886983818403986) (lf 132505178579089) (lf 3187075) (lf 981886983818403986)) (node (lf 12685025453) (lf 128108608413863) (lf 138550545711156) (lf 12685025453)) (node (lf 12953526441) (lf 9445818463007429755056) (lf 12953526441) (lf 12953526441))) (node (node (lf 1187977) (lf 127556637982856) (lf 3293443) (lf 1187977)) (node (lf 122056462254222) (lf 122060220809414) (lf 117658213859356) (lf 122056462254222)) (node (lf 16040583343) (lf 1974505) (lf 138551351017536) (lf 16040583343)) (node (lf 68723839311925) (lf 1040505) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 936828446616682632) (lf 5167947789) (lf 3457321) (lf 936828446616682632)) (node (lf 29139809902597) (lf 16980353229) (lf 12885426211) (lf 29139809902597)) (node (lf 8855301943827497320616) (lf 139104396091597) (lf 15435874388) (lf 8855301943827497320616)) (node (lf 69823350956087) (lf 140754200363192) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 873787397950718084) (lf 1441187618913386528) (lf 1153061709118554334) (lf 873787397950718084)) (node (lf 30238650327047) (lf 13893165199) (lf 3293515) (lf 30238650327047)) (node (lf 101716168319113) (lf 14899970256) (lf 11274977320) (lf 101716168319113)) (node (lf 106115288719541) (lf 1974385) (lf 16912449643) (lf 106115288719541))) (node (node (lf 13355786375) (lf 15503843527) (lf 141304224686273) (lf 13355786375)) (node (lf 85837127663781805736280084) (lf 16174948497) (lf 3441021) (lf 85837127663781805736280084)) (node (lf 11611185293) (lf 1071984270166999206) (lf 13087719478) (lf 11611185293)) (node (lf 4228341787) (lf 2056419) (lf 4228341787) (lf 4228341787))) (node (node (lf 112710479126669) (lf 1695949) (lf 3416479) (lf 112710479126669)) (node (lf 35736342749213) (lf 14967087323) (lf 139648446742556) (lf 35736342749213)) (node (lf 62126769446957) (lf 16175145129) (lf 14362001475) (lf 62126769446957)) (node (lf 106115557187765) (lf 1040487) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1204243) (lf 15906513101) (lf 3457327) (lf 1204243)) (node (lf 30239724216359) (lf 1135028616763637916) (lf 1335380) (lf 30239724216359)) (node (lf 12282388627) (lf 16980484269) (lf 16912449620) (lf 12282388627)) (node (lf 106115691405471) (lf 17114816731) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 11074084997) (lf 1153027620231119024) (lf 1148555359906676926) (lf 11074084997)) (node (lf 1212552) (lf 1712335) (lf 3277149) (lf 1212552)) (node (lf 10994736881380318609442) (lf 1892579) (lf 138549740404776) (lf 10994736881380318609442)) (node (lf 106115288719529) (lf 13577312605488510795824) (lf 138555109113976) (lf 106115288719529))) (node (node (lf 891803995215036551) (lf 127008023109831) (lf 17249018049) (lf 891803995215036551)) (node (lf 990895282651873420) (lf 981902380672499858) (lf 9664364560) (lf 990895282651873420)) (node (lf 91277957943850287122137102) (lf 16175145191) (lf 131953610063926) (lf 91277957943850287122137102)) (node (lf 12819325083) (lf 1859763) (lf 12819325083) (lf 12819325083))) (node (node (lf 25840603766799) (lf 1695939) (lf 3293453) (lf 25840603766799)) (node (lf 303139) (lf 1810525) (lf 138549069316126) (lf 303139)) (node (lf 62126769446929) (lf 1958123) (lf 1925187) (lf 62126769446929)) (node (lf 139101174472885) (lf 843831) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1220629) (lf 14832738445) (lf 3506485) (lf 1220629)) (node (lf 100616656707719) (lf 14967070935) (lf 15436374118) (lf 100616656707719)) (node (lf 169328817643540) (lf 69826572574823) (lf 131955757547606) (lf 169328817643540)) (node (lf 106115691307167) (lf 208915598770236) (lf 106115691307167) (lf 106115691307167))))) (node (node (node (node (lf 1335429) (lf 140200551833775) (lf 9445872513900345131196) (lf 1335429)) (node (lf 10182981046450943836164) (lf 7449862223) (lf 3375425) (lf 10182981046450943836164)) (node (lf 6715398561535624495238) (lf 17114587343) (lf 16644333688) (lf 6715398561535624495238)) (node (lf 1499191) (lf 140203907735727) (lf 131956831289446) (lf 1499191))) (node (node (lf 13221666949) (lf 1728707) (lf 17249067257) (lf 13221666949)) (node (lf 32437673631771) (lf 16174948557) (lf 3457393) (lf 32437673631771)) (node (lf 1532079) (lf 1099008066618687652) (lf 117659824472116) (lf 1532079)) (node (lf 136902151184565) (lf 8892402629997261095088) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 11342520453) (lf 127557309087940) (lf 3195139) (lf 11342520453)) (node (lf 52228882882575) (lf 14899929298) (lf 100066027552796) (lf 52228882882575)) (node (lf 11745419407) (lf 16712016103) (lf 117660629778496) (lf 11745419407)) (node (lf 68723839311931) (lf 16712114357) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 927837191354310790) (lf 1053962173398220994) (lf 3490077) (lf 927837191354310790)) (node (lf 1859747) (lf 12839492372788972978204) (lf 12080930868) (lf 1859747)) (node (lf 132503030833297) (lf 68727060930605) (lf 17046683715) (lf 132503030833297)) (node (lf 1564735) (lf 140754200461544) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1597575) (lf 1441187619047702576) (lf 9445872510601273245884) (lf 1597575)) (node (lf 12147925125) (lf 16040730831) (lf 3162443) (lf 12147925125)) (node (lf 10920940892388331929636) (lf 140202699579551) (lf 17046986878) (lf 10920940892388331929636)) (node (lf 101167352135846) (lf 8855513644349823500462) (lf 16108052592) (lf 101167352135846))) (node (node (lf 4764917767) (lf 1613957) (lf 17249067201) (lf 4764917767)) (node (lf 981886983952621714) (lf 1974481) (lf 3219847) (lf 981886983952621714)) (node (lf 11879686285) (lf 127008828350631) (lf 139650057355316) (lf 11879686285)) (node (lf 16711688377) (lf 2056437) (lf 16711688377) (lf 16711688377))) (node (node (lf 1384585) (lf 127557309087880) (lf 3318163) (lf 1384585)) (node (lf 122058542669978) (lf 8120885333) (lf 126454307012636) (lf 122058542669978)) (node (lf 16040452239) (lf 2040041) (lf 139650862661696) (lf 16040452239)) (node (lf 68723839311917) (lf 991335) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 936845489248256140) (lf 7315628109) (lf 3195179) (lf 936845489248256140)) (node (lf 12148088997) (lf 14832738461) (lf 1597475) (lf 12148088997)) (node (lf 8855234388183685070992) (lf 139104396091565) (lf 1925204) (lf 8855234388183685070992)) (node (lf 69823350956079) (lf 17114833147) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 4630618117) (lf 106115691421873) (lf 1153061709118554302) (lf 4630618117)) (node (lf 10256777031044682629126) (lf 16040845519) (lf 3342667) (lf 10256777031044682629126)) (node (lf 128105521225897) (lf 17181688028) (lf 117659019165736) (lf 128105521225897)) (node (lf 101717107974313) (lf 62129856946281) (lf 17047576702) (lf 101717107974313))) (node (node (lf 11208351879) (lf 15503909063) (lf 17249050817) (lf 11208351879)) (node (lf 85837127663781805736230924) (lf 14698602707) (lf 3539325) (lf 85837127663781805736230924)) (node (lf 15906218149) (lf 1044962122311188646) (lf 12214501430) (lf 15906218149)) (node (lf 1414164371881811994) (lf 2056403) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 112710479093893) (lf 1679555) (lf 3514795) (lf 112710479093893)) (node (lf 35736342749201) (lf 14967070875) (lf 100066161770526) (lf 35736342749201)) (node (lf 35737416572945) (lf 893035) (lf 14362894422) (lf 35737416572945)) (node (lf 106115557187741) (lf 1040471) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 10403094675) (lf 14832738501) (lf 3391797) (lf 10403094675)) (node (lf 30239321546759) (lf 1826911) (lf 14362001443) (lf 30239321546759)) (node (lf 6863008549520194945170) (lf 15906480301) (lf 17046683732) (lf 6863008549520194945170)) (node (lf 140200686117051) (lf 17114816699) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 13221568645) (lf 1153027620096901296) (lf 141304359002361) (lf 13221568645)) (node (lf 1507476) (lf 16174948559) (lf 3211615) (lf 1507476)) (node (lf 1433773) (lf 1099008067021586628) (lf 139649252048936) (lf 1433773)) (node (lf 12953526455) (lf 13577312605488242360368) (lf 139654620758136) (lf 12953526455))) (node (node (lf 1122313) (lf 127008023044231) (lf 17248952513) (lf 1122313)) (node (lf 990895282651824268) (lf 6241820693) (lf 117657408552976) (lf 990895282651824268)) (node (lf 11879702695) (lf 16712016103) (lf 136351656640566) (lf 11879702695)) (node (lf 12550824091) (lf 1728691) (lf 12550824091) (lf 12550824091))) (node (node (lf 43433863667727) (lf 1794255) (lf 3457297) (lf 43433863667727)) (node (lf 319523) (lf 68725718605909) (lf 139648580960286) (lf 319523)) (node (lf 106114751783081) (lf 1925347) (lf 16107724912) (lf 106114751783081)) (node (lf 106115557073053) (lf 712759) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 29139004465171) (lf 15906480269) (lf 3522869) (lf 29139004465171)) (node (lf 127005875314855) (lf 17114587355) (lf 1925155) (lf 127005875314855)) (node (lf 169328347742228) (lf 69826572574799) (lf 136353804124246) (lf 169328347742228)) (node (lf 140200686117039) (lf 208915598639164) (lf 140200686117039) (lf 140200686117039))))))
set_option maxRecDepth 65536 in
private def p2610518 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168e06a81eb0421 0x4a22d2c1710319 0xc6a0fbc1f703fe 0xebc20541ff885e) (w 0xc34162440b881e 0x120625d8480881f 0xca22d3c4b30961 0x192191c3230762)) (q (w 0xef419a4329829e 0x16a61db84148763 0x2ec05f81bb015d 0x16b625d84b88b57) (w 0x16be18082330595 0x16c62a581b10a21 0x1536218843d0a99 0x7d60fa81fd0251))) (q (q (w 0x12220fec0ef0231 0x6bc2d845b38966 0x16d40d6851a8b6b 0x10bc18b41ad8b62) (w 0x107e20f83e68b63 0xf223cc4ab08f1 0x8dc19b403d8472 0x16de2d984768b6b)) (q (w 0xfa22dcc2370591 0xc1416345bb8786 0x16fe11c82ca8b7b 0xfb22e0c4bb090d) (w 0x118c04b435386a6 0x58e0b18128812f 0x1192231c2af0635 0x115c233444f889e)))) (q (q (q (w 0x11cc250849488af 0x52232c11d04a6 0xf5c2cf44678472 0x170e18782c6892b) (w 0x9c61268271049d 0x11da2e2c12b0251 0x158c00a45c78966 0xdb420545638a0e)) (q (w 0x126c251847c86db 0x128e0ba80148937 0x4a22e4c0f90321 0x170425c4205840a) (w 0x119e11284668973 0xb2a2e0c2fd0b7d 0xefc0c745cb860a 0x173e1f882da8b9b))) (q (q (w 0x63a239c4730239 0x128e07f823b0946 0xa4416a827704cd 0xb6a2e8c3190636) (w 0x13aa055c2bb0156 0xaee07180e5031e 0x12d2012c0250649 0x27216dc3ff08f2)) (q (w 0x6ac2904479809a 0xf141f544b58346 0x12c62d984b08a43 0x10522d9c08d0149) (w 0x4dc1bc45d387de 0x11aa2eac31f064a 0x114c228446b8956 0x80c099812888a3))))) (q (q (q (q (w 0x5c42d281850306 0x114e0b981288407 0xf9a255c1f30435 0x16dc10845d7878a) (w 0x4c41d245b782fa 0xfdc09441318756 0x112c224800087ef 0x112e1e2831e8893)) (q (w 0x17660a2813f0431 0x11fa2edc02901e1 0x11c408e445988b2 0x11fe248825288e3) (w 0x100a248c1d50251 0x12a425345dd8962 0x177e0998182894f 0xc8203cc07902ed))) (q (q (w 0x110c000417786ea 0x12a42364443888a 0xfde1b083f6888b 0x5f2236c2090839) (w 0x5f222ac45508ee 0x6fc1e0447788fa 0x6ec0f141c18382 0x11f60a380648377)) (q (w 0x17860d583c707d5 0x175a248c1db0921 0xc1418a45d7865a 0x741bb80f08bc7) (w 0x8ac128844b064a 0x6c40bc83c5054a 0x176c190401d87d6 0x47c00e83790baa)))) (q (q (q (w 0xfac0d181b1020e 0x10c42cb803b01c6 0xcb41e281790872 0x14ba00ec5d7065e) (w 0x76196801d0bc2 0x72197c1a30a41 0xfb200ec5d7084e 0xc7419b444b869e)) (q (w 0xe2c09445d7867e 0xf1c21e83e88bb7 0xadc17e82c48bcb 0x17a615c82c88bcf) (w 0x17ae0fd83030831 0x75e0eb81df0251 0x63a0efc3090831 0xa4c1c845ed8076))) (q (q (w 0x17c618e83348bdf 0x6342f681450211 0x8722f9c2c9031e 0x7e40eb45f582c2) (w 0x12aa2fbc21d043e 0x5940b0812903ae 0xb941ff44ab8bee 0xbb4152831a8bf3)) (q (w 0x87c0b281f48bf7 0xc1418c45fd8436 0x17ce15d85f28bff 0x180615083010631) (w 0x180e17e82eb062d 0xb022d9c0490b65 0x6c04f42c18936 0xcfc290449b8146)))))) (q (q (q (q (q (w 0x7e40b281288c0b 0x181e10d821f03e6 0x101a2f5c42f0bd5 0x5042e2460986d2) (w 0x182e01a83368b8b 0xb2a228c4510001 0x584248460d8606 0x8740fc84908c1f)) (q (w 0x6e41054611843e 0x184e1a683ac8417 0x63a102c2070409 0x5160b885a5028a) (w 0x612105c5a50416 0xc0c16345df8bbe 0x185e09f81908c2b 0x60c0a282030415))) (q (q (w 0xd14127418382e2 0x7d410e4203855e 0x82e0c382ba83eb 0x7660f081d90251) (w 0x78608f812703c9 0x7960fc86170439 0x80a15dc3d10929 0x74426342038476)) (q (w 0x183c30344958a82 0x59410f46078c22 0xa6419441db83b6 0x11f601b847c8653) (w 0xe4a1b0c36107f1 0xd741c6439386ba 0x9061128240871b 0xaf21c7c35d071d)))) (q (q (q (w 0x38c08342bd844e 0x4260718108820f 0xde21c8c35d0721 0x384078437986b6) (w 0x1e60df807881e3 0x17ba0dfc0e10b89 0xf240bb43f986ba 0x171611185d082ef)) (q (w 0x17ca251c2250945 0x113400045d1830e 0x62238000889b 0x4f208ec46f0239) (w 0x120c0db413d88ea 0x6de24281b6888f 0x94a237c48f04a5 0x125c12944758926))) (q (q (w 0xa2624c828884a7 0x111a234c4bb08d1 0x12ec14444478976 0x6de25981b68513) (w 0x4f222fc4a908bd 0x12b4237413d8952 0x6257800088df 0x11d208ec4af0239)) (q (w 0x128422e4475894a 0x1136250844c88bb 0x5212ec25d0029 0x88c00a4227844e) (w 0x120e27780148447 0x52110c2210029 0x8a400a4225844a 0x95e12b80148453))))) (q (q (q (q (w 0x52131c2630029 0x154c00a44858a26 0x124e2b28014891f 0x5224bc5690029) (w 0x155c00a44998abe 0x129629a80148943 0x52254c55b0029 0x4c13340158a46)) (q (w 0x2600482668027 0x1e2007c00f04cd 0x36c241407981ca 0x886278822081b7) (w 0x1212114c0e70451 0x13d4247426789c6 0x121628584928907 0x1262247c50f092d))) (q (q (w 0x13e425044938a06 0x126627584a4892f 0x52250c4fd0951 0x114101401589ce) (w 0x72c0e684d28407 0x3c0098562894b 0x942254c5930012 0x12b61a682af045e)) (q (w 0x85422ac4550911 0xcda257c0830396 0xaa41d244b381fe 0x8140c643a586d6) (w 0x138e1f784188977 0xe6a275c1590429 0x43a1acc35706b2 0x123a087c0df01ba)))) (q (q (q (w 0xe6e2cb8009001e 0x1652277c1950319 0x174a281c35707fa 0x71c1ff450b8842) (w 0x144e1c183aa838f 0x1372291c2370665 0xacc12544dd8412 0x16342628345046e)) (q (w 0x5c4277424b8b36 0x38401482228567 0x14d61c285d289df 0x125a2a9c0130449) (w 0x15ec0098009001e 0xb341dd83328aaf 0x156e1a282370706 0x12e610984b90825))) (q (q (w 0x13ba1f9c3f3080d 0x4c1cd44ef801e 0x584094439b8b2e 0x8e42a9455f82ca) (w 0x3c24945538466 0x8522b2c58f0026 0x73e0e783670bba 0x41a2b4c2370595)) (q (w 0x15ee19b83330292 0x7e127801f048d 0x89a2cac14d071d 0x10941f345978572) (w 0x17761478390884b 0xcd2162c30b0589 0xff200ec333003a 0xa7418c45ef839a))))))) (q (q (q (q (q (q (w 0x3340a580648be7 0x10c42dd414b819e 0x9f405c805a8b77 0x1b4038812f0042) (w 0x1c6148824080b7 0x29205cc2370bd1 0x182a052c049011e 0xdac1d6412f8066)) (q (w 0x183e2e682c88c17 0x1482308c045044d 0xdf42094617869e 0x76c0fb821a8827) (w 0x186e08285d68c33 0xf9a30ec2af0631 0x18861e1861f869e 0xc52311c2af0625))) (q (q (w 0xf4c29946258562 0x154616785508c4f 0x8d419946298aaa 0xe0c20a462b8712) (w 0x15e02b85aa8c5b 0x27404f804f0365 0xda41e484048b57 0xe14183841a8c5f)) (q (w 0x18ce18183188c63 0x18d600980090441 0x922160c2c102f9 0x12404e4637845e) (w 0x18ee041817c8c73 0x23431c463d83a6 0x18fe11982c88c73 0xf0c320c1af07d1)))) (q (q (q (w 0x19161a383e68c87 0x1902160c0830581 0x1f404e4647878a 0x192e0ab82128c93) (w 0xfb60d7843d07d9 0x109c30fc3c50c3d 0x15841ec85670c9b 0x28a299c5330c4e)) (q (w 0x109c1f34567809e 0x193e0d883ea8c4f 0xb2c14682b7001d 0xcc12782710592) (w 0x19161e286448ca3 0x181215ec2d90579 0x165420c42d98356 0x15442b04415882a))) (q (q (w 0x165615283148aa3 0x194e152822b0491 0x17062d785c1001d 0xfca31ac00f0c69) (w 0x157431a43f386d2 0x12b602484ac8c6b 0x11411c86530b81 0x170609d83788473)) (q (w 0x18222e7c2fd0b9d 0xc0431a46098792 0xa3c20d465385fa 0xadc1634655851a) (w 0x196602482488caf 0x188232dc0450481 0x7340bd46218862 0x175c328857a8cbb))))) (q (q (q (q (w 0x194618e8347046e 0x197e156805500e5 0x17a4126804504b9 0x157427885530c6a) (w 0xadc32982c689e3 0x942278c4f10abb 0x1562278c4f1054a 0xae42dc8559879e)) (q (w 0x158427880450442 0x18d2110c533065e 0xa2c15284f18aba 0x8840248251049a) (w 0x14cc0d185508443 0x9422a8c2210aaa 0x1140514555855e 0x88611086288abb))) (q (q (w 0x154411085210ac1 0x1562290c34f0443 0x14842b082210682 0xda421084048443) (w 0x642210c3c907de 0x3fc0c7452183f6 0xcc01a860e8aa3 0x16bc11584f08067)) (q (w 0x1582278c6290442 0x28a2acc4f1078a 0x15641f58245848a 0x13c42b081a30442) (w 0xd3c19742218a66 0x5c41e58184865f 0x13c618385348797 0xf2a09ac13501e1)))) (q (q (q (w 0x120a077c19701de 0x15bc00780090026 0x22c04784828797 0xb1c11f85968a67) (w 0x57c0b145358596 0x944149865a82c7 0xb441294559848e 0xa4078425384de)) (q (w 0xba415b85ce8053 0x2b60de80ac8b2f 0x173e14e82a5001d 0x101409c81b90251) (w 0x242b244098812 0x114412945658b1e 0xffc0be83fd0032 0xadc162401982f6))) (q (q (w 0x53c14c838e84a7 0x47c09381e2829f 0xb1606e865c83c7 0x27c0d183d909d1) (w 0x114603e84270a1a 0x66e0cd83c707d1 0xf1e27b82cf09e5 0x18321f4c3cf09f5)) (q (w 0xcb4306458f846e 0xf340c784fb0a1a 0x13cc16784f7079e 0x664197850502e2) (w 0x3f402181fc865b 0xcb4045808f01b6 0x36a077c0ef032e 0x17c207ec08b011e)))))) (q (q (q (q (q (w 0x6640a241038206 0x36c05c8108828b 0x6640248045031e 0x3be0a280ef02e2) (w 0x664050823901f9 0x14141e380ef09fe 0xcc05140a1865e 0x3f61e9850481df)) (q (w 0x13ea0a2c31d0a45 0x28427483dd05b2 0x28605084e901fa 0x17d207ec297001d) (w 0x18640ed849103ee 0x7de1f684ec832f 0x5fa0fec4330c5d 0x28427280dd08a2))) (q (q (w 0xb660d185ba82ff 0x1412146c28d0635 0x1412196c3d1078a 0xf6c27d83d1067e) (w 0xf44282832d07d6 0x14141ef84e90346 0xd2c1f3432d87a2 0x13ea1a5c439078a)) (q (w 0x36a1e3c33f07aa 0x186c2f4824d045e 0xfc27d82370ca2 0x43c08683390676) (w 0x13fc06f810b02b2 0x140419684f701ba 0x37623d84450696 0x37427083c50c9d)))) (q (q (q (w 0x37606e84e106a2 0x190427640df83ee 0x1432086c3c501ba 0x37c0868429078e) (w 0x5fc06ec0dd09da 0x436162850881bf 0x432087c0df0c8d 0x13b406f83e70786)) (q (w 0x139406e834f021e 0xc0c18b40a18142 0x8bc024824c81bb 0x9c415b80fc81bf) (w 0x36c09785b90596 0x8dc19980df0172 0xcb427b84ff063a 0x36e050850507d2))) (q (q (w 0x13ec05083cf0a09 0x2841a080da8143 0x36e15a83188143 0x1e405483610781) (w 0x9fc2e040798382 0x37e1e483f28153 0x65a07ec1950c0d 0x5540e7410d885a)) (q (w 0x55600984ee821f 0x36a0bfc4230ba5 0xc04841978606 0x22c04f400b8016) (w 0xf341e985428383 0x7de1e98538839f 0xf7c2bf427187a2 0xb16138853f04ff))))) (q (q (q (q (w 0xc5a196c35d0bb5 0xbc4206428d851a 0x77e10081de8697 0xb2a1b0c03b0595) (w 0x8dc2f343c1806a 0xaac1518008878f 0xfa6050844287cf 0x1122000c0a10001)) (q (w 0x28422643f38142 0x10a60508472881b 0x472216c0a108e1 0x284232411d8142) (w 0x6605080188887 0x286044808d0ac5 0x1116064802d0195 0xe9a0a2c3410289))) (q (q (w 0xb1a09bc1370256 0xf3c2c643a78572 0x4e405f4449879a 0xf0401e413b8276) (w 0x67c0c6403d86c2 0x6940524361877e 0x12ec07c8452814b 0x171c31d40f98322)) (q (w 0x1136102841c8783 0x9d613d82750629 0x148a228c1cb0c75 0xd7416785570682) (w 0xd7c132826104b6 0x9861b3844284b7 0xa61908029063d 0x4961af835b024a)))) (q (q (q (w 0x107a132c19f013d 0x134127435b8786 0x6000809686bb 0x17841e2864f0249) (w 0x3a41934097869e 0x10b407b83f2824b 0xd7e0ac820e81ef 0x10a2135c26b0741)) (q (w 0x16120f4c1ef03d2 0x25c2c983cf04b6 0x2141f940978ade 0xa1c142839e83df) (w 0xa1621184e284b7 0xb9e23a849d05cd 0x184a1b3c0450909 0x67c290439f86d2))) (q (q (w 0x67c0fd818c8743 0x41608283368787 0x7cc0fc80e30251 0x107e04b818d031e) (w 0x114e157834d048d 0xb8e17182df08fd 0x9ae173826f04d5 0x9aa011c0230269)) (q (w 0x105a09ac25b05a2 0x7ec20c425b8706 0x4a604b812884d7 0x175220bc0970b89) (w 0x25c0eb4465812e 0x11c604b85f683af 0x3f2239c0970bf9 0x25c0df40fd812e)))))))) (q (q (q (q (q (q (q (w 0x81604b8204837f 0x7620fac09703e9 0x25c0c141d9812e 0x11d604b84ba8307) (w 0x3a004c0970011 0x25c009400f812e 0x11ee04b855e8027 0x12aa086c0970219)) (q (w 0x25c2a94491812e 0x8e604b8238893b 0x58a204c0970811 0x25c3284163812e) (w 0x12ee04b85ce8957 0x5521f3c09707cd 0x25c2264155812e 0x25e04b80f8889b))) (q (q (w 0x126207cc0090029 0x1212270c0090026 0xa7425d80090026 0x3c25044e3854a) (w 0x1552250c0090026 0x3e2272c04f06aa 0x99a07cc013001e 0x58a274c0090026)) (q (w 0x58e10f821b03e6 0x13b60e281c90851 0x39607280e10309 0x25a0a7c14f01a1) (w 0xd541d54097840a 0x3c2744185855e 0x138600784e089d3 0x12ca277c1f30251)))) (q (q (q (w 0xd261a48551077a 0x12421dec1f909dd 0x128c1a44491887e 0x11c40af81d68693) (w 0x8b4124415f82c6 0xbac2544163854a 0xa8c15584a883af 0xc8413c837888e3)) (q (w 0xd941304279864a 0xbac177801284c3 0xe261c4817e8947 0xc8a0ebc2ef03ad) (w 0x12a21b5c36b0456 0xffa259c2ff060e 0x12a2277c17d057e 0x6c430244f3854a))) (q (q (w 0x13ee2f6822489ef 0xeb227fc2a90635 0x6740af4501854e 0x12a41fa81de82bf) (w 0xc5c18c82730caa 0x12a20efc2010612 0xf7c29d420185fe 0xcb41d843db87b6)) (q (w 0x12a20c5c18b02e6 0x104a196c2e905da 0xb6429d43b183e2 0xba417684e08827) (w 0x142604184d48a0b 0x158a286c1490321 0xa7c1d64521808a 0xfc423d822b02aa))))) (q (q (q (q (w 0x11ea0aac321063e 0xed40aa429f81be 0xda41e4860901be 0xabc1cf40df869a) (w 0xc7e024852082ab 0xbce1b982f30809 0x40a1cfc15309d9 0x53c23641038716)) (q (w 0x80418b414f8412 0x8bc012809c8403 0xb5c05740258092 0x1ee03d82bc815f) (w 0x7b415ec455041d 0xdae1a6836a85af 0x65a1d6c42309e1 0x10cc0aa41978856))) (q (q (w 0xbce1e482f282ab 0x77a130c35704c1 0x3940c141df885e 0x4d61ac81348307) (w 0x10821abc1d30781 0xfb21acc3ad0a0a 0xee40c943ad869e 0xfb6022824e8783)) (q (w 0xfc6152829d0011 0xaea236c0a1013d 0x91419344ed8c42 0xdd420383b502ee) (w 0x86c0f983bd037e 0x5de1e4819f043e 0x67c0bb81e503b1 0x6fe146820082ef)))) (q (q (q (w 0xcb40f2c3070be5 0x6fe21185fb037e 0x133a100c62109da 0xe0425c421f8106) (w 0x8061678200848b 0x10a21bac2ff0ac9 0x7140e481e9048a 0x117421441c5873e)) (q (w 0x5060a081288393 0x10b2055c0ab0025 0x118404341e981d6 0x37a043c22107d2) (w 0xbfc31640df83ba 0x91614e831283bb 0x8121c4c3070711 0xd04128439f8262))) (q (q (w 0xdd6183837484a3 0x18121c7c293071d 0x109c32243e98346 0x11761a6801e880f) (w 0x9541538393026d 0xf642974137823e 0x11860d584b5084e 0xa2207ac0f501ed)) (q (w 0xbec08883970732 0x127c015802d005e 0x10b408e826107e6 0x4441cb813c805f) (w 0xbc000802b005a 0x3d41ec818907be 0xffc17080b3088e 0x120424682210bde)))))) (q (q (q (q (q (w 0x122c23585a7090e 0x1fc0bd80ed01d6 0x83c24485c702fa 0xd8c2f7400182b2) (w 0x4267831d0642 0xf8c0bd850301d2 0x12242d385c707ca 0x12940ac820f07ba)) (q (w 0x109c1ec85a08003 0x15d2000c4610002 0x12242e384d308a2 0x10b2015c4a5041e) (w 0x111c14380f5027a 0x3b41f980eb0032 0x25406380c502f6 0xb8404340198126))) (q (q (w 0x8841f9847f05c6 0x30c2238428805b 0x109c26a402f80be 0xbc05980ca80bf) (w 0xffc1b28019005a 0x254049840d0bde 0x121c234848d0442 0x3b4075817d0b4e)) (q (w 0x83c24485c702f6 0x6da00cc0d502b2 0x1fc0c480f5014e 0x3b41ec805f0032) (w 0x5ec0be850301d6 0x171c2d380010056 0x83c24384890902 0x1184252822102b2)))) (q (q (q (w 0x10e41ec859a8003 0x147a000c001084e 0x6c4000842707b2 0xf8c1f286268003) (w 0xae17285768033 0xc842c183bb0b79 0x11640bd80e907be 0xd8c01583ff096e)) (q (w 0xb60f681eb09be 0x7b422c84510aed 0x12dc0158402805f 0x642d0802d005e) (w 0xf8c00081ed00be 0x623084a507ca 0xffc25b845908a1 0x129429b84c705ca))) (q (q (w 0x11840d180010a82 0xccc01d81068003 0x75423d4019866a 0xae0ed847303ea) (w 0x1722016c2e9062d 0x724028402f833a 0xee01d819280a3 0x9aa02fc2fd0059)) (q (w 0xf342c1407f85fe 0x24e1808244810f 0x16fc1d3801f044d 0xc0414e82330c7e) (w 0x29e18085f2812b 0x67c105843702ed 0x30e1e8856a8167 0x3162ab82010795))))) (q (q (q (q (w 0x12a405983d309c1 0x29c02f85fb0c86 0xc0c14240c7886e 0x3ae0cf84908197) (w 0x3b629c82010a6d 0xc9207ac4390335 0x5cc23d40f7867e 0x4f60c6821d023b)) (q (w 0x6020bbc1cd041d 0x39c19b4125824a 0x38e27c823701c6 0x6060d183d90931) (w 0x4841ad83c504f1 0x185a073c0e701c2 0x3400380110302 0x109407341218a1e))) (q (q (w 0x141c09083c5069e 0x486181817e81cf 0x38c0bfc2cf0905 0x3400380110682) (w 0x3607383cf09fa 0x7ba008c2ef0b29 0xa5406640e78102 0xd4a066c2cb0296)) (q (w 0x67c105414b8876 0x62621f861c8303 0x66e27a82cf09f1 0xfe20e4c42f0c65) (w 0xcfc2eb83350c4e 0x9cc18b41d5878a 0x89c11282c883b7 0xb7c1ff41ed801a)))) (q (q (q (w 0x7d61a3857a83df 0x9740f6817f0aad 0x5fe006826304ae 0x12a41a783c508c9) (w 0x98c114839502fe 0x3412b825d0446 0x314242417f87f6 0x95c12e81ed02fe)) (q (w 0xb20bfc00d04c6 0x23c24b402d8846 0x240bf420b8116 0x12ec00982218aca) (w 0x12c42754227854a 0x35c10a42298802 0xaac1cd424582ae 0x5640bb42618546))) (q (q (w 0x107c0b9812882ef 0xa4c14b82ca82e7 0x2ec0dd80be84d7 0x3be0cf80ee8177) (w 0xc4a0ddc2fd0cad 0x3da139c2a10872 0x7207bc3c5063a 0x944120401d863a)) (q (w 0x192a128c0030092 0x10ac289427981ae 0xa1e1b88500850b 0xa2624e82330011) (w 0x187c21383d50a5d 0x96417780568547 0x14a4230860480af 0x14b2151c61f0546))))))) (q (q (q (q (q (q (w 0x7c00a42df8c42 0x47608e8218802b 0x182a03cc07b00f1 0xa7a03dc34d054e) (w 0x149a0b0c16103b2 0xf1c07c41d9859e 0xf3429740f9853a 0xa7e2d4840e8433)) (q (w 0x14a2145c28f0516 0x10d40b0428f879e 0xa9e1df82cc82c3 0xc741a08149066d) (w 0xb861c68391046e 0x1842171c0450491 0xc3428542fb8092 0x8fc1644325870a))) (q (q (w 0x63e0ba818e847f 0x174a164c3f50829 0xfbc20c8409029a 0x140468056829b) (w 0x15e0d8851c800b 0x45419b824301ed 0x23618e834f0226 0x4560dc812d0281)) (q (w 0x412043c2bb010d 0x5fc24941058476 0x5fe06a84ea8283 0x5c42ef84750305) (w 0x14940ec852a8307 0x15cc100857e8373 0x5041a2824c83b3 0x37a199c2250446)))) (q (q (q (w 0xcfc00e40df8866 0xd4e0dd83e6803b 0x1792043c3e1010d 0xbfc01641a7834e) (w 0xbe0fc802e805b 0xa2a03fc3f500fd 0xa9407c428b861a 0xa7e186829e81f3)) (q (w 0xaa0eac31d03a9 0x3940c1402b887e 0x1b40a1806681cb 0xabc142418380e6) (w 0x2ec09980be850b 0x4ec05d40238046 0xfd40ee41338152 0xb54231413b8856))) (q (q (w 0xb5621f81dd8312 0x8121adc25505e9 0x4fc19a4205801a 0x16d209fc3b507ee) (w 0xc5a1c6c31d0682 0x17fa1c8c3030846 0x15b20edc30503b6 0xc6a1cbc5790402)) (q (w 0x12821ccc43105e2 0xe64152839b851a 0xe5c218805f05e2 0xed615283128733) (w 0x16241f783cd0b19 0x17c1cd82f30732 0x162202fc39705e2 0x108c2c68399079a))))) (q (q (q (q (w 0x159c28e405f80be 0xbce13e807285e3 0xc4202bc05705e1 0x6ec27142f186b6) (w 0x109c1eb85a086b7 0xd6e1ad85810c3e 0x27c24d808b06cd 0x6ae16f81ab0146)) (q (w 0x93c044823b0909 0x8a16fc639013a 0x90c11a80f70946 0x11404d848503ea) (w 0xc74000802505be 0x15c08583c50c2e 0x61c0bc835b087a 0x8e30f854d069e))) (q (q (w 0x8e01183dd0b15 0x6ac011832f0a81 0x9600882888047 0x15e01182cf0b39) (w 0x90207bc1e10bb1 0x15c2ba41ab868a 0x23c04584fa80af 0xae430a417182e2)) (q (w 0x3e42f4801483eb 0x8f418082ca802b 0xa8c10c852a81f3 0x6e615181b88433) (w 0xc11b83410029 0xb34198841c802b 0x5600a81b8846b 0x6e400a84e70a69)))) (q (q (q (w 0x560dc82190606 0x12b409b84e501e1 0x4de1a6836b0456 0x9630681bb0049) (w 0xa8c2958015051d 0x6e612f82c8802b 0x55210cc1a50219 0x794062415582c2)) (q (w 0xea20b0c5fb005a 0xe14150841b022a 0xba41768557060e 0x13e40fe83690c12) (w 0x86400a411587de 0xba4176855683cb 0xbfc183855683fb 0xecc0cc80e48433))) (q (q (w 0x8f611f814081cb 0x159202bc0570b01 0x6e211fc3750be6 0xd42aa42418616) (w 0xd6157841700e2 0x2e411b82e30281 0x274022814080e3 0xc2c32b42438c72)) (q (w 0xa941208564851f 0xb6a151c1c9085e 0xb6a164c63d03a6 0xb3631e81d305ca) (w 0xa8c16dc3cd0b35 0x15c2119c2370466 0x8ce119857d059e 0x15c416785e70af9)))))) (q (q (q (q (q (w 0x724152823e8547 0xb3c2be82db085e 0x16642b882330546 0xae42e841c9875a) (w 0x126c0a081750172 0x5ca119c55d0ace 0xef4159819101ee 0x47608e818c81ef)) (q (w 0x6461a28237003d 0xabc04a83930755 0x97c17a8092847f 0x4e41d4839304aa) (w 0x2cc1de81f9042e 0x10fc09e82af087e 0xee40c641398922 0x47209ec1fb0bd6))) (q (q (w 0x64409e80070272 0x8fa08ec43f055e 0x7cc0fc847b069a 0x1c21f813d023a) (w 0x1e0cf82af0322 0x4761e883cf0af1 0x58a09cc165050d 0xc02485550356)) (q (w 0xe003822d04aa 0x2418c829108b9 0xc157843f05aa 0xbd423140038392) (w 0x10fc05980eb03ba 0x133416784ca800f 0x1e0cd800681d7 0x58e2ab82cf0795)))) (q (q (q (w 0x91a003c0070391 0xa2400780130446 0xabc0c080950376 0x60617e8622812b) (w 0x724003834d0129 0x3841b540078006 0x3861a280e2812b 0xd540af813901ed)) (q (w 0x38e21f80b3033a 0xd141d4813d0725 0x47c0b2828706e2 0x10fc059849101ee) (w 0xdaa07bc255055e 0x10fc1a6813901e2 0x38c07b8195027b 0x25c1c94095812a))) (q (q (w 0xd2401781850272 0x10fc0ce816906aa 0x3f409e402f84aa 0x25421f819b005e) (w 0xe0e48003000e 0xfe42ee83ed020d 0xcfc18e801903aa 0x1e32284270872)) (q (w 0x9d418880790179 0xde412a825904f6 0x47c0f180290152 0x109c2988001000e) (w 0xc741e28439087a 0x13dc3028645067e 0x1c0bc84b4800f 0x1e27b84ab0c0a))))) (q (q (q (q (w 0x1c27b84ab01d9 0x8c4004400787d2 0xa60f882bc8033 0xbe18283530629) (w 0x1e612783a30bb9 0x25600383df0b05 0xe3404680fb00f1 0x7430f86170956)) (q (w 0x61c04a8347046e 0x7b4062401d800e 0xbb4004800f0026 0xf64203801c80f3) (w 0x8bc1284007800e 0x7e1f8801e803b 0x23611d812f0499 0xbac04ac00f0441))) (q (q (w 0x25204bc2ef0946 0xaac18a40958026 0x31617285448153 0x112a071c6270a3d) (w 0x10f41f0820d035a 0x103c14985d281db 0x10bc18c40f7861a 0xb8414b856881f7)) (q (w 0xb3c28b40fd828a 0x4e61a28284825f 0x5209ec30104e5 0x169400a415f834a) (w 0x2460bc809082cb 0x52045c08b0029 0x6a400a408f811e 0x6160cc801482d3)))) (q (q (q (w 0x3c20c3c1790365 0x5e40f040f182f2 0x4360868014832b 0x520ccc5330029) (w 0x5e4005419b8382 0x29605280148017 0x52015c02b0029 0x5e42d540f581ea)) (q (w 0x2ee0bc80ba833b 0x4ca0d2c1a70029 0x5e409b413382f2 0x5c60b88014826f) (w 0x5206fc0df0029 0x39400a41798416 0x3961568072802b 0x69e2b980070ad9))) (q (q (w 0x27c051804502f1 0x5ca0d5c15f0353 0x87410d812d032a 0xc6c04b85fb03f6) (w 0x8640fb842f054a 0x5ce0d584f9060e 0x7f417a807f03ed 0xc6414e82a5012e)) (q (w 0x1fe21781730b62 0x28c0448045092d 0x21a0b9c5b3013e 0x13e40aa407f80fe) (w 0x554166805682ab 0x15ac03f817301d6 0xac06f82f082ab 0x118c0ee8155021a))))))))) (q (q (q (q (q (q (q (q (w 0x5cc03f8189087e 0x67c138402b89f2 0x1f40be402b8056 0x37e22a84ea80ff) (w 0x6e2086c29d044d 0xc6430e810d078e 0x13cc18d41558606 0x29e05381d70c06)) (q (w 0x1c20b9c2e50ae5 0xffa038c2370cb2 0x6140b2418983a2 0xba4176828882cb) (w 0x5600a82c68357 0xa320d6c1d30bf1 0x6ce12a825f05ea 0x6e6300832d0635))) (q (q (w 0x187c21383d50b05 0x15fc0e0c0070af2 0x52e0d7814a8393 0x15fa0d7c02b0a8d) (w 0x15f42a381af0296 0x3ee25980fa8297 0xc4a0d7c42b0c61 0xb940c441d1821a)) (q (w 0x75618183b48313 0x13a20ebc3030c45 0x7540eb82410126 0xf3c28d40938656) (w 0x147c049842703ab 0x193428d409387aa 0x147c0498517059e 0x146a049c51507aa)))) (q (q (q (w 0x4be28a8007025e 0x2e41e3801f04cd 0x75e11b83410472 0x24e0498519025e) (w 0x38c00383d50a31 0xb3c28d83c5069e 0xbac27440e38a2a 0x1442049c09305de)) (q (w 0x185c310861f0002 0x75c28c81d501da 0x24a000c0e30a2e 0x38c28b80010b5e) (w 0xa241c2829e8003 0x108c01681d08127 0xba403c40e38606 0x3b6176836c80f3))) (q (q (w 0x4be2c182010aed 0x586063843702c1 0xf640b080c7025d 0x12a400384a0825f) (w 0x74617e84a882c3 0x75629b82cf0a71 0x75e1f784230809 0x6a60d481850a71)) (q (w 0x15fc2198115010d 0x340f241158382 0x7060af819b0282 0x158c0e083cd091d) (w 0x2940af81a50336 0x2940af855c814b 0xccc0708140814b 0x10e021800081c3))))) (q (q (q (q (w 0x20afc2ef09fd 0x464000419b86a2 0xb0c05c80e08233 0x130416784bc81c3) (w 0x6142ae41a5897e 0x5e416784a88383 0x9740f6826301ea 0x22c0cc82570282)) (q (w 0x70404f800d011e 0x10cc07640f5830a 0x5e6006822281db 0x862086c2af0219) (w 0x1c20941998606 0x77618685688383 0x14d20b8c18502e1 0x29400a41e1801a))) (q (q (w 0x74e0e982c0802b 0x20d8c1b10001 0x5ac00041e38686 0x45e08b800082d7) (w 0x2025c04b0001 0x11c000404f809e 0x6860d08000808f 0x2080c1010001)) (q (w 0x44c00040ff81fe 0x5a60b480008227 0x41a000c11b0001 0x42c08441078216) (w 0x3c608580f08213 0x5b208dc10b02dd 0x42c0c3416d8216 0x5061a681408217)))) (q (q (q (w 0xfaa0b7c10d048d 0x5ba0c3c3c50362 0x504131822502f2 0x5be027824c8283) (w 0x63c0a0c00d0281 0x4620bcc1a1008e 0x8d208cc1a1009e 0xd841d083c30772)) (q (w 0x107419882ca831f 0x3960b580e48363 0x5ae00383ad0a91 0x1ba0e8c30103a1) (w 0x502018c0730062 0x2240a041e58086 0x99424d80ef03e7 0xcc0f940ef833e))) (q (q (w 0x126c019c0a3013e 0x7ae0f585b683e7 0x7920c3c19b030d 0x3fc2e64047808e) (w 0x28a0cdc1a10b72 0x42c04741e58342 0x502047c09d0146 0xae401e82fb0c6e)) (q (w 0x3c0098140807b 0x1e421040098012 0x5c400a400f864a 0x3dc145803c8027) (w 0xc0c09080790532 0x5600680e30356 0x12b401ec2390281 0xcf41d240e383ea)))))) (q (q (q (q (q (w 0x4c6098813e81ef 0x1804301815f0011 0x17e02f84ce827f 0x7920afc3d30a6d) (w 0x15a0b8c1f5008e 0x1e42054115822a 0x6ae215832506de 0x2409481bd0b2d)) (q (w 0xc9407681ab070e 0x58a065c0cb0242 0x10ac0d7841907ea 0x4a61ac854081db) (w 0x520a6c0790299 0x4342f140158846 0xf4c1e7853a8357 0x4320dec171035f))) (q (q (w 0x13c0f241f78376 0x6f60de811c83cb 0x3418180130c19 0xbac04980088027) (w 0x10ac311800d05de 0xb3c01540938606 0x5bc11780e08057 0x40411b81e3009e)) (q (w 0x8140c54101871a 0x68408c80010256 0x9c407f81e3009e 0x600681bd0b1e) (w 0x532027c2a90011 0x113207fc3030846 0x46608f82070a1a 0x63420e838f054d)))) (q (q (q (w 0x52408441198232 0xee01d841d0326 0xd7c2c581cb00bd 0xec2a481e702ee) (w 0xb1c1db83bf0bd6 0x42202fc3030c1a 0x542a04109828e 0x5261df803a828f)) (q (w 0xa2426782090009 0xadc24483570076 0x162c0a083b7077e 0x16fc163805f0c1a) (w 0xc0c29d81f5002a 0xf4c000800d079e 0x541e78586802b 0x7ec0c74015823a))) (q (q (w 0x476217815480bf 0x520a6c1b10325 0xdcc0eb41558b1e 0x1e401681630792) (w 0x1540c1402d8712 0x5020b1c04d0332 0x8ac11781990156 0x4cc1908323075e)) (q (w 0x3ac03e80e9012e 0x734228817d02f6 0xd04315854700ae 0xb3c015802d063a) (w 0x18920b7c01502aa 0x3ac16e82b102c6 0x9140d683ff034a 0x171c22c8489096e))))) (q (q (q (q (w 0x15c0e683e102de 0xd0431580c10a8e 0xb3c015802d063a 0x41400a81550002) (w 0xae00a831d0682 0x1dc127801d0281 0x19423c82b1009a 0xd04081862b020a)) (q (w 0xc2410480cf01a2 0xb3c18e802b09b2 0xf84162801502aa 0x4c0a3401582aa) (w 0x12540bf84c6803b 0x5400981ae8057 0xf1c0ee8008805b 0xb40f080c1000a))) (q (q (w 0x169c0c4402d8606 0xfec263802b0912 0x294298801d005a 0x7600a80010026) (w 0x172c2338049011d 0x341f0801d09ae 0x4c0fa80a50002 0x50c0b6401d802a)) (q (w 0x761e9801c8057 0x1b2012c3030049 0xedc01d402b8056 0xb618186150c1a) (w 0x784129822d0129 0xee11b81dd00e2 0x14f2024c0150025 0x7600e804907a6)))) (q (q (q (w 0x7416780150351 0x524165401587a6 0x17c08c401d858e 0xf0c1dc819f03f6) (w 0x48413580fe8093 0x79c0a6802c80af 0xefc02b857502ee 0xb1c2a283b70766)) (q (w 0x15c400680130092 0x64193402d8606 0xd8c07480f90a6a 0xf3c1fe817b0ada) (w 0x171c2d38575039a 0xecc1dd848900ae 0x4c163802d051e 0x400a8537001a))) (q (q (w 0x1242a2402d8606 0x3429b8303005a 0xe2c083402d802a 0xe341a0831d011a) (w 0xb2024c22b028a 0xdc084402d87a6 0xde068814f0782 0x5600a802d0185)) (q (w 0xb1a016c0f30325 0x10ac1818419076e 0x17e0f38057802a 0x106c11583830ab1) (w 0xd34157842b01da 0x4ac0784065802a 0x1940cc836b00f6 0x79c00084ad02ca))))))) (q (q (q (q (q (q (w 0x19600a842b059e 0x96c09c83450261 0x1c6157842b0706 0xb3c02f80650a71) (w 0x1f405d405f87a6 0x1ee26e854080cb 0x1ec13c81970985 0x1ee10781c30196)) (q (w 0x1144007809309a5 0x15c03d84890b8e 0x402f8015001a 0x3c0098128801f) (w 0x541678115002a 0x171c2d384ee801f 0x15e0e6820f0912 0xc0c009855b035d))) (q (q (w 0x17c0078057002a 0x4c07a81d48027 0x3e02f800f00ae 0x3a009c0e30029) (w 0x4c0a5400f87a6 0xb3c00a8395001e 0x36c1798198801f 0xb3c0a8804d08c6)) (q (w 0x4c0d282b50856 0x3c000815707c2 0x38c0a54001802a 0xb3c00a83950002) (w 0x3e07b80088003 0x4e00083cf0ad9 0xabc1a2839f00e1 0x10ac00680130706)))) (q (q (q (w 0x6000815f002a 0xe0c215813b001d 0x4e02a80e4801f 0x60200ac1a303e5) (w 0x10e418d804f0872 0x734014404f827a 0x15e21380dc8053 0x17e0d383d50aee)) (q (w 0x14ea038c26f05cd 0x5400383d507b2 0x2361ee854280f7 0x5403d80570b1a) (w 0x13a03dc00705ba 0x704011404f85ba 0x56417281cb05ae 0xf542c384cf043e))) (q (q (w 0x232027c007009e 0x1634172802305b2 0x15c003804f09aa 0x1ec02f818705ba) (w 0x4d41d8404f85ba 0xc5202bc1590676 0x74202fc30503ee 0x10cc0dc83170552)) (q (w 0x19c08f80ba80f7 0x197c018806f0136 0x194014406780aa 0xa6106815102ce) (w 0xa4018806708d9 0x167426d820d00aa 0xdec0a285888053 0x35c0ab84b907aa))))) (q (q (q (q (w 0xaa40f880290982 0xc0418181d10b3e 0x1ec02f84db05ee 0x1961ec853e8053) (w 0xa8415486570951 0xa60148067862a 0x5e2009c04b0025 0x27c29f80430226)) (q (w 0x16dc03e83d9013a 0x7c400984c101ae 0x136c18181d10b3e 0x16740148067039a) (w 0x13c16e805f00f6 0x7c415f82bc8027 0x15cc02f859f09b6 0x16640ac830305ba))) (q (q (w 0xc2014c04f0026 0x284091812702da 0x2f405f8077015e 0x17c10680290386) (w 0xbf4238801305ba 0xa602781d100aa 0x60c08b803906b9 0x12c051807300da)) (q (w 0xc0423880550052 0xb7402f81d105fa 0x39c0f44029809e 0x171c15e817b036e) (w 0x8f41db834a8063 0x2641e4807506e6 0xc40e181c5089e 0xb4c1ec80c9088a)))) (q (q (q (w 0xb0c1fd82e70ae6 0x9a405885610b22 0xe0424481d1000a 0xdf42c4846906fe) (w 0x121c06b815d0972 0x7c401484c104f2 0x166416e805f09b6 0xc0c2cf82f70026)) (q (w 0x11040534029809e 0x4c181820d0052 0x6840194029809e 0x1401480650063) (w 0x17c18181d10b3e 0x11c2014c04f05ba 0x15a42c440338cae 0x16b425380570087))) (q (q (w 0x130413c8487091a 0x7c422083fb0066 0x2c42b0820d0822 0x4c2cc805f09b6) (w 0x13c0148317062a 0x34012403385ba 0x13c019859f004b 0x68424d80308067)) (q (w 0xb4417c80708063 0x10c1be83b1073a 0x121c24685ad094e 0x130406b815d0426) (w 0x7c422083fb0c4a 0x15842c8820d0822 0x166402f84db0162 0xc5414d83170026)))))) (q (q (q (q (q (w 0x4e02782dd0052 0x130406b864903d5 0x11c2ce81cd0c4a 0x4c2cf81f50722) (w 0xa401980310a7e 0x13c16e805f09b6 0xa60b9859c8027 0x7c406a81cb0b6d)) (q (w 0x15ca018c30509b6 0x7c42db40338106 0x6ec0e581ab09b6 0xc5415884c08087) (w 0xcc018804301b2 0x13c00984d105ba 0x167c1c880288067 0x13c00984d10066))) (q (q (w 0x2cc29f401385ba 0x4c2a58029025e 0xce21f813e8053 0x3bc29f83dd0b11) (w 0x4c2a5802909a2 0x10c08e80fc8087 0x152c01484d10066 0xf7429840298026)) (q (w 0x31401182d90067 0xeb426483ad02d6 0x8c00a80328047 0x4c01483ad02d6) (w 0x16bc0dd80088027 0x3600682fa802b 0x6d400b826d00a1 0x115c10880b5016e)))) (q (q (q (w 0x11dc0ae81530912 0x43c25781d306ae 0x16740e585910b32 0x170c1db801c802f) (w 0x49200ec30f0412 0x12242e383730032 0xeec26080d9042a 0xb1c0f080a90766)) (q (w 0x5640e58031065a 0x6ec07c80090b32 0x136a00cc5730106 0x110400b80d503b6) (w 0x10442b980830032 0x3e4004820d0026 0x67c11940098376 0x31c166859c8027))) (q (q (w 0x136a00bc5730a96 0x162411b85cb0b46 0x11442e3848907ba 0x134400b81cb0ae6) (w 0x37c06a84da8033 0xf542cf8171003a 0x15cc04185990b12 0x167a00ec0170396)) (q (w 0x8dc0cd80090c1a 0x5c00c853f003a 0x4dc00a400989a2 0x5600480e30012) (w 0x2e410181910ac5 0x2600482af002a 0x167a00ac0a10339 0x24012858907aa))))) (q (q (q (q (w 0xea00bc0fd0013 0xf1c08680170606 0x7c2b140178012 0x5c1a283c70406) (w 0x2600480b9046e 0x14ec00383d90b19 0x150a00bc32f000e 0x5c19783dd07aa)) (q (w 0x2600480178c9a 0x6600481d90b39 0x7602c83770501 0xcd419b823b0651) (w 0xd0418e862b08fa 0x14fc004827e803f 0x52012c1e50047 0x15fa00ac10b0aba))) (q (q (w 0x15ca014c0090576 0x152c06c8031895e 0x16640ad802903be 0x34c0184033804a) (w 0x16640ad803309b6 0x4b408d4033804a 0x67c10e821b032a 0xcc2a581fb085e)) (q (w 0x24260802303b2 0x8e2688029004a 0x189416e82c90ae5 0x6fc2ce84d10612) (w 0x922019c0290046 0x9dc0c1806d0072 0x7fc07d81b304fa 0xe602682b1085e)))) (q (q (q (w 0x152c0ac80d50061 0x6fc01984db0072 0xa401284d10046 0x5401240238b32) (w 0x34400f8036802b 0xc240ef80150412 0x560118029004a 0x10bc2d885f3012d)) (q (w 0xa9417781fe803f 0x1fa00fc01f0966 0x73412284890b8e 0x942a580190982) (w 0x8c00f801509b6 0xc7c04e80318052 0x43414e83f50156 0x8c0088029062a))) (q (q (w 0x14c020806a8023 0x110c22d83f300ba 0x2141b2846f08fe 0x43c0e382830102) (w 0xb7404b80df0452 0x117c06b815b0162 0x12242d381ef091a 0x442019c1cd048a)) (q (w 0xfc0ba8339005a 0x4cc04e82430646 0x7410280f10062 0x12cc15280050456) (w 0x14fc23580330022 0x136c12283df0916 0x1584260815b002a 0x734004857f0b22)))))))) (q (q (q (q (w 0x6fc00f854b0ae6 0x8c00c85990052 0x18402d4005804a 0xac404b809d0142) (w 0xac0394011809a 0x12cc02a822b003a 0xac402680110c4a 0x94011801f000a)) (q (w 0xd422940058052 0x1874183834d001e 0x118c25982770856 0x1421580090c3a) (w 0x240e440058052 0xcbc002800707b6 0x42a14005800a 0x2600084de800f))) (q (q (w 0x1352007c0010b05 0x79416240118002 0x112200ac00507c2 0x5408080050002) (w 0x661e68004802b 0x7631c80890079 0x18e40f680b90891 0x1404e8001008a)) (q (w 0x1154122401d803a 0x14242bb4015802a 0x112200fc0050002 0x1340c1802101c2) (w 0x40dd82610b5e 0x131423c800b000a 0x440e5801f002a 0x1400080190012)))) (q (q (q (w 0x3404e4009803a 0x3618282c7074e 0x3440c9829508f9 0x461d380cd015a) (w 0x1e00283d3000d 0x11041ca83cf0495 0x16c2ff806300f2 0x9c034802f04c2)) (q (w 0x2c04880110036 0xb1c00681bb077e 0xc1400c8007074e 0xf8400e80090b96) (w 0x153a003c0050002 0x140008007079a 0x2600081ce800f 0xe54009400b800a))) (q (q (w 0x2c00380050006 0x1400080868007 0xe0b480018006 0x12411b825302c1) (w 0x22a002c58903ba 0x40c240078002 0x504003809e8003 0xc003c55d0936)) (q (w 0x2e007857e8007 0x242cf83dd0009 0xf64005800307b2 0x14fa001c01707be) (w 0xe00180170012 0x18001000d 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h75 h76 h80 h100 h106 h112 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610518 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1589,(R (R Z3182 u61 61) u64 64),(R (R u1 Z18 1) u5 5)⟩,⟨Z469,Z1957,Z3572,Z469⟩,⟨Z972,(R u112 Z2413 112),Z4009,Z972⟩,⟨(R (R Z1314 u28 28) u58 58),Z2815,Z4131,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z66 65),Z1659,Z3292,(R u65 Z66 65)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R u112 Z2045 112),Z3756,(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨(R u85 Z1061 85),(R u114 Z2589 114),Z4034,(R u85 Z1061 85)⟩,⟨(R u76 Z1428 76),(R Z2885 u64 64),Z4167,(R u76 Z1428 76)⟩⟩,⟨⟨Z147,Z1817,Z3312,Z147⟩,⟨Z724,(R (R Z2142 u41 41) u58 58),Z3915,Z724⟩,⟨(R u85 Z1157 85),(R u114 (R u100 Z2676 100) 114),Z4063,(R u85 Z1157 85)⟩,⟨(R u85 Z1493 85),(R (R u121 Z2945 121) u123 123),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z333,(R u101 Z1896 101),Z3412,Z333⟩,⟨(R u85 (R u65 Z862 65) 85),Z2339,Z3981,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1217,(R u101 (R u85 Z2746 85) 101),Z4097,Z1217⟩,⟨Z1541,Z3052,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1598,Z3207,(R u65 Z23 65)⟩,⟨(R u76 Z486 76),Z1983,Z3615,(R u76 Z486 76)⟩,⟨Z985,(R u112 Z2418 112),Z4013,Z985⟩,⟨(R (R Z1362 u25 25) u28 28),Z2849,Z4151,(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1704 65) 101),Z3297,(R u65 Z71 65)⟩,⟨Z648,(R u112 Z2051 112),Z3830,Z648⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u114 Z2593 114),Z4043,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u76 Z1434 76),Z2909,(R u76 Z1434 76),(R u76 Z1434 76)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R u100 Z1866 100) u108 108),Z3321,(R u100 (R u76 Z182 76) 100)⟩,⟨Z747,(R (R (R Z2220 u75 75) u108 108) u123 123),Z3946,Z747⟩,⟨(R u85 Z1168 85),(R u100 Z2683 100),Z4072,(R u85 Z1168 85)⟩,⟨Z1511,(R u121 (R u114 Z2977 114) 121),Z1511,Z1511⟩⟩,⟨⟨Z353,Z1905,Z3460,Z353⟩,⟨Z883,(R u112 Z2358 112),Z3985,Z883⟩,⟨Z1226,(R u114 Z2790 114),Z4102,Z1226⟩,⟨Z1557,(R (R Z3101 u108 108) u123 123),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1629 u28 28) u64 64),Z3211,(R u65 Z31 65)⟩,⟨(R Z510 u106 106),(R u101 Z1995 101),Z3665,(R Z510 u106 106)⟩,⟨(R Z1014 u28 28),Z2434,Z4019,(R Z1014 u28 28)⟩,⟨(R (R Z1392 u75 75) u123 123),Z2856,Z4156,(R (R Z1392 u75 75) u123 123)⟩⟩,⟨⟨(R u65 Z115 65),(R u114 Z1757 114),(R u112 Z3302 112),(R u65 Z115 65)⟩,⟨Z671,(R u112 (R u100 Z2055 100) 112),Z3874,Z671⟩,⟨(R u85 Z1106 85),Z2639,Z4050,(R u85 Z1106 85)⟩,⟨(R u76 Z1440 76),(R u121 Z2932 121),(R u76 Z1440 76),(R u76 Z1440 76)⟩⟩,⟨⟨(R Z270 u5 5),(R (R u100 Z1870 100) u108 108),Z3327,(R Z270 u5 5)⟩,⟨(R (R Z775 u75 75) u80 80),(R u37 Z2278 37),Z3958,(R (R Z775 u75 75) u80 80)⟩,⟨Z1182,(R u114 Z2688 114),(R Z4081 u106 106),Z1182⟩,⟨Z1516,(R u59 (R u57 Z3002 57) 59),Z1516,Z1516⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1932 101),Z3521,(R Z404 u80 80)⟩,⟨Z930,(R u112 Z2371 112),Z3991,Z930⟩,⟨(R u121 Z1265 121),Z2795,(R Z4120 u106 106),(R u121 Z1265 121)⟩,⟨Z1563,(R u121 Z3137 121),Z1563,Z1563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1654,(R Z3260 u123 123),(R u1 Z43 1)⟩,⟨(R Z536 u12 12),(R u101 Z2000 101),Z3680,(R Z536 u12 12)⟩,⟨Z1039,(R u112 (R (R Z2486 u80 80) u108 108) 112),Z4027,Z1039⟩,⟨(R u76 Z1423 76),Z2871,Z4162,(R u76 Z1423 76)⟩⟩,⟨⟨(R u65 Z127 65),(R u100 Z1800 100),(R u112 Z3307 112),(R u65 Z127 65)⟩,⟨Z715,(R u121 Z2106 121),Z3880,Z715⟩,⟨(R u85 Z1111 85),Z2647,Z4055,(R u85 Z1111 85)⟩,⟨(R u85 Z1475 85),(R u121 Z2941 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z293,(R u101 Z1891 101),Z3339,Z293⟩,⟨Z791,(R u101 Z2320 101),Z3971,Z791⟩,⟨Z1200,(R u37 (R u21 Z2716 21) 37),Z4089,Z1200⟩,⟨Z1530,(R u59 (R u57 Z3012 57) 59),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1937 101),Z3566,(R u65 Z449 65)⟩,⟨Z967,Z2402,Z3998,Z967⟩,⟨Z1288,Z2803,Z4126,Z1288⟩,⟨Z1584,Z3155,Z1584,Z1584⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1591,(R (R Z3184 u58 58) u64 64),(R u65 Z19 65)⟩,⟨Z478,Z1958,Z3589,Z478⟩,⟨Z980,(R u112 Z2414 112),Z4010,Z980⟩,⟨Z1337,Z2837,Z4132,Z1337⟩⟩,⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1692 65) 101),(R u112 Z3293 112),(R u65 Z67 65)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R u112 Z2046 112),Z3763,(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108)⟩,⟨(R u85 Z1062 85),(R u114 Z2590 114),Z4037,(R u85 Z1062 85)⟩,⟨(R u76 Z1430 76),Z2893,(R u76 Z1430 76),(R u76 Z1430 76)⟩⟩,⟨⟨(R u76 Z175 76),(R u100 Z1848 100),Z3317,(R u76 Z175 76)⟩,⟨Z735,Z2170,Z3916,Z735⟩,⟨(R u85 Z1158 85),(R u114 Z2677 114),Z4064,(R u85 Z1158 85)⟩,⟨Z1500,(R u121 Z2973 121),Z1500,Z1500⟩⟩,⟨⟨Z335,(R u101 Z1898 101),Z3424,Z335⟩,⟨(R u85 (R u65 Z868 65) 85),Z2346,Z3982,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1219,Z2753,Z4098,Z1219⟩,⟨Z1548,Z3091,Z1548,Z1548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1603,Z3208,(R u65 Z25 65)⟩,⟨(R u76 Z488 76),(R u101 Z1985 101),Z3616,(R u76 Z488 76)⟩,⟨Z989,Z2420,Z4014,Z989⟩,⟨(R Z1389 u123 123),Z2850,Z4152,(R Z1389 u123 123)⟩⟩,⟨⟨(R u1 Z90 1),(R u114 (R u100 Z1750 100) 114),(R u112 Z3298 112),(R u1 Z90 1)⟩,⟨Z651,(R u112 Z2052 112),Z3861,Z651⟩,⟨(R u85 Z1103 85),Z2594,Z4047,(R u85 Z1103 85)⟩,⟨(R u76 Z1436 76),Z2910,(R u76 Z1436 76),(R u76 Z1436 76)⟩⟩,⟨⟨(R u76 Z184 76),(R u100 Z1867 100),Z3322,(R u76 Z184 76)⟩,⟨Z748,(R (R (R Z2221 u75 75) u108 108) u123 123),(R Z3950 u106 106),Z748⟩,⟨(R u85 Z1169 85),(R u114 Z2684 114),Z4076,(R u85 Z1169 85)⟩,⟨Z1512,(R u121 (R u114 Z2981 114) 121),Z1512,Z1512⟩⟩,⟨⟨Z374,(R u37 Z1907 37),Z3510,Z374⟩,⟨Z894,(R u112 Z2359 112),Z3986,Z894⟩,⟨Z1227,(R u114 Z2791 114),(R Z4114 u106 106),Z1227⟩,⟨Z1559,(R (R Z3102 u108 108) u123 123),Z1559,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1631 u28 28) u64 64),(R (R Z3235 u61 61) u64 64),(R u65 Z32 65)⟩,⟨Z524,(R u101 Z1996 101),Z3666,Z524⟩,⟨Z1023,(R u112 (R Z2482 u108 108) 112),Z4021,Z1023⟩,⟨(R (R Z1393 u75 75) u123 123),Z2858,Z4157,(R (R Z1393 u75 75) u123 123)⟩⟩,⟨⟨(R u65 Z117 65),(R u100 Z1796 100),(R u112 Z3304 112),(R u65 Z117 65)⟩,⟨Z678,(R u100 Z2056 100),Z3875,Z678⟩,⟨(R u85 Z1107 85),(R Z2641 u123 123),Z4051,(R u85 Z1107 85)⟩,⟨Z1442,(R u121 Z2933 121),Z1442,Z1442⟩⟩,⟨⟨(R Z272 u5 5),(R u37 (R Z1888 u5 5) 37),Z3328,(R Z272 u5 5)⟩,⟨Z779,(R u37 Z2285 37),Z3959,Z779⟩,⟨Z1191,(R u100 Z2690 100),(R Z4082 u106 106),Z1191⟩,⟨Z1519,(R u59 (R u57 Z3003 57) 59),Z1519,Z1519⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1933 101),Z3524,(R Z405 u80 80)⟩,⟨Z936,Z2375,(R Z3995 u106 106),Z936⟩,⟨(R u121 Z1274 121),(R u114 Z2796 114),(R Z4121 u106 106),(R u121 Z1274 121)⟩,⟨Z1580,(R u121 Z3138 121),Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1655 u80 80),(R Z3262 u123 123),(R u65 Z63 65)⟩,⟨(R u76 Z605 76),Z2011,Z3713,(R u76 Z605 76)⟩,⟨Z1040,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z4031,Z1040⟩,⟨Z1424,(R Z2881 u64 64),Z4164,Z1424⟩⟩,⟨⟨(R u65 Z130 65),(R u100 Z1801 100),Z3308,(R u65 Z130 65)⟩,⟨(R Z719 u80 80),(R u121 Z2109 121),Z3881,(R Z719 u80 80)⟩,⟨(R u85 Z1112 85),Z2654,Z4058,(R u85 Z1112 85)⟩,⟨(R u85 Z1481 85),(R u121 Z2942 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1892 101),Z3372,(R Z298 u69 69)⟩,⟨Z830,Z2325,Z3978,Z830⟩,⟨Z1201,(R u101 (R u85 Z2736 85) 101),Z4090,Z1201⟩,⟨Z1537,(R u59 (R u57 Z3013 57) 59),Z1537,Z1537⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1939 101),Z3568,(R u65 Z450 65)⟩,⟨Z969,(R Z2405 u48 48),Z4003,Z969⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z2806,Z4128,(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1586,Z3158,Z1586,Z1586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1592,Z3205,(R u65 Z21 65)⟩,⟨Z479,(R u37 Z1960 37),Z3591,Z479⟩,⟨Z982,(R u112 Z2415 112),Z4011,Z982⟩,⟨Z1338,Z2840,Z4149,Z1338⟩⟩,⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1698 65) 101),Z3295,(R u65 Z69 65)⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u112 (R u100 Z2048 100) 112),Z3823,(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u85 Z1064 85),(R u114 Z2591 114),(R Z4039 u106 106),(R u85 Z1064 85)⟩,⟨(R u76 Z1432 76),Z2906,(R u76 Z1432 76),(R u76 Z1432 76)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u100 Z1860 100),Z3318,(R u100 (R u76 Z176 76) 100)⟩,⟨Z737,(R (R Z2217 u108 108) u123 123),Z3917,Z737⟩,⟨(R u85 Z1166 85),(R u100 Z2679 100),(R Z4068 u106 106),(R u85 Z1166 85)⟩,⟨Z1501,(R u121 (R u114 Z2974 114) 121),Z1501,Z1501⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1901 101),Z3428,(R Z349 u69 69)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2348,Z3983,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1223,Z2767,Z4100,Z1223⟩,⟨Z1551,Z3096,Z1551,Z1551⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1606,Z3209,(R u65 Z26 65)⟩,⟨(R u76 Z496 76),(R u101 Z1986 101),Z3617,(R u76 Z496 76)⟩,⟨(R Z1010 u28 28),Z2425,Z4015,(R Z1010 u28 28)⟩,⟨(R (R Z1390 u75 75) u123 123),Z2853,Z4153,(R (R Z1390 u75 75) u123 123)⟩⟩,⟨⟨(R u1 Z99 1),(R u100 Z1751 100),Z3299,(R u1 Z99 1)⟩,⟨(R Z669 u69 69),Z2053,Z3866,(R Z669 u69 69)⟩,⟨(R u85 Z1104 85),Z2630,Z4048,(R u85 Z1104 85)⟩,⟨(R u76 Z1437 76),Z2911,(R u76 Z1437 76),(R u76 Z1437 76)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R u100 Z1868 100) u108 108),Z3325,(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z772 u75 75) u80 80),(R (R Z2222 u75 75) u123 123),Z3951,(R (R Z772 u75 75) u80 80)⟩,⟨(R u85 Z1170 85),(R u114 (R u100 Z2685 100) 114),Z4077,(R u85 Z1170 85)⟩,⟨Z1513,(R u59 (R u57 Z3000 57) 59),Z1513,Z1513⟩⟩,⟨⟨(R Z401 u80 80),(R u37 Z1912 37),Z3512,(R Z401 u80 80)⟩,⟨Z897,(R u112 Z2369 112),Z3987,Z897⟩,⟨Z1230,Z2793,(R Z4117 u106 106),Z1230⟩,⟨Z1560,(R (R Z3103 u108 108) u123 123),Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1632 u28 28) u64 64),(R Z3258 u123 123),(R (R u65 Z34 65) u69 69)⟩,⟨Z529,(R u101 Z1997 101),Z3668,Z529⟩,⟨Z1029,(R u112 (R (R Z2483 u80 80) u108 108) 112),(R Z4023 u106 106),Z1029⟩,⟨Z1421,Z2859,Z4158,Z1421⟩⟩,⟨⟨(R u65 Z118 65),(R u100 Z1797 100),Z3305,(R u65 Z118 65)⟩,⟨Z694,(R u112 Z2057 112),Z3876,Z694⟩,⟨(R u85 Z1108 85),(R Z2642 u123 123),Z4052,(R u85 Z1108 85)⟩,⟨(R u21 Z1461 21),(R u121 Z2939 121),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z288,(R u101 Z1889 101),Z3331,Z288⟩,⟨Z780,(R u101 Z2304 101),Z3960,Z780⟩,⟨Z1197,(R u100 Z2692 100),Z4083,Z1197⟩,⟨Z1527,(R u59 (R u57 Z3010 57) 59),Z1527,Z1527⟩⟩,⟨⟨Z406,(R u101 Z1934 101),Z3540,Z406⟩,⟨Z941,(R Z2380 u106 106),(R Z3996 u106 106),Z941⟩,⟨(R u121 Z1277 121),(R u114 Z2797 114),(R Z4122 u106 106),(R u121 Z1277 121)⟩,⟨Z1582,(R u121 Z3143 121),Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1657 u80 80),(R Z3263 u123 123),(R u65 Z64 65)⟩,⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),(R u112 (R u100 Z2042 100) 112),Z3746,(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 (R u114 Z2516 114) 121),Z4032,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1425,(R Z2883 u64 64),Z4165,Z1425⟩⟩,⟨⟨(R Z139 u75 75),Z1808,(R u112 Z3309 112),(R Z139 u75 75)⟩,⟨(R Z721 u80 80),(R Z2112 u106 106),(R Z3907 u106 106),(R Z721 u80 80)⟩,⟨Z1154,(R u114 Z2674 114),Z4061,Z1154⟩,⟨(R u85 Z1487 85),(R u121 Z2943 121),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z308,(R u101 Z1894 101),Z3378,Z308⟩,⟨(R u21 (R u1 Z836 1) 21),Z2329,Z3979,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1202,(R u101 (R u85 Z2742 85) 101),Z4092,Z1202⟩,⟨Z1539,(R u59 (R u57 Z3014 57) 59),Z1539,Z1539⟩⟩,⟨⟨Z459,(R u101 Z1940 101),Z3569,Z459⟩,⟨Z970,(R u112 Z2409 112),Z4004,Z970⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z2811,Z4129,(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1587,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1587,Z1587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1597,Z3206,(R u65 Z22 65)⟩,⟨(R Z481 u12 12),(R u37 Z1972 37),Z3614,(R Z481 u12 12)⟩,⟨Z983,(R u112 Z2416 112),Z4012,Z983⟩,⟨Z1341,Z2841,Z4150,Z1341⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R u65 Z1703 65) 101),(R u112 Z3296 112),(R u65 Z70 65)⟩,⟨Z621,(R u100 Z2049 100),Z3829,Z621⟩,⟨(R u85 Z1066 85),(R u114 Z2592 114),Z4040,(R u85 Z1066 85)⟩,⟨Z1433,Z2908,Z1433,Z1433⟩⟩,⟨⟨(R u76 Z181 76),(R (R u100 Z1865 100) u108 108),Z3319,(R u76 Z181 76)⟩,⟨Z742,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3945,Z742⟩,⟨(R u85 Z1167 85),(R u100 Z2681 100),Z4069,(R u85 Z1167 85)⟩,⟨Z1504,(R u121 Z2976 121),Z1504,Z1504⟩⟩,⟨⟨(R Z352 u69 69),(R u101 (R Z1904 u69 69) 101),Z3456,(R Z352 u69 69)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2353 u48 48),Z3984,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1224,Z2768,Z4101,Z1224⟩,⟨Z1553,(R (R Z3099 u108 108) u123 123),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1628 u28 28) u64 64),Z3210,(R u65 Z27 65)⟩,⟨(R u76 Z499 76),(R u101 Z1987 101),Z3661,(R u76 Z499 76)⟩,⟨(R Z1011 u28 28),Z2427,Z4016,(R Z1011 u28 28)⟩,⟨(R (R Z1391 u75 75) u123 123),Z2855,Z4155,(R (R Z1391 u75 75) u123 123)⟩⟩,⟨⟨(R u1 Z103 1),(R u114 (R u100 Z1754 100) 114),(R u112 Z3300 112),(R u1 Z103 1)⟩,⟨(R Z670 u69 69),(R u112 (R u100 Z2054 100) 112),Z3868,(R Z670 u69 69)⟩,⟨(R u85 Z1105 85),Z2636,Z4049,(R u85 Z1105 85)⟩,⟨(R u76 Z1439 76),(R u121 Z2931 121),(R u76 Z1439 76),(R u76 Z1439 76)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R u100 Z1869 100) u108 108),Z3326,(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R Z773 u75 75) u80 80),(R u44 Z2226 44),Z3954,(R (R Z773 u75 75) u80 80)⟩,⟨(R u85 Z1171 85),(R u114 (R u100 Z2687 100) 114),Z4078,(R u85 Z1171 85)⟩,⟨Z1515,(R u59 (R u57 Z3001 57) 59),Z1515,Z1515⟩⟩,⟨⟨(R Z403 u80 80),(R u37 Z1913 37),Z3519,(R Z403 u80 80)⟩,⟨(R u114 Z924 114),(R u112 Z2370 112),Z3990,(R u114 Z924 114)⟩,⟨Z1231,Z2794,(R Z4119 u106 106),Z1231⟩,⟨Z1562,(R u121 Z3132 121),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1634,(R Z3259 u123 123),(R u1 Z42 1)⟩,⟨(R Z534 u12 12),(R u101 Z1998 101),Z3670,(R Z534 u12 12)⟩,⟨Z1033,(R u112 (R (R Z2484 u80 80) u108 108) 112),Z4024,Z1033⟩,⟨Z1422,Z2860,Z4161,Z1422⟩⟩,⟨⟨(R u65 Z126 65),(R u100 Z1799 100),(R u112 Z3306 112),(R u65 Z126 65)⟩,⟨Z697,(R u121 Z2102 121),Z3879,Z697⟩,⟨(R u85 Z1109 85),(R Z2644 u123 123),(R Z4054 u106 106),(R u85 Z1109 85)⟩,⟨(R (R Z1470 u25 25) u61 61),(R u121 Z2940 121),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨Z291,(R u101 Z1890 101),Z3337,Z291⟩,⟨Z785,(R u101 Z2317 101),Z3965,Z785⟩,⟨Z1199,(R u37 (R u21 Z2710 21) 37),Z4084,Z1199⟩,⟨Z1529,(R u59 (R u57 Z3011 57) 59),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1936 101),Z3564,(R u65 Z437 65)⟩,⟨Z944,Z2382,Z3997,Z944⟩,⟨Z1282,(R u114 Z2798 114),(R Z4123 u106 106),Z1282⟩,⟨Z1583,(R u121 Z3144 121),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1658 u80 80),Z3291,(R u65 Z65 65)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R u100 Z2043 100),Z3752,(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108)⟩,⟨(R u85 Z1060 85),(R u114 Z2588 114),Z4033,(R u85 Z1060 85)⟩,⟨(R u76 Z1426 76),(R Z2884 u64 64),Z4166,(R u76 Z1426 76)⟩⟩,⟨⟨Z141,Z1811,(R u112 Z3310 112),Z141⟩,⟨(R Z723 u80 80),(R u44 Z2130 44),Z3908,(R Z723 u80 80)⟩,⟨(R u85 Z1156 85),(R u114 Z2675 114),Z4062,(R u85 Z1156 85)⟩,⟨(R u85 Z1490 85),(R u121 Z2944 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z320,(R u101 Z1895 101),Z3395,Z320⟩,⟨(R u21 (R u1 Z842 1) 21),Z2335,Z3980,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1213,(R u101 (R u85 Z2745 85) 101),Z4096,Z1213⟩,⟨Z1540,(R u59 (R u57 Z3015 57) 59),Z1540,Z1540⟩⟩,⟨⟨Z465,(R u101 Z1941 101),Z3570,Z465⟩,⟨Z971,(R u112 Z2411 112),Z4006,Z971⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2814,Z4130,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1588,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1588,Z1588⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2610518 ok2610518)
