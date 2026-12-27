import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2514247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (lf 1417261) (lf 5302181903) (lf 16175177901)) (node (node (lf 92919001391241) (lf 138548129792016) (lf 92919001391241) (lf 92919001391241)) (lf 33538661834773) (lf 9003002018649834406084) (lf 1859795)) (node (node (lf 6641530511650192507012) (lf 16643981347) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 69823216705567) (lf 51133398294557) (lf 9445872510601273245884)) (node (node (lf 1286297) (lf 14227955796) (lf 1286297) (lf 1286297)) (lf 8486430125394151096454) (lf 15101321433) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (lf 7449485359) (lf 53331750412305) (lf 110620845065368920025317422)) (node (node (lf 43432789811215) (lf 131951596797976) (lf 43432789811215) (lf 43432789811215)) (lf 8120606761) (lf 118761685926086) (lf 16980549845)) (node (node (lf 10268876937) (lf 11275321384) (lf 10268876937) (lf 10268876937)) (lf 2105533) (lf 139103053766813) (lf 1157563659344281824)) (node (node (lf 95119098552453) (lf 15772418144) (lf 95119098552453) (lf 95119098552453)) (lf 114912455614601) (lf 134156258132164) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (lf 26941055115281) (lf 132505178579145) (lf 13577312604388730732592)) (node (node (lf 945853788618653843) (lf 15771861020) (lf 945853788618653843) (lf 945853788618653843)) (lf 16845889723) (lf 136903762026697) (lf 140754200461528)) (node (node (lf 981886983952629915) (lf 14227767363) (lf 981886983952629915) (lf 981886983952629915)) (lf 11953832472922519257092) (lf 53332690034775) (lf 3178765)) (node (node (lf 15503532199) (lf 16913358972) (lf 15503532199) (lf 15503532199)) (lf 1695939) (lf 130857387704518) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 83572547584016) (lf 22541666230281) (lf 22541666230281)) (lf 11879653521) (lf 14698586323) (lf 1007735)) (node (node (lf 86321931657363) (lf 131951999451166) (lf 86321931657363) (lf 86321931657363)) (lf 16980091067) (lf 6376087579) (lf 14020088513050675347548)) (node (node (lf 34636696838159) (lf 16913031292) (lf 34636696838159) (lf 34636696838159)) (lf 56629748359175) (lf 105785658223678075989245982) (lf 3391773)) (node (lf 96768366002340) (lf 14832771277) (lf 893035) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3506535) (lf 286739) (lf 286739)) (lf 7315365933) (lf 14027448519) (lf 16980484269)) (node (node (lf 7379382255801213173892) (lf 10200834072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 846776247694688404) (lf 9003002017000365523092) (lf 2007157)) (node (node (lf 17044108140563) (lf 11274838056) (lf 17044108140563) (lf 17044108140563)) (lf 12819325087) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 1253521) (lf 138552693194836) (lf 1253521) (lf 1253521)) (lf 40136939708425) (lf 15101305049) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3506545) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 53331750395921) (lf 131407143362735)) (node (node (lf 1187857) (lf 86871887822876) (lf 1187857) (lf 1187857)) (lf 171531867422760) (lf 119311441764553) (lf 16443416757)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (lf 565315) (lf 139103322218701) (lf 3227907)) (node (node (lf 11342749829) (lf 15033417824) (lf 11342749829) (lf 11342749829)) (lf 972891882211819716) (lf 1099008066618687652) (lf 3211591))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (lf 11215841098488869093392) (lf 123709085524113) (lf 141303419347121)) (node (node (lf 46732801122323) (lf 10470015004) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 123709622395033) (lf 8523849851)) (node (node (lf 51131384569883) (lf 15033172035) (lf 51131384569883) (lf 51131384569883)) (lf 14295834821) (lf 69825498701911) (lf 3522833)) (node (node (lf 127005338427527) (lf 138554572243056) (lf 127005338427527) (lf 127005338427527)) (lf 1925339) (lf 1071983720075411622) (lf 3375445))) (node (node (node (lf 79791760605864921497911300) (lf 92368640737296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8855234388183685070992) (lf 14698569875) (lf 1007699)) (node (node (lf 117108525670547) (lf 11274616867) (lf 117108525670547) (lf 117108525670547)) (lf 12685058221) (lf 14832853203) (lf 114852565098911132447113276)) (node (node (lf 10551960982613777399822) (lf 117661166649416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 98531217785703672605851654) (lf 122610245099679) (lf 3227941)) (node (lf 96768365985928) (lf 13758931085) (lf 1941739) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 16040714439) (lf 1957999)) (node (node (lf 42333143965709) (lf 13087473688) (lf 42333143965709) (lf 42333143965709)) (lf 1098981675319459988) (lf 12617996332616565440534) (lf 8389566549)) (node (node (lf 47830433718279) (lf 117659019165736) (lf 47830433718279) (lf 47830433718279)) (lf 12819226783) (lf 51132995575837) (lf 17249050873)) (node (node (lf 303139) (lf 14362173526) (lf 303139) (lf 303139)) (lf 12101532530700077023300) (lf 9445746397716005191888) (lf 3227961))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 62128917192721) (lf 1974385)) (node (node (lf 10035389090457605750792) (lf 10469531676) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 4228341787) (lf 136904298930391) (lf 8523800679)) (node (node (lf 10404369013426366930962) (lf 12080472116) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1614019) (lf 139103053652125) (lf 3326211)) (node (node (lf 810742502202318980) (lf 136354877866086) (lf 810742502202318980) (lf 810742502202318980)) (lf 972891882211819656) (lf 61029808365639) (lf 3424585))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (lf 11879702673) (lf 8855446076609906966672) (lf 1085498367919390896)) (node (node (lf 46730922074117) (lf 10603749406) (lf 46730922074117) (lf 46730922074117)) (lf 33538661785629) (lf 8265118743802991411352) (lf 8523833403)) (node (node (lf 10478164998020038557708) (lf 1925187) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 13758931077) (lf 69825498701855) (lf 3326231)) (node (node (lf 2751782949) (lf 16912466044) (lf 2751782949) (lf 2751782949)) (lf 6241787981) (lf 66527500755017) (lf 3490133))) (node (node (node (lf 92919001325703) (lf 109960827043856) (lf 92919001325703) (lf 92919001325703)) (lf 11289668610479358230546) (lf 12544308438262509879364) (lf 111830139851395718072385586)) (node (node (lf 117108525703317) (lf 13422362659) (lf 117108525703317) (lf 117108525703317)) (lf 16980091053) (lf 14967070875) (lf 141304224653501)) (node (node (lf 10671595673) (lf 15772221512) (lf 10671595673) (lf 10671595673)) (lf 113812943986823) (lf 53332690051153) (lf 3522857)) (node (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 1941613) (lf 3440993)))) (node (node (node (node (lf 106662426886276) (lf 3285391) (lf 106662426886276) (lf 106662426886276)) (lf 8707709976289488437388) (lf 1712209) (lf 69826572574799)) (node (node (lf 774704907479523460) (lf 123155503644696) (lf 774704907479523460) (lf 774704907479523460)) (lf 1458342) (lf 119311441748167) (lf 2040053)) (node (node (lf 1253401) (lf 15771959336) (lf 1253401) (lf 1253401)) (lf 17248542897) (lf 123709890978005) (lf 141303956250849)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 12101532530700077006856) (lf 15906660549) (lf 3178813))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 132505178595529) (lf 13577312605488510992464)) (node (node (lf 82814444134824463330082835) (lf 117658213859356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819341499) (lf 136903762043033) (lf 8121147497)) (node (node (lf 120407060603027) (lf 138550545711156) (lf 120407060603027) (lf 120407060603027)) (lf 1613893) (lf 9298167940976811278492) (lf 3514795)) (node (node (lf 11745435815) (lf 16108052592) (lf 11745435815) (lf 11745435815)) (lf 1695949) (lf 108203214755541699262988326) (lf 3195211))) (node (node (node (lf 40134925950983) (lf 3441023) (lf 40134925950983) (lf 40134925950983)) (lf 132503030833321) (lf 5704933395) (lf 974965)) (node (node (lf 46732801187861) (lf 117658348077086) (lf 46732801187861) (lf 46732801187861)) (lf 11658617006051033448476) (lf 9150593986187708924056) (lf 1135045110511911098)) (node (node (lf 121506572181645) (lf 16107724912) (lf 121506572181645) (lf 121506572181645)) (lf 47834058006599) (lf 52232641437727) (lf 3473689)) (node (lf 92919941079177) (lf 7315497029) (lf 66528037642281) (lf 3424599))) (node (node (node (lf 92918464454789) (lf 126453501706256) (lf 92918464454789) (lf 92918464454789)) (lf 1532083) (lf 102762974726246480931749908) (lf 2007219)) (node (node (lf 99516339626117) (lf 15435874339) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971869) (lf 53332555817045) (lf 9445872513900345131196)) (node (node (lf 15100797081) (lf 13422805064) (lf 15100797081) (lf 15100797081)) (lf 127008023109831) (lf 1585320401457348688) (lf 3260715)) (node (lf 1532079) (lf 7449747535) (lf 13429734148749316948012) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (lf 4094042157) (lf 7449862223) (lf 139104396091565)) (node (node (lf 110512261177481) (lf 9664708624) (lf 110512261177481) (lf 110512261177481)) (lf 4094074901) (lf 8117540287063797563540) (lf 1859763)) (node (node (lf 7822230220957885309074) (lf 16912449571) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 69823216607263) (lf 53332555767885) (lf 14093884496544902529118)) (node (node (lf 15100780697) (lf 15772319828) (lf 15100780697) (lf 15100780697)) (lf 8486466157489704943750) (lf 15101321425) (lf 3309875))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (lf 4228243495) (lf 53331750395977) (lf 132507192058063)) (node (node (lf 9961593105863934074886) (lf 136349643374616) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8120606745) (lf 122060287959238) (lf 16980549813)) (node (node (lf 14563877013) (lf 12080144436) (lf 14563877013) (lf 14563877013)) (lf 2105521) (lf 123709890928845) (lf 3162371)) (node (node (lf 11611218085) (lf 131956428636256) (lf 11611218085) (lf 11611218085)) (lf 119310502125705) (lf 134156258132132) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (lf 62125695672361) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (lf 12550824091) (lf 119311307448473) (lf 16712106200)) (node (node (lf 981886983818403986) (lf 14228676692) (lf 981886983818403986) (lf 981886983818403986)) (lf 117111747322053) (lf 69825498701915) (lf 3326221)) (node (node (lf 127004935774343) (lf 1032299) (lf 127004935774343) (lf 127004935774343)) (lf 1794255) (lf 130857387704486) (lf 3359055))) (node (node (node (lf 40133852274697) (lf 85771570872336) (lf 40133852274697) (lf 40133852274697)) (lf 16174686377) (lf 14295916691) (lf 974931)) (node (node (lf 99516071190675) (lf 136350046027806) (lf 99516071190675) (lf 99516071190675)) (lf 103916399665309) (lf 8255135771) (lf 14020088513050675347516)) (node (node (lf 52231030431767) (lf 1032259) (lf 52231030431767) (lf 52231030431767)) (lf 56630687948871) (lf 123710025195735) (lf 3522845)) (node (lf 792726454291169416) (lf 15906513101) (lf 909419) (lf 3490139)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 14966989007) (lf 15906480301)) (node (node (lf 7379454313395251101828) (lf 92369177608216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1098981675319574692) (lf 9003002018649834291348) (lf 8389599349)) (node (node (lf 47830433718291) (lf 13087604776) (lf 47830433718291) (lf 47830433718291)) (lf 1564847) (lf 53332555702301) (lf 14093884494345342271550)) (node (node (lf 1843353) (lf 14228111444) (lf 1843353) (lf 1843353)) (lf 57729796874311) (lf 15101305041) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 62128917192777) (lf 1080995317913796814)) (node (node (lf 26939175854089) (lf 10469269532) (lf 26939175854089) (lf 26939175854089)) (lf 171531867324440) (lf 136903762043093) (lf 8523817079)) (node (node (lf 17044376608787) (lf 117659824472116) (lf 17044376608787) (lf 17044376608787)) (lf 581699) (lf 139103053717709) (lf 3252619)) (node (node (lf 12148121765) (lf 15435915366) (lf 12148121765) (lf 12148121765)) (lf 7969930299079227113608) (lf 134156257886372) (lf 3227975))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 11216124826914795126824) (lf 132505178546321) (lf 132507057660081)) (node (node (lf 29139004497941) (lf 10603487262) (lf 29139004497941) (lf 29139004497941)) (lf 33539064504349) (lf 136904298930329) (lf 8389615707)) (node (node (lf 10478020865789331144716) (lf 15033983072) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 117111478853765) (lf 53332690001951) (lf 3522835)) (node (node (lf 15503515783) (lf 16107159664) (lf 15503515783) (lf 15503515783)) (lf 1053962173398220994) (lf 66528037642343) (lf 3391829))) (node (node (node (lf 84122371432583) (lf 98965710602256) (lf 84122371432583) (lf 84122371432583)) (lf 1466419) (lf 1744981) (lf 1007667)) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (lf 12685058205) (lf 16846135515) (lf 14020088509751603462204)) (node (node (lf 10551960982613777367054) (lf 123158724870216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 98531217821735768159698950) (lf 122609976598687) (lf 3211559)) (node (lf 368675) (lf 15906611405) (lf 1958123) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 13893165199) (lf 69826572574823)) (node (node (lf 9887797121270329483268) (lf 109961363914776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819259559) (lf 12618104422856248672278) (lf 8389566517)) (node (node (lf 47830836371475) (lf 123156577386536) (lf 47830836371475) (lf 47830836371475)) (lf 1564861) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 319523) (lf 15772336214) (lf 319523) (lf 319523)) (lf 12101424440460528091144) (lf 1859683) (lf 3309881))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 101553901283135817486237712) (lf 62129856946281)) (node (node (lf 7674638247921714299016) (lf 13087506460) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8254906427) (lf 123709622509721) (lf 8523800663)) (node (node (lf 10404369013426501148690) (lf 15772057652) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1630403) (lf 9298167940976811344076) (lf 3350935)) (node (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (lf 972891882211803272) (lf 61029808136231) (lf 3457353))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 16174686383) (lf 1728595) (lf 9445818464107209818288)) (node (node (lf 46732801155093) (lf 13087522846) (lf 46732801155093) (lf 46732801155093)) (lf 68723570810925) (lf 9150593986187843240088) (lf 16980599003)) (node (node (lf 14832345243) (lf 1597547) (lf 14832345243) (lf 14832345243)) (lf 14295801989) (lf 69825364451415) (lf 3375385)) (node (lf 2751782921) (lf 7315529805) (lf 66527500754985) (lf 3539285))) (node (node (node (lf 110511187370119) (lf 116557896908816) (lf 110511187370119) (lf 110511187370119)) (lf 1482931) (lf 12544200348022960848916) (lf 2056437)) (node (node (lf 99516071190661) (lf 14227767331) (lf 99516071190661) (lf 99516071190661)) (lf 16980091037) (lf 16846119067) (lf 141304224522429)) (node (node (lf 1302685) (lf 131954818023496) (lf 1302685) (lf 1302685)) (lf 127008023060679) (lf 1585320401457348688) (lf 3162411)) (node (lf 1433773) (lf 1695823) (lf 68727060930637) (lf 3473761)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 53331750412361) (lf 69826572574767)) (node (node (lf 918820095555379332) (lf 126454038577176) (lf 918820095555379332) (lf 918820095555379332)) (lf 1556646) (lf 122610110881991) (lf 16712114389)) (node (node (lf 1677910037) (lf 131952670539816) (lf 1677910037) (lf 1677910037)) (lf 2105535) (lf 139103322218715) (lf 17249018097)) (node (node (lf 29139809902597) (lf 14362329174) (lf 29139809902597) (lf 29139809902597)) (lf 119310502125765) (lf 15906660517) (lf 3277117))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941189333009) (lf 132506252353743) (lf 13577312605488510992432)) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (lf 12685107379) (lf 123709622493385) (lf 1693419988264583272)) (node (node (lf 102815008776339) (lf 12080627764) (lf 102815008776339) (lf 102815008776339)) (lf 46734412161093) (lf 9298154428528259072156) (lf 3547567)) (node (node (lf 96218610196615) (lf 16643981419) (lf 96218610196615) (lf 96218610196615)) (lf 1679555) (lf 108203214782563847118569510) (lf 3244363))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (lf 11879686289) (lf 6107619411) (lf 1007733)) (node (node (lf 46732801122309) (lf 123155906297886) (lf 46732801122309) (lf 46732801122309)) (lf 11658900734477227884572) (lf 1794139) (lf 2072701)) (node (node (lf 1302559) (lf 16643981379) (lf 1302559) (lf 1302559)) (lf 56630151028807) (lf 69825364418591) (lf 3522841)) (node (lf 97318121824393) (lf 7315628109) (lf 62129453998121) (lf 3473751))) (node (node (node (lf 92919001325701) (lf 15771762704) (lf 92919001325701) (lf 92919001325701)) (lf 1466515) (lf 12544308438262509764628) (lf 2056419)) (node (node (lf 117108525670533) (lf 876579) (lf 117108525670533) (lf 117108525670533)) (lf 139100905906333) (lf 68725987057755) (lf 9445872513900345000124)) (node (node (lf 1302673) (lf 117661971955796) (lf 1302673) (lf 1302673)) (lf 118211393151111) (lf 193520556818512) (lf 3309867)) (node (lf 1925295) (lf 5436465167) (lf 13429788191944845393964) (lf 3228003))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (lf 7315267629) (lf 7449731087) (lf 132507057627309)) (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (lf 93091568025196665124454420) (lf 9003002018649834406036) (lf 1728691)) (node (node (lf 7822230220957683957892) (lf 1032227) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1432179320012783646) (lf 68725987057749) (lf 14093884496544902529086)) (node (node (lf 1286289) (lf 131955623329876) (lf 1286289) (lf 1286289)) (lf 1646665) (lf 17248821471) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (lf 7449468967) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 96216999387271) (lf 138548666662936) (lf 96216999387271) (lf 96216999387271)) (lf 8120508441) (lf 122060220809414) (lf 2007253)) (node (node (lf 14563877001) (lf 13087703092) (lf 14563877001) (lf 14563877001)) (lf 140750240579760) (lf 139103322218709) (lf 3187075)) (node (node (lf 99517145063557) (lf 136354475212896) (lf 99517145063557) (lf 99517145063557)) (lf 119311039013061) (lf 129757540286628) (lf 3178821))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (lf 62125695672337) (lf 132505178579089) (lf 132507192107217)) (node (node (lf 29138736029715) (lf 136349911810076) (lf 29138736029715) (lf 29138736029715)) (lf 16845856923) (lf 136903762026649) (lf 17181909208)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 13758963909) (lf 53332690034719) (lf 3293455)) (node (node (lf 11745419399) (lf 1925246) (lf 11745419399) (lf 11745419399)) (lf 1925327) (lf 127008761233574) (lf 3457359))) (node (node (node (lf 40134926016521) (lf 86871082516496) (lf 40134926016521) (lf 40134926016521)) (lf 132503030800529) (lf 14698602707) (lf 974899)) (node (node (lf 117108257235091) (lf 138549069316126) (lf 117108257235091) (lf 117108257235091)) (lf 139100906021045) (lf 104576584825608357357961242) (lf 14020088513050675216444)) (node (node (lf 10551960965571011592206) (lf 1597566) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 56630687883271) (lf 123710025162959) (lf 3440927)) (node (lf 92919873962120) (lf 14832738501) (lf 876643) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 16040730831) (lf 139104127393965)) (node (node (lf 15944059559941) (lf 98966247473176) (lf 15944059559941) (lf 15944059559941)) (lf 1098981675319574676) (lf 1761367) (lf 8121131093)) (node (node (lf 17044108140551) (lf 109962437656616) (lf 17044108140551) (lf 17044108140551)) (lf 1564831) (lf 68725987057693) (lf 141304224751857)) (node (node (lf 1843345) (lf 123159664394326) (lf 1843345) (lf 1843345)) (lf 44535120453641) (lf 17248821465) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 53331750363153) (lf 1080995317913600174)) (node (node (lf 10035244958226898321416) (lf 92369446043676) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4228358203) (lf 119311441764505) (lf 8121147495)) (node (node (lf 32437673631771) (lf 123157382692916) (lf 32437673631771) (lf 32437673631771)) (lf 680003) (lf 121510330736797) (lf 3260675)) (node (node (lf 11611185285) (lf 15772467302) (lf 11611185285) (lf 11611185285)) (lf 936859236700815496) (lf 1892455) (lf 3375433))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (lf 11879702697) (lf 8265082710607389065360) (lf 1153054011731837136)) (node (node (lf 46731190542357) (lf 92369580261406) (lf 46731190542357) (lf 46731190542357)) (lf 68723570860085) (lf 136903761928345) (lf 8389615675)) (node (node (lf 10478164980977407000588) (lf 15435874371) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 13490495621) (lf 69825498701903) (lf 3178773)) (node (node (lf 1035923583082487942) (lf 138555109113976) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1679437) (lf 62129454243913) (lf 3424597))) (node (node (node (lf 92918464454791) (lf 9664225296) (lf 92918464454791) (lf 92918464454791)) (lf 3959857203) (lf 51132995625029) (lf 811091)) (node (node (lf 86321931657349) (lf 548899) (lf 86321931657349) (lf 86321931657349)) (lf 16980091061) (lf 14967070931) (lf 141304224768221)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 118211393167559) (lf 1008928926708908190) (lf 3227943)) (node (lf 385059) (lf 14832738445) (lf 1925347) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 16040845519) (lf 62129856897103)) (node (node (lf 95118293082253) (lf 116558433779736) (lf 95118293082253) (lf 95118293082253)) (lf 12752142502) (lf 12618104419007622332438) (lf 7852433461)) (node (node (lf 47830836371463) (lf 126455112319016) (lf 47830836371463) (lf 47830836371463)) (lf 17248542909) (lf 105181121531399715726917660) (lf 17249050865)) (node (node (lf 417827) (lf 131955757547606) (lf 417827) (lf 417827)) (lf 12101532526851584983048) (lf 13060772241828601151522) (lf 3326265))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 101553901350691461298487312) (lf 62129856946257)) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (lf 8254873627) (lf 136903762043081) (lf 7986798679)) (node (node (lf 87421711769747) (lf 131953475846196) (lf 87421711769747) (lf 87421711769747)) (lf 1728707) (lf 8265136760400524181660) (lf 3416479)) (node (node (lf 56627600613383) (lf 15436071014) (lf 56627600613383) (lf 56627600613383)) (lf 647245) (lf 108203214782563847118798918) (lf 3490121))) (node (node (node (lf 13745036271623) (lf 3383707) (lf 13745036271623) (lf 13745036271623)) (lf 11879686313) (lf 5839167571) (lf 1153054011731607728)) (node (node (lf 29139004465157) (lf 109961766567966) (lf 29139004465157) (lf 29139004465157)) (lf 68723570810909) (lf 9150562459341049888920) (lf 16980598971)) (node (node (lf 14832345237) (lf 1925315) (lf 14832345237) (lf 14832345237)) (lf 7822338331541218279556) (lf 69825364451359) (lf 3408153)) (node (lf 89464347790445215167578120) (lf 5436448781) (lf 57731273269289) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 117657408552976) (lf 110512261111943) (lf 110512261111943)) (lf 12550840499) (lf 12544308438262509879316) (lf 2007267)) (node (node (lf 117108257235077) (lf 14362001443) (lf 117108257235077) (lf 117108257235077)) (lf 103915996946589) (lf 9224371956933029675162) (lf 139104127525053)) (node (node (lf 10671562897) (lf 136352864600136) (lf 10671562897) (lf 10671562897)) (lf 118210990497927) (lf 1585320401457348688) (lf 3195179)) (node (lf 1532077) (lf 5436465223) (lf 68727060930605) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 62127843434569) (lf 69826438291535)) (node (node (lf 918828892453707908) (lf 10201423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 12752142502) (lf 999917878962176198) (lf 16712114357)) (node (node (lf 1677893641) (lf 136350717116456) (lf 1677893641) (lf 1677893641)) (lf 1548465) (lf 139103053766869) (lf 17249018081)) (node (node (lf 10773096719422698307588) (lf 126458870415456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 110514274869385) (lf 15235326117) (lf 3211583))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 132505178595473) (lf 13577312605488510795824)) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (lf 12685107355) (lf 136904298930389) (lf 140754200461528)) (node (node (lf 120409073868947) (lf 13422362691) (lf 120409073868947) (lf 120409073868947)) (lf 42336097181701) (lf 9298167940976408625308) (lf 3383707)) (node (node (lf 127005338443943) (lf 16644923512) (lf 127005338443943) (lf 127005338443943)) (lf 1794253) (lf 127008828350631) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 3506559) (lf 40133852209157) (lf 40133852209157)) (lf 16174686381) (lf 5839151123) (lf 958563)) (node (node (lf 83417800140907063963435012) (lf 126454441230366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12685107381) (lf 6376104027) (lf 68727329366077)) (node (node (lf 34636696870927) (lf 16644595832) (lf 34636696870927) (lf 34636696870927)) (lf 56630687899719) (lf 69825364353055) (lf 3277083)) (node (lf 97318121808009) (lf 7315496973) (lf 66527500509225) (lf 3490135))) (node (node (node (lf 110511187370117) (lf 131951059927056) (lf 110511187370117) (lf 110511187370117)) (lf 12550824083) (lf 121510599237829) (lf 2056403)) (node (node (lf 117110136348821) (lf 1925155) (lf 117110136348821) (lf 117110136348821)) (lf 9298010295745849426076) (lf 53332555816989) (lf 9445872513899808129212)) (node (node (lf 1843359) (lf 123159530176596) (lf 1843359) (lf 1843359)) (lf 127008023044231) (lf 193520556802128) (lf 3326251)) (node (lf 1925307) (lf 6375989319) (lf 16980517101) (lf 3309923))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (lf 3020201997) (lf 100949364644900102929432590) (lf 16980484301)) (node (node (lf 6198790635083801870468) (lf 86871619387416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103915996881045) (lf 9002984002601856041108) (lf 1126034062429536434)) (node (node (lf 7822230220957885309060) (lf 98967321215016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1564859) (lf 53332555767837) (lf 14093884496544902398014)) (node (node (lf 1843357) (lf 136353669906516) (lf 1843357) (lf 1843357)) (lf 44535120453701) (lf 123709890961617) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 62128917192781) (lf 132507191861423)) (node (node (lf 927837191354310790) (lf 10201579544) (lf 927837191354310790) (lf 927837191354310790)) (lf 171527303921688) (lf 123709622509781) (lf 2007221)) (node (node (lf 118757524668552) (lf 109963242962996) (lf 118757524668552) (lf 118757524668552)) (lf 1597507) (lf 123709890928797) (lf 3195139)) (node (node (lf 12148088997) (lf 138553498501216) (lf 12148088997) (lf 12148088997)) (lf 114912455598217) (lf 134155586797732) (lf 3260741))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (lf 62125695639569) (lf 132506252353737) (lf 141303419347153)) (node (node (lf 46731190509587) (lf 138548935098396) (lf 46731190509587) (lf 46731190509587)) (lf 9224227824150620029082) (lf 136904298930377) (lf 2056315)) (node (node (lf 33537051025429) (lf 14362894422) (lf 33537051025429) (lf 33537051025429)) (lf 112713432342661) (lf 53332690001999) (lf 3326223)) (node (node (lf 15503581351) (lf 136355548954736) (lf 15503581351) (lf 15503581351)) (lf 1794243) (lf 130857387475110) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 9663963152) (lf 40134926082057) (lf 40134926082057)) (lf 16174686353) (lf 14430134419) (lf 1007715)) (node (node (lf 99516339626131) (lf 10604232734) (lf 99516339626131) (lf 99516339626131)) (lf 139100906021021) (lf 14967087323) (lf 14020088513050138345532)) (node (node (lf 10551960982613777399830) (lf 116561655005256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 98530627489893313900199942) (lf 123710025162911) (lf 3522847)) (node (lf 96768366002312) (lf 15906480325) (lf 1007723) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 24740957921293) (lf 10201096216) (lf 24740957921293) (lf 24740957921293)) (lf 1098977826827436180) (lf 12618104422856248672326) (lf 8121131061)) (node (node (lf 47830836387863) (lf 116559507521576) (lf 47830836387863) (lf 47830836387863)) (lf 12819226783) (lf 68725718556749) (lf 141304224751841)) (node (node (lf 1008893188419813520) (lf 126458199326806) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 57729796874309) (lf 17248821457) (lf 3211577))) (node (node (node (lf 13221568645) (lf 3506547) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 62127843385361) (lf 1076488969238724782)) (node (node (lf 10035389090457605750796) (lf 98966515908636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 4228341811) (lf 123709622509769) (lf 8121147479)) (node (node (lf 50029859676187) (lf 126455917625396) (lf 50029859676187) (lf 50029859676187)) (lf 811075) (lf 139103053717661) (lf 3293443)) (node (node (lf 12148056197) (lf 131956831289446) (lf 12148056197) (lf 12148056197)) (lf 972888033719779464) (lf 61029942616135) (lf 3408201))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 8855378520966094717072) (lf 1153054011731837104)) (node (node (lf 29138736029701) (lf 98966650126366) (lf 29138736029701) (lf 29138736029701)) (lf 68723570860061) (lf 9150593986187843240136) (lf 8523833435)) (node (node (lf 10478164998020038606868) (lf 15436636262) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 14295867589) (lf 53332689936415) (lf 3277077)) (node (node (lf 1384489) (lf 16644030584) (lf 1384489) (lf 1384489)) (lf 5436448837) (lf 62129454243881) (lf 3473749))) (node (node (node (lf 110510650499207) (lf 13087408144) (lf 110510650499207) (lf 110510650499207)) (lf 3557187603) (lf 51132995510293) (lf 679987)) (node (node (lf 99516339658901) (lf 1597475) (lf 99516339658901) (lf 99516339658901)) (lf 12684992669) (lf 16846151899) (lf 141304224653533)) (node (node (lf 999903581552459918) (lf 13422649416) (lf 999903581552459918) (lf 999903581552459918)) (lf 127007486189767) (lf 1843297) (lf 3326247)) (node (lf 483363) (lf 15906480269) (lf 2056427) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 16040714383) (lf 62129856897071)) (node (node (lf 95118293049477) (lf 117657945423896) (lf 95118293049477) (lf 95118293049477)) (lf 1556658) (lf 12618104422856248573974) (lf 16980582645)) (node (node (lf 10256524826167014998022) (lf 11275165736) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1564849) (lf 105181121517887267174711324) (lf 17249050849)) (node (node (lf 811043) (lf 136353804124246) (lf 811043) (lf 811043)) (lf 12101532530700077023240) (lf 1892579) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 123709085573321) (lf 62129856913489)) (node (node (lf 5570224147) (lf 116558702215196) (lf 5570224147) (lf 5570224147)) (lf 94905178124558541550665754) (lf 119311441666201) (lf 2039929)) (node (node (lf 120407194837147) (lf 136351522422836) (lf 120407194837147) (lf 120407194837147)) (lf 1859779) (lf 9298167940976811344028) (lf 3449251)) (node (node (lf 10846892702916925472774) (lf 16107044971) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12175328519692063703106) (lf 108203214782563847118798886) (lf 3162443))) (node (node (node (lf 40133852209159) (lf 3408255) (lf 40133852209159) (lf 40133852209159)) (lf 97318390276241) (lf 6107603027) (lf 1153054011597390000)) (node (node (lf 46731190509573) (lf 116558836432926) (lf 46731190509573) (lf 46731190509573)) (lf 68723570745373) (lf 9150593986187843141784) (lf 16846119099)) (node (node (lf 14832345229) (lf 16107044931) (lf 14832345229) (lf 14832345229)) (lf 1630279) (lf 69825364418639) (lf 3424537)) (node (lf 97318121824421) (lf 6241755205) (lf 66528037642313) (lf 3408215))) (node (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (lf 12148170899) (lf 12544308434414017740820) (lf 2007251)) (node (node (lf 117110136316053) (lf 15033172003) (lf 117110136316053) (lf 117110136316053)) (lf 139100905971885) (lf 1810525) (lf 9445872513900345131228)) (node (node (lf 1302681) (lf 138551887888456) (lf 1302681) (lf 1302681)) (lf 127007083520135) (lf 193520556818524) (lf 3244331)) (node (lf 1925293) (lf 6376005711) (lf 62129722466349) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 62128917192783) (lf 69826438291503)) (node (node (lf 1171471) (lf 15771828248) (lf 1171471) (lf 1171471)) (lf 3557105689) (lf 122060287959250) (lf 2072821)) (node (node (lf 1261021641035644936) (lf 138549740404776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 17248526513) (lf 121510733455517) (lf 17248952545)) (node (node (lf 99517413531813) (lf 15033262176) (lf 99517413531813) (lf 99517413531813)) (lf 119311039013063) (lf 15906414757) (lf 3309887))) (node (node (node (lf 1543577607) (lf 3539321) (lf 1543577607) (lf 1543577607)) (lf 62125695688721) (lf 123709085556937) (lf 13577312605488242360368)) (node (node (lf 12013756563) (lf 10469859356) (lf 12013756563) (lf 12013756563)) (lf 16845873339) (lf 123709622493337) (lf 17181909236)) (node (node (lf 837756402579759250) (lf 13423370312) (lf 837756402579759250) (lf 837756402579759250)) (lf 46734143692805) (lf 1826911) (lf 3227913)) (node (node (lf 11342766215) (lf 16912449643) (lf 11342766215) (lf 11342766215)) (lf 1925325) (lf 131407143297191) (lf 3293515))) (node (node (node (lf 40134925950981) (lf 3539327) (lf 40134925950981) (lf 40134925950981)) (lf 132503030833297) (lf 14430150867) (lf 958547)) (node (node (lf 83418980732527781374738436) (lf 15771877406) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12685107357) (lf 6241869851) (lf 68726792364093)) (node (node (lf 52231030431771) (lf 16912449603) (lf 52231030431771) (lf 52231030431771)) (lf 47833655336967) (lf 105784551419033653416149022) (lf 3326235)) (node (lf 792726454291169416) (lf 14027432133) (lf 1925227) (lf 3539287))) (node (node (node (lf 110512261111941) (lf 136349106503696) (lf 110512261111941) (lf 110512261111941)) (lf 1482805) (lf 121510599237781) (lf 2056371)) (node (node (lf 117110136283269) (lf 16107044899) (lf 117110136283269) (lf 117110136283269)) (lf 1564735) (lf 68725718605909) (lf 9335178535360133824700)) (node (node (lf 10537345169) (lf 126458065109076) (lf 10537345169) (lf 10537345169)) (lf 7896134315035445444742) (lf 15101321437) (lf 3178801)) (node (lf 128655344124076) (lf 7449731143) (lf 16175177933) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123a4e9c35d091d 0x1fc24eac3630a8e 0xa423abc7571072 0xa5a144c2890cf2) (w 0x1b24383429184e6 0x276622a849293af 0x276e370866908e1 0x277633186690e0d)) (q (w 0x124624b86630921 0x125e38086730df9 0xa3237ec54b0921 0x21543ea470185d6) (w 0x211a4f0c7ad13bf 0x27963f789e39092 0x27a62bb89e78dc2 0x16aa4f5c2350539))) (q (q (w 0x170a2d2c5a50cea 0x184c38245ab8d06 0x1b4c2fe86f693db 0x19bc24949ef8d42) (w 0x19dc24149f18cca 0x115423a44838916 0x38c07980188917 0x27d642a885293e7)) (q (w 0x1b9438389f7908a 0x1b24359855b13f3 0x15941b684a293f7 0x3fc1a5848693fb) (w 0x1b844f1882093ff 0x9e40a148218c72 0x43c37e4a0184f6 0x24d42fe89388dfb)))) (q (q (q (w 0x1a7435189cc9407 0x1c4438e89a6940b 0x269c0be88e4940f 0xc2418781fe9413) (w 0x13142668966861f 0x25d426189869417 0x130444a4a0b9416 0x282e50588a31126)) (q (w 0x1d863f788490ec1 0x283642988551065 0x1f22507c0f70909 0x238a508c7d510aa) (w 0x2742509c9a502fa 0x210c3dc4a158e22 0x203e40c880e942f 0x28660c5817711b5))) (q (q (w 0x214c50dc8550fd9 0x11da50fc57b143b 0x1a34510c48f1422 0x20ac3384a2388aa) (w 0x130c4be482b8e7a 0x12fc4b34a2592d6 0x18fa512ca250992 0x28544e74a278b96)) (q (w 0x201c41387da9453 0x1f2e42487ca9457 0x17f42d04a2d8fde 0x286e50d87d4945f) (w 0x286c2474a318aea 0x1e1639e87849467 0xdcc51ac1c10b89 0x28e63fb87f4946f))))) (q (q (q (q (w 0xad627182b50265 0x1b02271c3730941 0x20e43e64a3b8d2e 0x28fe3348702947b) (w 0x28b42ba4a41891e 0x2916346847b1487 0x128a523c3430901 0x1aa45074a4986ea)) (q (w 0x288e3578a22941f 0x15d2525c1811151 0x22da26fc4e109be 0x7fa526c8af01ee) (w 0xd0c2414a4f84aa 0x5343b0857c8687 0x243c07b890694a3 0x295642a881e94a7))) (q (q (w 0x295e34e86971271 0x1be252cc5fd092d 0x261a52dc6790cfe 0x24a252ec6970d42) (w 0x3dc4c54a5f8d42 0x1a8c52f4a619276 0x1dec3f587be94bf 0x24da531c1f1076e)) (q (w 0xa62532c6a30d2e 0x9dc1464a67837e 0x29ae075801894d3 0x100620084051481) (w 0x1bea202c3750031 0x29b63518a4185da 0x11ce239865f08f5 0x1df60f887330ef9)))) (q (q (q (w 0x29be36186770941 0xc34538c1bf0535 0x29d613d829694e7 0x7fa53bc6b3139d) (w 0x3c44944a798daa 0xa62526ca4d01de 0x1a842424a7b8cf2 0x9cc1464a7d8a5e)) (q (w 0x1d42540c6a914ff 0x82c0ff47518e66 0x1e1e42487869507 0x265a4aec95d0031) (w 0x25a2542c4b7099a 0x2a1654289750972 0x62543ca2d0af9 0xbe41464a8984f6))) (q (q (w 0x2a2e0dc829a85f3 0x1f4223dca8708f5 0x14144524a8d8fee 0x2a460c5892c951f) (w 0x25f2202c3330809 0x62c4c64a938316 0x16162c286fa952b 0x20d254bc839106d)) (q (w 0x21544004a998f96 0x2a6e34282989003 0xa5a54ec6d309e9 0x17f43274a9f8636) (w 0x2a8e3bd81f09543 0x79a52aca5510a5 0x10443174aa58386 0xddc5448298954f)))))) (q (q (q (q (q (w 0x19e437b4a898382 0x2aae54c86ba9553 0x62556c9dd0925 0x14340a848d391a6) (w 0x9cc35182f8955f 0x2ac613181e685f3 0x2ace1bc836f12d1 0x29aa55ac8391095)) (q (w 0x14343724a6b81fe 0x2ae634d86c2956f 0x121a1a1c52d0685 0x17c42d14abb8692) (w 0x2afe27b86e4957b 0x1682560c6610dc9 0x2b161ef8ac387c6 0x1202376c6ed0d0d))) (q (q (w 0x1a643614ac7869e 0x2b2e1f3860e9593 0x1a1a566c3490b4d 0x130436146d78dae) (w 0x2b1a568c69b159f 0x285c40a4ad38a56 0x1f6256ac621076e 0x2b6642c8ad79072)) (q (w 0x20e43d84adb891e 0xe5c56fc7f115bb 0x15ea571c57b15c3 0x1ec41cb4ae58fda) (w 0x21843f880650e6e 0x7c2573c17b0af6 0x1ca2574c3010606 0x2c3bb8aeb9062)))) (q (q (q (w 0x1c1c05b811515d2 0x1f54429848f0922 0x6c1008ae50e7a 0x9e4443801903fe) (w 0xccc14b8ae704f6 0x2274444889f06ae 0x2de2a486b3111e 0x2b92573c3390b41)) (q (w 0xbfc05b4ae58856 0x2b9439e88530e0e 0x152435980510bb6 0x2de45286c90856) (w 0x1b841c885f115cd 0x1cd439b88470f62 0x169c109860e95cb 0x84c0f44ae78b42))) (q (q (w 0x222a576c60f041a 0x1c440e380b70382 0x1a6c56888930d7e 0x2de55c84ab112e) (w 0x2bbe17282f703fd 0xedc0058aeb0f75 0xa5c16086d895d7 0x2282578c27b0d0e)) (q (w 0x1a6c35f80b70e36 0x279e4f38572816f 0x2bce39a88470dc9 0x15f457ac9e50dc9) (w 0x2be61a98ae695ef 0x229a57dc273051d 0x152424740b7816e 0x168257fc6b315fb))))) (q (q (q (q (w 0x148427a4b018be2 0x181c2d04137826e 0x9f436a86869607 0xb9c17d81fe84fb) (w 0x2c160d385a285cf 0x1cc2583ca1d0e0d 0x192456547318e66 0x168c0f485a7041a)) (q (w 0x39c00c4649834e 0x15ca399c28d01f2 0x2af2565c85d1472 0x6b42d34abd835a) (w 0x1cd43d783910672 0x7fc55e86e1108e 0xccc13d82790032 0x2af6348889f06ae))) (q (q (w 0x15cc3f78ae50fe1 0xa5c18688870aa2 0xd5c45386c9157a 0x10ac45285050d22) (w 0x22842ed81c71142 0x22542de80510e36 0x1c440e0888b016e 0x18d43814abd8d32)) (q (w 0x211442c85730dc2 0x1f6439e87370fda 0x1414572c48f0faa 0x1acc2a486c90d22) (w 0x115438888a7114a 0x2c2e3fb87dc9613 0x1e9639287a50681 0x29a2586c3b70f6e)))) (q (q (q (w 0x39c17c4a6981ce 0x2c3e13c81fe81cf 0x228207cc0f905f1 0x224c1b988971612) (w 0xd5c05b8895157a 0x1b2437040b78e36 0x2c26148888c957b 0x11da588c2730d0d)) (q (w 0x36423a4b138cda 0x1afa58ac6950a0e 0x1afa05bc699016e 0x1b243724b178d3a) (w 0x2c6e4f2857c9633 0x1afa519ca330aed 0x28b42bb4b1d8d32 0x2c8634c86bc963f))) (q (q (w 0x1f3439b884b0dc1 0x10ac2be4b2388ea 0x2bd657a8576964b 0x2c9e32a820d0c99) (w 0x1bf4594ca1b0aed 0x1a6c25586bc9657 0x70414f890e8d7b 0x2c9c0ff4b2d9252)) (q (w 0x2cbe3fb87b4964f 0x15ea3adc73b0eb5 0x3344574b318862 0x2cd651e884a9667) (w 0x17c419c86e108e6 0x2cde34885a30b4e 0x2ce6372866908e9 0x1cdc39c884b0fa2))))))) (q (q (q (q (q (q (w 0x2a39cc7890f16 0x1ce2394c72b0e52 0x1a642d0472b8d22 0x1e262f883390e73) (w 0x2bf23c5c5f10e71 0x115435984751422 0x8c411583248fa3 0x2cee226864c95fb)) (q (w 0x7fc1e584650dad 0x1b5e2f486010bfe 0x1b8259ec77d1039 0x20342fc4b3f87b2) (w 0x2d061db87b70e4a 0x2d0e0e38b0f052d 0x71c5a182930dad 0x2bc236bc5e90c02))) (q (q (w 0x641aa83bd077e 0x2bc639c85a30072 0x1a1a5a2c2730515 0x7fc5a182790582) (w 0x1cec3b84b47838e 0x2d2613b80188ee3 0x2bc20dec1bd03fd 0x176c1ca4af18d32)) (q (w 0x249c483893500ce 0x2cdc39a80d30f5e 0x2d1c3708213108e 0x2bc42f485f10dae) (w 0xd5c19984530d32 0x1b2436d85bd00a2 0x1a44235837906e6 0x126457846d78382)))) (q (q (q (w 0x2bc619986990d86 0x1cdc42586e10be2 0x14436b84710f9a 0xdcc36486db0b7a) (w 0x1c1236bc69108d6 0x176c1cb4b3785fe 0x2d360338b4b8856 0x17a41098499168d)) (q (w 0x1a6439c85a70d86 0x14142de86d70672 0x1cee39d878c8daf 0x2d2236bc6d7016d) (w 0x1e36144828d035e 0xc545a4c1ab1689 0xd525a7c291168e 0x168c2d3802f07ce))) (q (q (w 0x192634e81a70c92 0x2d1a578c05115e1 0x6ac0d7801908ce 0x2bea5a3c6990b4e) (w 0xce42cf84730186 0x212c39b87cd168e 0xccc2f485f10dc2 0x141434885bd00a2)) (q (w 0x2bc436b86c90d32 0x1b6c1b9846b0b7a 0x1cde56f857c8daf 0x19c5a5871b1395) (w 0x1cd43d789791242 0x1a1c36386e1108e 0x6bc00c846704ee 0x1a6402883570666))))) (q (q (q (q (w 0xdc57d47af8be2 0x1ebc2d383e706aa 0xccc57885e90c92 0x24ea324c6990db6) (w 0x19240e08921053e 0x11ac05b85bd0dae 0x2c74282869106e6 0x1b5e21583908c93)) (q (w 0x1b823bbc77703e1 0x70448647af8cd2 0x1eee3dd83b68f9b 0x7fa578c2dd03fd) (w 0x1b92171c2f505c6 0x209c4124b478cd2 0x9f25a8c7f3104b 0x83c146427d88ce))) (q (q (w 0x2d5638686be96a7 0x1a5c5abc7110d7d 0x1ece41387b296b3 0x34c59947598eb2) (w 0x10ac21888709667 0x2d7630486fe96b7 0x1c1a5afc6090b45 0x1f2c3aa4b618cd6)) (q (w 0x1c94391800a96c7 0xa7c0e0891e8e4b 0x126624c8b4e96cb 0x24e452b86bf0d86) (w 0x16f40e0891f053e 0x2dc3248b591382 0x2d3e28384748c93 0xb8c3994b67918e)))) (q (q (q (w 0x1e9439142e384e6 0x141c2bb47238016 0x71c17188c70e67 0x24e44e08a150a92) (w 0x2bfc50a47a596ca 0x1e943f6873d0faa 0x1441ab83330d7e 0x19244cc8455016e)) (q (w 0xbfc14847a58d32 0x2cae2a58b2a96cb 0xb8a5b1cb6308e9 0xc3414842e3838e) (w 0x15dc2a888d916d3 0x244414f892b1336 0x1e9428287ef0382 0x1e2a5b5c0b70c92))) (q (q (w 0x1b2426886e10736 0x15bc34c899b0d86 0x1a44324846b0b7a 0x1cd442387a50a0a) (w 0x2ca457f464996d6 0x1e2e22a87358a92 0xc3414f82911275 0x70459588e71242)) (q (w 0x141432483570f16 0xb1a324c0b70f4a 0x115457f478b84f2 0x19265ac86488f4b) (w 0x214c57f8b6513b9 0x2652423c5490faa 0x6bc00c4b2b8856 0x15da5b5c68708c6)))))) (q (q (q (q (q (w 0xd4c2d34b6d8fda 0x2dc625586c296df 0x2daa3c6c69d0f19 0xdfc1e281ff057e) (w 0xa3410784ab0982 0x71c1398afb0d86 0x16f4028833314d6 0x14345b642bf8d3a)) (q (w 0xb8c42388b70e7a 0x1a7402883570666 0x26244c585491306 0xb8e3248b59057e) (w 0x260c2de849912f5 0xafc58e869d0d86 0x2cb415fc2e30c92 0xa5a171c0b70c92))) (q (q (w 0x2cac55944998cf2 0x286c2bd464986f2 0x211e2a4873d8922 0xeca535c3530905) (w 0xd242404ab38692 0x24442a489209657 0x118c13d8686965b 0x3a409a80c096d7)) (q (w 0x2b9a09ac46304f6 0x10ac4234b6d8672 0x5cc5004847926a 0x2dce186829702de) (w 0x24ec423810f119e 0xd5c49589270e36 0x103c1e182bf016e 0xafe1b783790826)))) (q (q (q (w 0xf0c0e08b731199 0x211e0878413081e 0x246c5b9c42b0af5 0x1f5442a87ed0382) (w 0x24441ab88470922 0xdbc3e68379165a 0xafc14f871b0382 0xb8c34d86bf016e)) (q (w 0xccc5b8837e816f 0x14417180b70d36 0x2de171869b159e 0xe4215fc5070fa1) (w 0x10ac2ed87ad16da 0x1c6c3ea89c910aa 0x25dc48f8a150f4a 0x1afc38889891332))) (q (q (w 0xafe34a82be85c7 0xdfc1dc869905c5 0xb8e028833306ae 0xb8c423c4b91591) (w 0x285642380b685c7 0x2dc0e085bd05c5 0xafe06c82be85c7 0x2b22567c4c51571)) (q (w 0x2dd605b8b6d899a 0x1a5c5bbc4b90d85 0xf144e0837f16f3 0xccc5678b7505c6) (w 0x1212171c0b700a2 0x13343614b758a5e 0x141c5438b1496f7 0x13343624a8788aa))))) (q (q (q (q (w 0x2dfe395828496fb 0x1a4c5c0c2d515e9 0x2e160bb88d89707 0x1a6405b86c30972) (w 0xdfa5c4c549170f 0x65c59e4b8b96f6 0xfe411486710c42 0x82431a82cd0502)) (q (w 0x15cc38189d70bc2 0x216441786e10dca 0x20e43fb88450fda 0x1f543ec87dd10aa) (w 0x1acc22a87a50fa2 0x1f7628286c90d26 0xd5c2d68b89170e 0x14345c0482f85c6))) (q (q (w 0x2b3c46b8171116e 0x1b241718693016e 0x127a59ec82f05c6 0x2b3c05b4b8188be) (w 0x2e1c5bb897a970f 0x2dc4178b3d0a92 0xb0c343482f8d32 0x15243ee42c3858a)) (q (w 0xccc1e28b8a858b 0x2e0c0c088b6967b 0x2e1e2a887dd0d92 0xbfc57482011685) (w 0x1fd43fb885d13ae 0xb4c3714ae98d66 0x10ac4c24b898bea 0x2e2e2a8857b0e36)))) (q (q (q (w 0x116c1db8509170d 0x1f543f58aff0f7e 0x1fb457488550ef6 0x250447989671716) (w 0xd5c2d687dd1302 0x2cf4417855105c6 0x13341bf83f3159e 0xccc05b86990d86)) (q (w 0x1e241c8477b80a2 0x20e442787b10dc2 0x15cc3fa87f10fee 0x1c6c4ca86490bb6) (w 0x25ec4b489110a0a 0x1b0c266837f0ef6 0xccc1ab81c1159e 0x1a4c05b85bd00a2))) (q (q (w 0x154417186c90d32 0x1a6405b8b77105e 0x60454388c88b7b 0x25e438d89cb0856) (w 0x262c25c84cd1336 0x1a642de8acf0d86 0x285c3f445bd816e 0x15862b08649876e)) (q (w 0x2b923bdc69d0d85 0x24d436485490d66 0x1a4422a871b1276 0xd5c49589290a0a) (w 0x2b3c50a85bd05c6 0xba457842e3816e 0x1e260d7828e8b7b 0x83c0ff82b91685)))))))) (q (q (q (q (q (q (q (w 0x1e340e3869d15f6 0x1dec266837f078a 0xccc50a82e313e6 0x2de58e80b700a2) (w 0xb8e3818a550c75 0x1b923c6c45f090d 0x144c24587b1966a 0x1f7634982d501b2)) (q (w 0x1b0a3f4c69b16e1 0x20be34c87f5898e 0x7fa4c0c71d0d7d 0x12424f9c5bd1692) (w 0xa6250ac35d0ab6 0x1a644c04a1784e6 0x2ba6289848a95cb 0x1b02578c69d0d81))) (q (q (w 0x1ec423a4afb8962 0x1a443648513167b 0x2dde309870296e3 0x11d25c3c2730529) (w 0x11240594b8b8a26 0x18404f897510fe 0x47c0b5805300ce 0x215441c87530eca)) (q (w 0x298a033c7d50fb2 0x18fa04fc12d025e 0x6ac0ff476594aa 0x2e36183830b0fab) (w 0x24dc3548b45137a 0x1c0a5c7c2a5053e 0x285c49b4b918eca 0x2e4e152829f15ca)))) (q (q (q (w 0x27625cac83910b1 0x12f4360406780ce 0x2e6638e8b978d36 0xa525cdc5970b89) (w 0x1c7457d4b9d8cf2 0x24aa5d0c69d173f 0xc1c4f94ba3973e 0x264c4f9c2910462)) (q (w 0x1a645d1871d15f6 0x12825d1cb93053e 0x26f44f94ba588ce 0x160425049f3926e) (w 0x1a9c4f94581894a 0xa9414f8ba3126e 0x21644eb49f39726 0x261c4ec87d91072))) (q (q (w 0x1f663598a050d52 0x24dc11885bd171d 0x2e3e15289bd053e 0x30c5c78067130d) (w 0x2d1414682110416 0x43c359855b0fb2 0x16f447189cf03fe 0xbfc118830d060e)) (q (w 0xa7c49b8273137a 0x284423a4067854a 0x19c148421193b2 0x2e4c152829f126e) (w 0x27042de406793e6 0x1c7458b47d985da 0x2e3e3fb8808962f 0xb7e16f82ef03fd))))) (q (q (q (q (w 0x2ccc177cb63023d 0x295c494851308aa 0x18435f86890d36 0x22bc467886b021e) (w 0x2c5c0c3817d031a 0x1ed258bc29f0e3a 0x2c5c0334b63971e 0x3345b8406793e6)) (q (w 0xe5c3ac811e93e7 0x1f5618387d48eb3 0xa4258bc0510531 0x1f541484b8f8616) (w 0x2e4e208862c8fab 0x187e30e861f14c5 0x2c825d1c66d0b71 0x165c2e14ba7898e))) (q (q (w 0x2eae11881cc9753 0x2eb63428a9b052e 0xa6414b8b171755 0x2e3c2de4bab8942) (w 0x22125d8cb45175f 0x199c2da4bb3830e 0x2ede28986e4976b 0x214a374cb350dd1)) (q (w 0x2e5440247858f0a 0x2cd63648b9090a7 0x53a403c827100d 0x132c590415f82be) (w 0xd5c2e44b218e3a 0x13dc2414b918c22 0x2ee60e38294972b 0x1aec3728ab5106d)))) (q (q (q (w 0x2ad634586c9106f 0xa84446889f175d 0x277c4194bbb9146 0xd7435d8491177b) (w 0x2f0650686ba977f 0x2c2618582a11611 0x2ef635d8bbd0925 0x2f044eb4bc388aa)) (q (w 0x1a9c5a44bc58d56 0x2c2444f830703fe 0x127a584c2a1111a 0x129c5c04bc78b12) (w 0x228c5dd8b089793 0xac01682889613 0x223458482909777 0x2b9403388a30542))) (q (q (w 0x1aec54c847480cf 0x17742e9896c9533 0x2f2e2f885a89613 0x25fa5e6c5fd0df1) (w 0x263a5e7c9850c26 0x25ca5e8c97f08aa 0x2a0a5e9c99506ba 0x1342e24a83845a)) (q (w 0x1fdc41e86ba97ab 0x2aac5c547b58f6a 0x2f0e3578bc297af 0x2f0a5ecc0f7090d) (w 0xbc2d34bdb8d1a 0x2f0e2ad8bc297bb 0x2f7e33a86830515 0x2f8633a8683051d)))))) (q (q (q (q (q (w 0x2f8e354845f17b1 0x2a5f2c3ef0139 0x23c04f47318e62 0xe625f3c14f02a2) (w 0x72c14c4be980ca 0x1e26353878897d7 0x7fa4fdc9fb11c5 0xbdc1728bed971e)) (q (w 0x2fb636a8bec85cb 0x2f5a5f7c04b0531 0xec25ebc68d08aa 0x2d4c1474bf186ee) (w 0x2fce17f829a96a7 0x184c31d4bf58366 0x2f5e3578bd697ef 0x2fe62f886c70dfd))) (q (q (w 0x22825fdcbaf0519 0xec25fec861048e 0x11545b84bff888e 0x62c0334c01819a) (w 0x201641c880480cf 0xa5a41cc68b15d1 0xb840ff4ae984f2 0x1a7c37c4c0385e2)) (q (w 0x2f163458bc4980b 0x2e2a603c55b119d 0xbf2604c69501b2 0x7fa17ec1f303f2) (w 0x1702605c307042a 0x11541084c0d8b2e 0x303e01784868423 0x6cc608c30d0535)))) (q (q (q (w 0x305636487dc9827 0x2bea3b3c7a30ecd 0xa9449b4c178d32 0xa7c4514c19911a) (w 0x306660c8c1b8542 0x2ffa53bc6af14ed 0x17644b94bff86ee 0x19ec2d44c1d8bba)) (q (w 0x30862ad89d6983f 0x18ba36cc5ef0db1 0x17ac315462f8bd6 0xe0e19983828c57) (w 0xdfa1c0c3330701 0xcc41aa437f8666 0x27f625789fc86ab 0x183a316c5eb0c59))) (q (q (w 0x17ac553460f8bd2 0x308e34e8b44954f 0x2e4a5f1c4ad17c5 0x3bc3804b938bd6) (w 0x17ee2f085fa8e03 0x6da2fcc5e10bf1 0x65413841b78326 0xd06194834084e3)) (q (w 0xdaa1b3c32b06cd 0xcac1b4436b8656 0x18862f1862086d3 0x6722cac5e50b29) (w 0x1d4552419d8322 0x2b363528acc954b 0x2dba5afc69f16bd 0x1aa45ec4b6f8d4a))))) (q (q (q (q (w 0x274e35a89d297b3 0x28524eac6b513a9 0x1a445c54a15821e 0x2ad63558ab49717) (w 0x2bb2610c6b31841 0x1a345e14aed8bd2 0x2a261998a889787 0x2be2200c5570801)) (q (w 0x14345c14af98d4a 0x2c8e3488b229707 0x187a5dfc6b5177d 0x1cbc005461f8bc6) (w 0x1c9e393800a8e5f 0x2e2005c72d0015 0x1dcc0f840b98e96 0x1d2e3ba81f08e5b))) (q (q (w 0x9c20f8c77903e1 0x1e5c15b42718f06 0x1dce3db83b6856f 0xeda3bac7b9076d) (w 0x1efc1db47798f7a 0xede3e083b68f07 0x101a3cbc7c3080d 0x1f8427244078f8a)) (q (w 0x13963f184e48f6f 0x16523dcc7fb0b29 0x1ff42ca47bd8ffe 0x19c641686708b2b) (w 0x1e5a15bc855056d 0x21243db479790aa 0x19c642486708f6f 0x1392203c827080d)))) (q (q (q (w 0x1e8c3b144e58fee 0x1d263d187488ec7 0x1cb205cc7a30171 0x21043b9472d9082) (w 0x1c9e42187268ee7 0x1dd23a5c8430e95 0x20c439f47759086 0x1da641887688e7f)) (q (w 0x1e423b6c8310ed9 0x20c43d547919062 0x1eae41887b88f47 0x2a3d3c8190f4d) (w 0x20640f8400b9032 0x1de640c877883e3 0x1cba3a2c7eb0e89 0x1fac3c1472f8fd6))) (q (q (w 0x1d1e3d087468f07 0x1dba3afc7a10ebd 0x1e843a1476f8f42 0x1e563d087948e87) (w 0x623d0c9550031 0xcd400c43c18782 0xcc61988018866b 0x623dcc8ef0031)) (q (w 0xc9c00c47bf92a6 0xcce1998018864f 0x6219bc3370031 0xf1c00c43bb8776) (w 0x1f064858018878f 0x623e1c93f0031 0x258400c47c59286 0x1f8e4b280188fc3))))))) (q (q (q (q (q (q (w 0x623f5c9590031 0x253c00c47f7928e 0x1ff644880188ff7 0x623ffc94b0031) (w 0x21bc00c4819924a 0x664598018904f 0xf2a00bc0170795 0x541e540118022)) (q (w 0xf2e0cb87bc802b 0x1eaa2cac1970b29 0x2d0c14d47ab832e 0x100635984008f7b) (w 0x2ffa416c5d1177d 0x111c559483180e6 0x5400b895c9083 0xeca421c9bd0022))) (q (q (w 0xa3a424c447069a 0x1f0242ac1a704ee 0x24ba437c0e501ea 0x1ca2448c92706ba) (w 0x124c248845d06be 0x24d4309892e9167 0x242e0d2828e91df 0xcd2492c6af13b1)) (q (w 0x164249fca9b037e 0x7042e149438876 0x252e01a828a928f 0x253e22c845715d5) (w 0x29e24a9c7370731 0x255624b86fb041a 0x94612d825103fd 0x96e20f8427076d)))) (q (q (q (w 0x1b4c2b48465026d 0x9dc23380c0826f 0x1e0c40885fa92b3 0x25961ec847292c3) (w 0x15ec281854d076d 0x15da53cc25b0afa 0xc3414b4aeb943a 0x2efe27c84709687)) (q (w 0x13e45ffc5430aed 0x309e18688e6984b 0x1f2c4fa89dd08e9 0x30a62bb87ef0fda) (w 0x29e2615c6d50df5 0x13f45ff4a79984a 0x2761f4809c97ff 0x291a616c3710755))) (q (q (w 0x2fe43814c2f8a56 0x543f14bf98c72 0x15f2618c9c50022 0xc043834c33884e) (w 0x6140b98864986b 0x30e6282857c986f 0x1b8261dc79905b1 0x12a42424c3d8bce)) (q (w 0x1b92620c0fd187f 0xb3e1678c438d9a 0x1c124ffc6a913fd 0x11c2622c21f0442) (w 0x1c2a623c32d0652 0x204210fc21f0442 0x1dcc3e348118f06 0x1272219c4330f8f))))) (q (q (q (q (w 0x12a424f4c4986e6 0x178461e4c4b88be 0x313602385b8987b 0xff61fe84030b69) (w 0x100e17682eb118d 0x313e35182ed14fd 0x2d12022c0451899 0x1c12626c6a305da)) (q (w 0x1c544ab4c51860a 0x117c61f4c5392be 0x179c2f18702987f 0x274438a89ca98ab) (w 0x31661b985c098af 0x310262dc45f0911 0xcc2620c6a908be 0x10b41cc4c5d8072))) (q (q (w 0x117c25484e298bf 0x318e2a88bc498c3 0x1222632cb2f1079 0x1c1a633c45f01fa) (w 0x14fc2514c6985fe 0x31b640b862098d7 0x2cda637c8071075 0x5c1994b378c22)) (q (w 0x207640e862098e3 0x31ce31281c70b85 0x5c00880150fed 0xc2c1924c759326) (w 0x31e6186832498ef 0x15ec56fcadf0731 0x1aa40758aba98f7 0x31fe1ba84a098fb)))) (q (q (q (w 0x1292640c45f0941 0x2b842be4c8388be 0x321e22b8470990b 0x1c2638586610e11) (w 0x3f453f470b90a6 0x1c1a429c6a905d6 0x117c6244c8993ea 0xbfc1924c498952)) (q (w 0xec2646c2c91917 0x11044214c8f86e6 0x1b5437c4c918872 0x325657589d69927) (w 0x325e472855113a1 0x2bd264cc6030df1 0x32762a88c9b8d92 0x1e0a64fc01518b9))) (q (q (w 0x1eea650c54d0a86 0x30a2651c54d0a86 0x2efa652c507019a 0x5c6184bbf88ae) (w 0x12ac2424c31938a 0x1fcc2ba4ca788be 0x32ae19c8c7a9953 0x7fa656c5050aed)) (q (w 0x1712657c25d04a6 0x1282658c4a50d02 0x1fbc2ba4cb386fa 0x2b7e56f8572996b) (w 0x31c61b6837518e1 0x15e265bc0eb0665 0xd1c1d94cb996a2 0xec401783a8868f)))))) (q (q (q (q (q (w 0x32f607584869977 0x28b62bb8a2d08e9 0xcd24a5c94b0519 0xb2457a4cbf88ce) (w 0x15dc50e87029983 0x331630986b11987 0x1c0a663c4190af1 0x18c62f4cc98d92)) (q (w 0x332e623894098bf 0x15ea666c3570725 0x1241b343fd87fa 0xfe41fa85b486cf) (w 0x24f21fec3fd199f 0x334619583290722 0xa522a7c54f0af5 0x19a441b4cd38372))) (q (q (w 0x2a5c35d48378cc6 0x2bd43f8866119ab 0x12e43604cd78aee 0x336e215857299b3) (w 0x14de29e83bd0a6d 0x15dc29eca391079 0x337e07782f899bb 0x1b12670c71b0d89)) (q (w 0x10b42bd4ce38982 0x184c364882099cb 0x184c36482e29043 0x1c3c51d42e38d62) (w 0x339e34d84869477 0x2e9254cc4551531 0x138c5d54ce986e6 0x16162bf858499d7)))) (q (q (q (w 0x1c22676c5d10d75 0x213c5604cef90ba 0x1f2c41a8a8d0d76 0xa5c33c86c09583) (w 0x1594026838099e3 0x305a679c49f0942 0x12c5ea4c178e3a 0x33d62ff865697ab)) (q (w 0x2f5267bc73b0509 0x33e62e889150b2e 0x1b9467dc9e50af1 0x1a4c36482d50862) (w 0x22b4434891f1236 0x624388871b1242 0x12c0934cfd8302 0x286c2494cff8532))) (q (q (w 0x1c443604d018aee 0x1aec35589209a07 0x15dc3f88a971a0b 0x127c4884d078d1e) (w 0x1bea684c53f0a96 0x143414b891f0626 0x342e51c857709ee 0x1a3c28682d519ad)) (q (w 0x1aec29e857a9a1b 0x344634282969a1f 0x247c689c6090df1 0xc1c0ff89211842) (w 0x2a6c17f83130462 0x19dc33e8919052e 0xc6c685885d0d0a 0x19f40c088ad052e))))) (q (q (q (q (w 0x24442a586850cee 0x342e0bb88cd08be 0x154468ac6c91705 0xebc028829a9a2f) (w 0xd24243812110de 0x184412e864e9a33 0x168c38183530362 0x165c2fe89f50b42)) (q (w 0x17442bd89150fda 0x21a468c890d085a 0x23342a886ab0312 0x9e45934d1b82ee) (w 0xa6c0e286110832 0x21bc381857b052e 0x20f424289f51472 0x341c35d84f71066))) (q (q (w 0x1a3c13f89191a36 0x345c48f85510d56 0x5dc4668d0b1242 0xa6a593c181115a) (w 0x1bec4378c03038a 0x6c20e2c919090a 0x1be41a9886f85e2 0x165c2fe85a10b46)) (q (w 0x346448685d1122a 0x1b1c0e284f71a0e 0x9fc68b891f164e 0x22b468589210aa2) (w 0x12640bb88cd0302 0x34642eb890c838b 0x1fc454b8d05164f 0x10c4352868f0af6)))) (q (q (q (w 0x21a468481c51236 0x342c0bb88cd0312 0x1b245798856838b 0x341628682d513ae) (w 0x10c448d86030cad 0x1b1c6894d078832 0x15e43f689f50e0e 0x1a3c3558d05123e)) (q (w 0x346e30484969a33 0x1a846838d1909ee 0x1aac2a88d05123e 0xc2c18381ff1242) (w 0x71417f8313062e 0x21a40bb88cd1232 0x1a3c0c088ad0312 0x62c4898acf123a))) (q (q (w 0x341e29e86ba838b 0x1aac2188b271a1d 0x1a8438a89211236 0xc6c684818910d2) (w 0x2482593c177119a 0x2c9c48f8d199a2e 0x22b44668d0b038a 0x2474347818102ee)) (q (w 0x7160c58913159e 0x22b460486691705 0x19a457a4b278302 0x1f2c34a8c0905aa) (w 0x342e28285770fde 0x3422593c7cb164d 0x22b44668c0908a6 0x2332684c18102ee))))))))) (q (q (q (q (q (q (q (q (w 0x6040bb88ad1a32 0x248268ec18b1226 0x5dc68fc8cd0aa2 0x8d42df81cc9a43) (w 0x187c48a45bf80a2 0x5443de808f0122 0x23a448c82c905e2 0xdcc48a408f9212)) (q (w 0x246c2eb85cb121a 0xc0404786fb0e2a 0x15b44ee8cc309ce 0x103c33f86791242) (w 0x24442508297093e 0x114c22a84570d76 0x2a5c58a86630cd2 0x1fc43b187cb13ea))) (q (q (w 0x1ccc3fc87ef0fda 0x22b446680d90a0e 0x348434a818102ee 0x175c35d408f9226) (w 0x3474047891e9a47 0x23e0e2890f0316 0x34762eb842b1a1d 0x23c692c18910d1)) (q (w 0x33f43e58d08811f 0x245c4848a790fde 0x2484678871b1236 0x1a5c6814cf18a0a) (w 0x1e54678891f19fb 0x464047891d0556 0x714487818b1226 0x33c62838c28811f)))) (q (q (q (w 0x6044568d0381b2 0x23342a88d098d2a 0x23c17f830d1242 0x714487818b1226) (w 0x7163a1825a811f 0x24a693ca9b0941 0x1cc19a4d298e86 0x34b620783809a57)) (q (w 0x34c62508d2f893e 0x34ce30a835b0b69 0x15f269ac6130e11 0x1cca69bc63f16a2) (w 0x174448a4d399a0e 0x5dc4664d3b921a 0x247a69fc5511a7b 0x2c6616482ed1632))) (q (q (w 0x2eee0798bbb024d 0x1a8c48f8b6513ad 0x1f040718277051a 0x278c4fa8b191776) (w 0x34fc39987ef0fda 0x2c66355868d0a0e 0x1fc454b8cf90d75 0x21a4486842d0afa)) (q (w 0x1a34093806b00e6 0x2d94614406b8d56 0x2c6403580c30d1a 0x243c4908d3f0a0e) (w 0x23c4838181115a 0x330a035c18b1226 0x17cc3bb8ca10c36 0xb3c37286e105ae))))) (q (q (q (q (w 0x141c53c87ef13c6 0x30c53f4a798d92 0x1ac3bd891c9633 0xb92035c08f120e) (w 0xb9604789071232 0x1a1437c859f17b1 0xb9414682890cfe 0x241c03586a901ee)) (q (w 0x3dc53f42e5811e 0x1ac67cc6a91777 0x317269fc08f120e 0x1a14231828f19fe) (w 0x1bcc6a0ca0f0906 0x1aa407b82e51a7e 0xb96047890700d6 0x3dc34283210519))) (q (q (w 0x167434346f38d52 0x1aa407b8273051e 0x2f641f2853909d6 0x283c0c582e50302) (w 0x23c483806b0de6 0x2bd43348d008b3b 0x165c1ab85c08de7 0x21a4216857c941f)) (q (w 0x28e464e88cd02ea 0x248436486e5109e 0xb9448f868b0592 0x1aa42ce86c1123a) (w 0x244c047890700d6 0x13dc6a042e58316 0x241c03586a901ee 0xb9469f459d811e)))) (q (q (q (w 0x1cc09342e58b3a 0x27fc63e87c10b3b 0x23c483806b01ee 0x49a63ec2e5121a) (w 0xa3c2ce87c1005a 0x243463e868508c6 0x1ac07b86a905ca 0x22b2035c08f120e)) (q (w 0x1414283891f05f2 0x244c03584c3121e 0x2c6c375408f8316 0x11d4014872685cb) (w 0xa9c3e5878f08e2 0x15dc08981150fde 0x5dc466854b1a02 0x1a3408c890911d2))) (q (q (w 0x1abc261890f08aa 0x247413f84b71222 0x62c489806b099a 0x23e0358123011e) (w 0x244c17cc54b1a79 0x29a2cec4b71222 0x1f2c58a40a78826 0x6042bb88ad0fde)) (q (w 0x244422a89130b3a 0x241c261890f096e 0x31f60c088ac8b3b 0x243c047859d0a0e) (w 0x1ac0c589130986 0x241c0918c4e811f 0x27743f787cb162a 0x10ac2bd87ed13ea)))))) (q (q (q (q (q (w 0xbfc18688cd0aa2 0x196c383459d9242 0x175c35586bb1a7b 0x167448784c5123a) (w 0x1fb43f889f5152e 0x233449085510af6 0x167621582ff061a 0x34743f6865b1911)) (q (w 0x313a644c42b0af6 0x347269fc90714a6 0x34fc3478b2d0d5e 0x1314256891d1222) (w 0x198c35d4d4188d6 0x1fc43e58a97162a 0x241c69085730fde 0x10ac2eb868d0522))) (q (q (w 0x350448785070b3a 0x15ca6a1c913121a 0x2c543e587ef165a 0x244422a8291120e) (w 0x141c6a1891d0972 0x22b42ce8d41121e 0x2434215806b0302 0x16760c58913011e)) (q (w 0x29e26a0c291120d 0x1e4434889210d66 0x244448787930f2a 0x1adc25c84c50556) (w 0x46448b890911d2 0x244c2ce891f00d6 0x154464442ab8316 0xc3446689210d56)))) (q (q (q (w 0xb546a0479185fe 0x2a5c35d86610dca 0x1a2c3f787f113c6 0x24742eb87910afa) (w 0x2434215850d0556 0x244c2ce891f011e 0x2af449042ab8316 0x1a642cb85a10be2)) (q (w 0x11c44e98339122a 0x1fb43e589e313be 0x1a4428285730fde 0xaac63e459d88aa) (w 0xbe617c89108557 0x16743c8c42d1a49 0x1e5634b86be8b3b 0x243c17c859d123e))) (q (q (w 0x12e4262871b1222 0xd4c437849685f3 0x165c2d085a308fa 0x1aec2e889150bfa) (w 0x10b42bd87f1152e 0x62413f868f10d2 0xbe448e86a11a7e 0x9cc5fd459d88d6)) (q (w 0x23343528d19120e 0x48c0c08177115a 0x133c2ce891f1232 0xbe448e89110d5e) (w 0x23c48682ab1236 0x16760c5891300d6 0x2a02437c6a90519 0xa52529c90714a6))))) (q (q (q (q (w 0xb545294a798b56 0x1fbc4f186e50592 0x604456850d0ae6 0x248434586c90f22) (w 0x24742ce8715123e 0x246c17c84cf08d6 0x1ac047890d0556 0x274a267c18b1226)) (q (w 0x20040d9859d9746 0xbfc419829b13be 0x1abc3458bc50d76 0x28ba3c8c35d0ba2) (w 0xce414b86790d06 0x10b46848a4505fe 0x21a4483850701b2 0x6040c48c4f115a))) (q (q (w 0x294e17c891d0246 0x9e46578cc10649 0x321c4084a81852e 0xf4c20d838f0bf2) (w 0x278c51c86e10ae6 0x215c42e82010f96 0xc1c5e289d703fe 0x141434682ff0616)) (q (w 0x6b42d1438f8d92 0x1ef40e586010f82 0xa6c48c85d1122a 0x1aec59388349023) (w 0x1a0c13d89071022 0xe3c14b82910cf2 0x242448c8a53123e 0x12b4487868d122e)))) (q (q (q (w 0x1aac48d82f9123a 0xbe448e84cf1242 0x23c48682ab1236 0x34840c5891300d6) (w 0x1882035c18b1226 0x170a047c5f9076a 0x33ba155c5c1016e 0xbe64e986131616)) (q (w 0x168a1c7ccdd0d75 0x165c39c43b58b2e 0x204635989d6899f 0x27624f5c23713d5) (w 0xd242414a538d6a 0x2e8e0e58b9a964f 0x2fee2f884190ca5 0x241a63ec6bd1221))) (q (q (w 0x1ac44582a310a6 0x274c63e890e990f 0x22b263ec65f0d22 0x1414286890f190e) (w 0x32265838576990f 0x3134660cb8d0521 0x222c15189071232 0xbfc64a4cef80d6)) (q (w 0x247c6438aea9a13 0x10a42fc4aeb99de 0x5740a64d198c66 0xf7453f80af0186) (w 0x21a468c85f90d4e 0x222c151890704ce 0x2be319891b00d6 0x112c48685d1011d))))))) (q (q (q (q (q (q (w 0x92c0578651031e 0x18cc0ad81451236 0x203435d830505b2 0x1e043ce88150f32) (w 0x1cb43b18749152e 0xab43fc87f10e96 0x2bd42bb85f10412 0x1c0c114861113d2)) (q (w 0x1a2c6438aeb13ae 0x23a4677891f0d92 0x1aac151856f122e 0x1ac445891d1242) (w 0x1a2c6438af4811f 0xb24176891f0d92 0x24741518907011e 0x23e490806b1116))) (q (q (w 0xaaa057c71b0d7d 0x184c48a815d8b2e 0x1844057891b0497 0xaa63c782a885b3) (w 0x9cc6118b8d052d 0x1b2457a82c91232 0x18ce04789071242 0x186448d871b1501)) (q (w 0x11cc22b83d914c6 0x1f2c484891908ea 0x27a410485770fde 0x23a448b86c915ea) (w 0x1b2416c8cc28f03 0x243c34d8921011e 0x275c68482290f02 0x1fb44fa808f1986)))) (q (q (q (w 0x2bd414182cd0aee 0xb6631989210d92 0x24443c0c7e9121d 0xb6433186b308ea) (w 0x23c57a86330506 0x1b242bb87ef0f96 0x31f448642d99242 0x184c48d871b19c6)) (q (w 0x243c308815d122a 0xb6432c86911986 0x277c04789210d92 0x247a16cc5770fda) (w 0xb6604782d916b2 0x1cc2319c6190e05 0xedc459810b0222 0x10043cb478f8f76))) (q (q (w 0x277c30c83590803 0x1a6c268479793ea 0x16d23ccc6bf0d8a 0x1ac45bb480d9456) (w 0x247c282878090d3 0x92a3c0cb1d0e22 0x1fb44fa87030c22 0x246c364842b0af6)) (q (w 0x92e388871b123e 0xe142b7806b0f31 0x1e0448886b30496 0x92e490808f05b2) (w 0x23a3c0c69916a9 0x338c48747998f2a 0x23c3cc891f0a0a 0x1e66125890d05b2))))) (q (q (q (q (w 0x247c2828ad1121d 0x92c48687990e22 0x18e2047c08f05b2 0x92e309886914aa) (w 0x84216cc45f0901 0x12d436147998d66 0xaa63ba82a8921f 0x1a1402884a51659)) (q (w 0x28ae29f82970536 0x50a52ac30d1a3d 0xf0c540c16f02e6 0x12d40e683810466) (w 0x9ec252849f016e 0xa5c14d868504f2 0x24845968551119a 0x23c29f8a551456))) (q (q (w 0x241c52a82908467 0x23c119891d0546 0x2caa047c06b1116 0x12ec59342338976) (w 0x28ae48c8bae919b 0x125a52ac10f1785 0x111c32b4aeb8a4a 0x5260a48166964f)) (q (w 0x1a9c5158cc11689 0xb544fc4a2b9232 0x27e634a86c90a26 0x24740478ae51225) (w 0x222c51589070546 0xbd45a4406b80d6 0x150422d8d00811f 0x279437542f589f6)))) (q (q (q (w 0x28ae28485f3164a 0x1212595c5970d0d 0x311a596c481006e 0x11ca5bbc5050d22) (w 0x5725c6c0cd0a0e 0x25343848baf8c22 0xbe658582f910ba 0x1bea5e1c6a50909)) (q (w 0xd2c2414c478d3e 0x175c36b4c7d81f6 0x24f2643c3290656 0x1d040494cef8692) (w 0x34261b785c08e83 0xe5268cc1a70511 0x1a7c37b4c6598ca 0x441934d1f8bfa))) (q (q (w 0x84c0d84d21802e 0x34fe17984969a4b 0x332a6a0c085024d 0x25244588ccb8a0e) (w 0x350e4a0818b0302 0x288a6a2c2f30df5 0xbc437c4d478186 0x127c20784a09a93)) (q (w 0x3536255849e9a97 0x353e250840f0ad9 0x121a6a8c4c519f9 0x49a6a9c48507ca) (w 0x19c4844d558186 0xca419586d69aaf 0x353622f8d4c8daf 0x11da508ca1116ed)))))) (q (q (q (q (q (w 0xca4196869501a6 0x2846508895e9ab3 0x79a6adc3490b41 0x1a9455d4d5d80e2) (w 0x357e3508c2e9577 0x2dd26b0c45f0952 0x117c25686a101e2 0x321c2eb87b496eb)) (q (w 0x358e21c83b28f6b 0x21b26b2c2ed1a31 0xddc1d74d67885a 0xaf615e8c469ad3) (w 0x17f4623c2630cad 0x256607189589ad7 0x34826b6c4630909 0x17f46494d21802a))) (q (q (w 0x34864a88d209927 0x183a424c07d1091 0x118c55d4d6f842e 0x35ce2cb85a69ae3) (w 0x290254ec5631539 0x319435d4a418e2e 0x2f32632c3290656 0x15946904bcd8d3e)) (q (w 0xd241d44d758ac6 0x35e604283b09aef 0x1bda563c6a1158d 0xf8c2408d7b8cfa) (w 0x127a6bec6a107be 0x3941934d7f88ca 0x360e38c86c49b03 0x24f2360c4b50d81)))) (q (q (q (w 0xcac266848f05f2 0x334217cc549065a 0x10ac4e985cd13c2 0x16d24f0c32d127a) (w 0x184c2e68cd116c6 0x361649e832f0656 0x36026c3ca1f0e11 0x10343274d8181ea)) (q (w 0x10e46bb4d898cae 0x189c3274d7786da 0x363603983c09b17 0xc9a6c7c4ad1701) (w 0x15da6c8c07100f6 0x2aac2384d938a96 0x332c4a04d958a0a 0xb661a482d89997))) (q (q (w 0x34845d28d8d075d 0x2eaa6c6c95118e2 0xeca6cbc4e3010a 0x1f2c3f78d97198e) (w 0x2504283869508f2 0x30c07080e51162 0x9ec4ac80c11246 0x13c46ba83271292)) (q (w 0x119424f8c7f0a7e 0x2566194832d1b1a 0xa5c0b6c16d0ad9 0x119c24f83bd0772) (w 0x10fc1ba832704f6 0x25664ac83b3075e 0xc9c13d846719d5 0x25664ac808500e6))))) (q (q (q (q (w 0x10fc6908d751afd 0x348429f8d7e998f 0x169428383e3148a 0x3d401a88b11282) (w 0x252409380c301da 0xebc20c8409198e 0xca44ac807d0766 0x2eb2076cac912b6)) (q (w 0xde42d383270352 0x19dc340846706f6 0x257a4acc49f0946 0x20d42fe87cb16ee) (w 0x1ed4522c6bb12ae 0x25044a6868d0ba2 0x1a0422f85a10b82 0x258c25086ab0cee))) (q (q (w 0x35d420a840f1292 0x24f4564895b12b2 0x5fc436495981da 0xe44399842d1162) (w 0x1aec41e8b2f1472 0x2eb634683290656 0xa6414d82791505 0x24240e081e503ce)) (q (w 0x25442e885dd129a 0x25043528480998f 0x25244b186ab175a 0x127c29f8d7509ce) (w 0x331c4ac8d2108ca 0x2b244ad80ed127a 0x2524686895e92b3 0x22c429f85230a56)))) (q (q (q (w 0x3c424f89230902 0x117c5f186a5090e 0x35d634085a099d7 0x20d43e58d5508ed) (w 0x1a34194832d0d76 0x331c4ac8ceb1282 0x3b449e8ac912b6 0x33ae355896292b3)) (q (w 0x2566564895b12b2 0xa5a6c6ca171245 0x19ec3418bcd0626 0x255c62985fd0b42) (w 0x2422629c95f0d3e 0x9ec6cbc2a11b22 0x366614882971246 0x1544383865b18c9))) (q (q (w 0xc3446889630d56 0x1eb44fa8d9905fe 0x31960298c870bae 0x16942ee81a31211) (w 0x258c3008551178a 0xc2c18388d103fe 0x321e4a882ff061a 0x12c2d3802d064d)) (q (w 0xa6c33c868304f6 0x255c6298c87052e 0x38c42a4c5398ca 0x9ec14c48558d4e) (w 0x24240e08d9118cb 0x321e2e885dd129a 0x119c14c81c119e5 0x25246ab8d9104f6)))))))) (q (q (q (q (q (q (q (w 0x3b449e895918a6 0x1682076cac912b6 0x19dc34085a71a4a 0x33ce22383b292b3) (w 0x14e26abc54912c5 0x313c24185a107d6 0x2f6407b868108c2 0x332c35382730e02)) (q (w 0x22c424787d70f96 0x9cc35387011aae 0x3b44a2832d0656 0x5dc4684ccb9292) (w 0x3645118d998a96 0x3b44a283290656 0x3b46cc89449447 0x366e0c088b09b33))) (q (q (w 0x1abc66589231446 0x288e07689451292 0xcac24184f71465 0x3b44a286af065a) (w 0x36740728d969b3b 0x25143578ccb1246 0x25044a48d9901da 0xecc49e4a239446)) (q (w 0x21b42bd8419085a 0x277c3f68a230312 0xcac4a48d99091e 0x3b44a286af065a) (w 0x7040f240ed8316 0x332e0728d709447 0x2f6424186f51ae9 0x248c13980f7051a)))) (q (q (q (w 0x1a34347895f1282 0x3b607686890d16 0x3b60768ac912b5 0xa6a39bc73719a1) (w 0x1a3435d4d978636 0x350e3e58d429b33 0x367e35d8d9d906a 0x12e44a286b312c5)) (q (w 0x33ac4ad4da181da 0x19c4a44da19b42 0x28be34f8a2e9b47 0x1ef44ab82ff05f1) (w 0x1afc15582130c86 0x133c2d38949128a 0x254434c84cb0972 0x258c2cb8da101da))) (q (q (w 0x7042ec890885f3 0x17f42e186bb12ae 0x1c1c4af86110cb6 0x20cc42e88110e12) (w 0x2bfc2a489df1616 0x36962cb832d0656 0x314c3da8cc71489 0x12dc4a0893d0d1a)) (q (w 0x3b46d28945095a 0xbe44ad89631b42 0x156c0bc88d08f6b 0x321c6634a45978a) (w 0x23440ba886c990f 0x123c668855b085e 0x20cc41e89df165e 0x257c2fe89570d76))))) (q (q (q (q (w 0x24f43468c87148a 0x12fc26489451282 0xbfc3da89490966 0xcb44a8832b0f7a) (w 0x256c4b18da101da 0x16842d3821305f2 0x331c55547b58b2e 0x252449e8b7718a6)) (q (w 0x368407684b3096e 0x257c35289410d12 0xbe44ad87b50d3e 0x1f740c188b085f3) (w 0xbe44a282c51292 0x257c4a089230d92 0x1ed434f86a50d4e 0xbe64b185ad0656))) (q (q (w 0x11ac2e88d9d1b31 0x1a3c6c647b58d1a 0x20cc2dc86bb0366 0xcac3ed89df100e) (w 0x355c24748d1865e 0x1744196832b11a2 0x2916634829a91a3 0x12b44a488d11289)) (q (w 0x1ed63da8941097e 0x277c468caff12c5 0xcb419586bb1066 0xcac4684aab8d1a) (w 0x350c3eb48d1865a 0x25144a0868d11a2 0x132425b84c31292 0x368407687b5127a)))) (q (q (q (w 0x255a3dac2f9129a 0x2c742e68c538e36 0x2d5450888d0998f 0x355c4f04a118d32) (w 0x25144a08a1112ae 0x12e426684c51292 0x25343da895b0996 0x1aea076c0ed05f2)) (q (w 0x1a8424042f998de 0x70414c47b58a4a 0x31741ce8ba49423 0x349a5aaccff024e) (w 0x15b267fc04b009a 0x1a0c14c4d43877a 0x36364ef848e9aaf 0x21b4286842d0e6d))) (q (q (w 0x6040c489491162 0x3b41a4893d0316 0x24f4567895b190e 0x313a39bc0ed0692) (w 0x1474690486d81ee 0x12842428d53081e 0x1a84256845f093e 0x2522690c73712be)) (q (w 0xcac57f8d9d8316 0x359c4a44da1865a 0x62c49e8cd10312 0x12846908d8106ea) (w 0x36844a284ad08be 0x20cc41e89df165e 0x248c34786ab0d76 0x258c39b895f10da)))))) (q (q (q (q (q (w 0x34846a8895a9a43 0x33ba39bc73712be 0x3b4567895b190e 0x1e044ab47378e6e) (w 0x1b5e5bb86d712be 0x23444afcb211291 0x1cdc36b894091a3 0x1f6c3e587b312be)) (q (w 0x1b5e49e88d10fae 0x2db436b88471289 0x176c51189088daf 0xe42d1864312ae) (w 0x7fa321c597005e 0xa6414d8279046e 0x23464a881c10346 0x234448485db18a5))) (q (q (w 0x190c1aa83e70b46 0x1a640ae85970d7e 0x252449e8cc7129a 0x1b5c56484cb099a) (w 0x2eb2321c73701da 0x2cbc2388cd10ae2 0x1aec41a883d0f96 0x25043468329065a)) (q (w 0x256c49e8c870e6e 0x256c67585718c86 0x13dc37f46d78c86 0x138c3428b54927b) (w 0x2bfc0618945096e 0x20cc3e589df08ee 0xca4196832b106a 0x190c4ad868d01da)))) (q (q (q (w 0x1f524afc7371282 0xa844ab89230c4a 0x1aac4af86bb0bb2 0x1a344a886d712c6) (w 0x190c4ad87371282 0x49c2a48d468daf 0xe6c1b9839d128a 0xca419586ab0ae2)) (q (w 0x256c39b894101da 0x1b5c2e089630c86 0x2ec21cdcda30b2e 0xe6c15089230d4e) (w 0xe6e321895b12a2 0x234413d8d9103c9 0x24240e085c30532 0xa3a1cdc5970736))) (q (q (w 0x367a1cec2730d4e 0x1cdc4a0868d0ba6 0x1b5e321895b0d5a 0x1a9c0d380e3051d) (w 0x258c15f8d9a8fab 0xc9c13d87d51246 0x172c4ab8ab1037e 0x1cdc4a0832b1556)) (q (w 0x15c404280ed069a 0x2424321895b0d5a 0x1f561cd894d0dae 0x127c458853f0e65) (w 0x6fc193846701c2 0x1aec2e589571562 0x11dc3e587ef106a 0x251425b81270186))))) (q (q (q (q (w 0x15c41a680850faa 0x1a340768329065a 0x256c35687371282 0x253436b89090c86) (w 0x302070cd9d0736 0xb1a076c4690272 0x69c1ce41398276 0x4400b87c48277)) (q (w 0x32fa163c983002a 0xc9e251849f06fa 0xa2a1cdc22f0c59 0x293a234c1a704ea) (w 0x1341c14571849a 0x190e1d483b30822 0x1b5e2838b1f1629 0x1a4428286c913d1))) (q (q (w 0x1f5601c81b08e6f 0x16d42dc8225036d 0x23462cb8a349163 0x1414484c6c91985) (w 0x257e2e68d329283 0x293e1798715092d 0x2aae06480db0e61 0x4400a80170ff9)) (q (w 0x119454e4b1f913e 0x10fc00a4a9d8a36 0x175c4d74b55886e 0x302c37b4b778ba2) (w 0xac0ef4bad8df6 0x1a9416c4bb1806a 0x1b2416a8ab685b3 0x302e16986e4956f)))) (q (q (q (w 0xda2523c523148d 0x10ac6424c5387ea 0x32fe1858cd2990f 0x331e5c788fd0b79) (w 0x3302668c5510aed 0x3306663828b11fa 0x64c35a835d0b71 0x9cc6604cc7832e)) (q (w 0x184c2db4cc18d4e 0x1aa407f890a99d7 0x33be0d38c4c9217 0x184c35d8c6f0b6d) (w 0x34861858a8a98df 0x2ea2116c22d03c1 0x1e8c40b4d33838e 0x28fe51f8492902f))) (q (q (w 0xa3a663c2f9198d 0x6ac5af4d478d0a 0x117c2548aba9acf 0x36462cb8c589b03) (w 0x1c4447f8c6f1201 0x31be0cb81930e2a 0x219a6cdc3d90721 0x8e4130863f0862)) (q (w 0x36760cf81e090cf 0xd52385c70b0b6d 0x2ebc47c4d9f87ce 0x33aa6d0c70310d2) (w 0x1c0a675c1970326 0x122a6d1c6c90a92 0xb742344da58a0a 0xb5445542dd8d4e))))))) (q (q (q (q (q (q (w 0x65406180f1050a 0x330447586930322 0x36a62618aba9b4f 0x23cc3c38da711e2) (w 0x2afe55f84849b57 0x23ac349869b098a 0x1e1c6d389e31982 0x1a4c3528abe9b5b)) (q (w 0x369c4f18cc111d6 0x175c2fc4abf8f0e 0x203c20d85471a1e 0x37c3a6874f0ee6) (w 0x2afc25f88f70a1a 0x240437186e507b6 0x2400282851b5a 0x23ec47681eb0322))) (q (q (w 0x116c4f1878711e6 0x19c42298dab0232 0x65c66088eb0d26 0x10441bf4005832a) (w 0x9ec3dc40098b86 0x331a06fc29900f6 0x60445541eb8ba2 0x23ac00282d507b7)) (q (w 0x28746d040059982 0x184431c44bf8ae6 0x23e442d815d104a 0x12fc36f824b1b42) (w 0x32ac244424b8a92 0xa1427b80c3023a 0x1e1c0c8824b097e 0x23ac349867108a6)))) (q (q (q (w 0x1a6c0ca81971982 0x79a125c5490856 0x10441bf839b17aa 0x5742cb81c111a2) (w 0x123412585cd11f2 0x241438d88ff070a 0x23ac14f88e90d7e 0x23da0aec69b1982)) (q (w 0x1a6c361815d097a 0x57456888f082bb 0xd24352848882bb 0x260048a348497) (w 0x5742fcc2a31201 0x222466088eb11e6 0xa8c4444005800a 0x1d3e364890482bb))) (q (q (w 0x7a23c3c1a103d1 0x1d3c002480f8352 0x232c68b88aa800b 0x62c0bb818111ee) (w 0x222455fccc111d6 0x32ae66088eb0546 0x1a6c0574cc7920a 0x36864798cc71202)) (q (w 0x10ac3f785490af5 0x1a6c36184bd11ee 0x24040028ad111e2 0x368447f88f3198e) (w 0xa7c4754005920a 0x9e414a4cc79982 0x22ac2a58d0a9b43 0x5dc0c088f71196))))) (q (q (q (q (w 0x1466088eb0316 0x3642898b7e9b4f 0x1a4c0c8819505aa 0x2c725bfccc111d6) (w 0xd5c4684dab8e36 0x14144c088f69b5b 0x115434987c908ea 0x36be66088eb01a6)) (q (w 0x1a646d7874f1055 0x11543498197032a 0x369c4448cc111d6 0x369c44485f9000a) (w 0x23aa002ccc111d6 0x347a2fcccc10546 0x62c444474f8e26 0xa844744da78bf2))) (q (q (w 0x30ce2818c329b5f 0x369c47b8b1507b5 0x23ac22a85f91112 0x1cca2fcc9011982) (w 0x5dc47b88cb0a96 0x22240c088ab0316 0x1fbc66088eb0546 0x17e648085f90f96)) (q (w 0x1c4400289030f2a 0x17e600289030bf2 0x17e447986a10d7d 0x240c38880051206) (w 0x14742404da7800a 0xe0c0068015127e 0x332c1d783b30812 0x23c426180850692)))) (q (q (q (w 0x123447e85ad03d6 0x240c2fc88f30d42 0xa84474868f000a 0x369c48082a31112) (w 0x1ee26d8ccc111d6 0x332c1bb8acd0352 0x15c26d9c5970986 0xdfc58b8d5d04f2)) (q (w 0x7042e184111b66 0x36ce47e88d10b2e 0x23c42618d75185d 0x36c40f5834f0c0e) (w 0x1a842468db311f2 0x1448185f911e6 0x222415088e90d1e 0x23ac6d389010546))) (q (q (w 0x33ac48240059982 0x79c6ae80de83d7 0x241206fc2630382 0xa6a002c0050d66) (w 0x1fa447a45f98382 0x211c4444c2f800a 0x2e4c185829a9abb 0x70451a82ab1b4f)) (q (w 0x1e7c6284db18b2e 0x201c2a88ca110b6 0x20842db84bf0be6 0x7bc0f681970326) (w 0x23ac34a88fb11da 0x23cc28286c91982 0x36ac47f8613185e 0x36c447c85cd0d62)))))) (q (q (q (q (w 0x23c448289030856 0x12c425a871111ee 0x1447a86c30d7e 0x331c4748dab11fe) (w 0x1447a8d5d0d32 0x65e2cb8a368327 0xa144338c8d0e11 0x201c39d881f10b6)) (q (w 0x7ac309880b1002 0x6440ca819711f2 0x1aac09380c30d1e 0x23dc0bb88cb0aa2) (w 0x23d448280850316 0x23ac15088e9000a 0x6460c989011982 0x6442e5819711f1))) (q (q (w 0x330447582a111d2 0x64c480800511ea 0x16ac185862c8323 0x349c14c829b06f2) (w 0xbe467541958382 0x2414355819511f2 0x23c42eb82a111d2 0x1447a88ff0322)) (q (w 0x23ac0c989010d1e 0x103431741919982 0x180c0f5c64f0cae 0x23f4185830703fe) (w 0xa6c0dc8c0283db 0x98c06f81ed064a 0x23ac47e82a111d2 0x37e0c989011982)))) (q (q (q (w 0x1aac48241918322 0xd520f6c1931202 0x141c2be41ef8072 0x20f451c81811156) (w 0x23fc2eb842b0d76 0x23dc66088eb0d1e 0x12b447981ed0966 0x1447a84b711e2)) (q (w 0x37c0c881931202 0x23ac0c9890102ba 0x12dc27140df9982 0x7b634786ba8323) (w 0x240465580df1205 0xf6a06fc9050326 0xb43dc42f996fe 0xa640f381e104f6))) (q (q (w 0x23d446881c106fa 0xde42e1839b000a 0x23e42cb88d10382 0x23fc35585d718de) (w 0x37c3478715120a 0x12dc47882a111d2 0x64c48082a31112 0x1447a8cc111d6)) (w 0x7b7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712739),(4,69823804974946434319433862),(5,14794586003383372529668),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(34,108203214755541699262603271),(51,1843241),(53,1376296),(71,134152566710429),(78,887303695062114436),(79,17613853160286055090968586459025743899),(83,896311993962717318),(87,16712106225),(91,1121523314164293729),(92,130869245464505973024653331),(111,2097187),(112,1253443),(115,139100368904339),(118,986386185466314899),(124,139100368904325),(154,117108659953811),(155,1139531116677685405),(156,75564874335441879278280851),(157,12148088980),(164,708130115659372115451963482134),(174,83571004317731),(175,703178657696796512912113115156),(182,1008928926708908223),(200,1040449725517078681),(201,2039843),(202,1080990918659203241),(203,127008023060649),(206,1315075283132653572),(219,1324083581899038726),(222,8634116660276118233255),(226,81304430810679363213336642),(245,9445818463007295275182),(246,1693419988264484917),(247,954875284611965093),(248,14794766160564486242338),(264,292188911588520833979833827348),(271,14093884494344268161071),(278,860283747437953188),(281,9003024538846994514121),(293,990909030104375444),(296,128655344148625),(301,123314603042287727034376258),(312,1819486138784964626),(318,9335151503865355395219),(324,103366241058964),(328,1556661),(340,297137649283476309473445183528),(341,1121527164602957921),(346,1270082716897075218),(347,124826092160020613624643610),(350,9445872513898734117019),(351,38386973832974677473402909),(353,1099002567986733211),(354,314474552673922235021151223861),(355,981901280825409620),(359,14020088509750529450013),(364,990910679707459785),(366,12550840489),(367,128655545450653),(369,314474553079800153585719427120),(370,37783211994024354570174524),(371,1139539361270186141),(375,287229897544375161693055123464),(378,4612217496515839189014),(380,84121028829219),(382,1135011022027219100),(391,128655679651999),(403,1040453574210543748),(408,108311694327940),(409,109411205955716),(410,116008275722372),(411,124804368744580),(416,1459208065542299652),(417,7969952819276588228756),(419,7969930301278451204229),(426,954875284611965060),(435,12027664488512367419431),(436,12027736546106405347334),(437,12027736550504854511622),(447,963883583378350214),(448,1035941177416278150),(449,1035945575865442438),(455,36574359997418665878995036),(461,131957436039345),(462,12148048020),(474,134156258173092),(475,15053020595190753755202),(477,112709740839044),(480,113809252466820),(483,120406322233476),(485,224307217981506),(493,16980320291),(510,886471457954358396583274094671),(512,68629144009654251201440942259461283910),(513,103915996545052),(514,968384434159108228),(515,128452427041132916653998094),(537,2271892346101135253292025345753104),(564,1098981675722252457),(569,1531274456545656852),(573,35062427851552446051024916),(577,990910679573102740),(581,12544308438262644121620),(584,1540282755446259734),(587,1153060608667254972),(588,2007230),(615,136905037242564),(623,1585320401255923739),(625,1040450275608510665),(626,129661795582611912733114394),(667,1135030266232471708),(670,3088737),(679,1585320400517718047),(688,2555846082063747991168796903096350),(696,128655344148649),(704,123709488251078),(706,9335178535359395651772),(714,222108194725954),(718,59489889687644719326842746525016703014),(722,15839297700),(725,130857387319462),(734,128655545508014),(735,131404995559591),(764,15503704233),(765,1639378441399271468),(775,1135039063399170220),(783,2576140873485644109582156943425570),(784,13503521126143398363182),(789,131957436235982),(790,131957436039342),(791,131407076245678),(793,115457101795695841719861327),(801,72241804197143180798927044),(804,12950091770787864870978),(824,126035018231867610875183154),(862,140754200223957),(864,1153058410180829385),(875,3579091735399373381661),(876,138555311210682),(884,103065538357668497993728060),(886,77682819061743790233108658),(889,2535593389368158013301776670228502),(894,12618009843414641926169),(896,1098977826827378841),(900,1720444884026638398),(901,2576158206762330919680454995460134),(913,188188649182078803550041849860),(914,14351864145614343290884),(915,14499438098204019703812),(916,14647012050793696116740),(917,11400650838089163833364),(918,14352044302795457003554),(919,14942159955973048942596),(920,15089733908562725355524),(921,1585320401457291293),(922,4685909894469455069254),(923,4686036004055785652309),(924,136905037201604),(925,3547445),(926,3579091736498750930966),(927,3252489),(928,14315015698960621871108),(929,3350797),(930,3318031),(931,3350799),(932,3547409),(933,14499618255385133416482),(935,1139548160853287132),(936,3350807),(939,2892057),(940,257515709381291290243394338824),(941,3547417),(943,3350811),(944,2892061),(945,3547421),(946,14130714927699528908848),(947,3547423),(948,3252517),(950,3252519),(951,3350823),(952,3547433),(953,14352044320389790793794),(954,14499618272979467206722),(955,14610298719827390726178),(956,14794766178158820032578),(957,16711876789),(958,15089914065743839068194),(960,16980582641),(961,14942340130748496445506),(962,3137845),(963,792728653515522181),(964,99517748904069),(965,1126004373065261210),(966,9002984003701568995476),(967,31240913386210107012429784649009799789119212298244),(968,38388007003775089754431561),(970,17181942009),(971,1022576860013884418400430186569),(972,314471832295657678928018063380),(976,129202415255684),(977,3252551),(978,12618144956902162473030),(979,3285317),(981,218259904028738),(983,14020088509751603462227),(984,12581242475301330190396),(985,3481929),(986,9335065929974743187652),(987,126035018123768025208995866),(989,14610298737421724516418),(990,128658364154028),(991,80273342496875),(992,756685010740740136),(993,900800198816596040),(994,954843394345042004),(995,12433582936723997425730),(997,3416405),(998,1040441476293132328),(1000,314471832406338143370275766292),(1002,887308094182588581),(1004,103915996954748),(1006,4612235505416387600413),(1008,1134987379439861884),(1009,80273342496894),(1012,16711868629),(1013,1080944183911415920),(1018,136905574064329),(1019,963850593599782998),(1021,1035908187637710950),(1022,684627416702812184),(1023,1008886589873487968),(1024,3383655),(1026,3449191),(1027,3481959),(1030,103669742959008987713650758),(1031,96768365756549),(1032,14093884498192559169598),(1035,3006791),(1036,810728206269186100),(1038,15053047628335000698926),(1040,2576175539736601708340871393149008),(1042,3481969),(1043,657604719426961424),(1045,124826092412252981700476978),(1046,36574286151890077655572502),(1047,16711950537),(1048,72846304040972138493190279),(1051,37783396497497736975376444),(1052,102763306898245296610058260),(1056,8892344072205713875080),(1057,1117012568181407864),(1059,16711868569),(1060,8892344072204908175493),(1065,14295670941),(1066,99517144965267),(1076,14093884496544566927454),(1078,139102516584601),(1079,959370086871089300),(1096,8486403092793753395252),(1112,7261830582517546880698291272876038),(1113,65969876167093161302309371872576454660),(1126,1013430876733251732),(1128,15503769769),(1129,711649014467035166),(1143,8855473082259450224692),(1156,38388006990268139364401244),(1157,959366238378991749),(1159,136905573982409),(1170,12618117933655130808342),(1182,9335178535360133562461),(1183,116009819324548),(1184,38388006990268139364401237),(1185,77380144799411771899838671),(1187,130857387704489),(1189,1098981675319574661),(1191,2150145892881844370974053398265860),(1193,31435650392705809278074888),(1194,633901773675270397285614624942),(1196,950367285595668612),(1198,1116972980930379896),(1199,108203214796074095909396553),(1200,307042076882473917298936135724),(1202,12544276913065118244884),(1216,16712106209),(1257,12618036868861838114889),(1258,12618036870511105556559),(1259,14093884498194169839678),(1260,12618104422856248696854),(1261,940937193163764747767149928516),(1262,1720444882952806462),(1263,3383639),(1264,60450460408816211336028227),(1265,3416445),(1266,3121505),(1267,309521886338974382107604516944),(1268,37783433390988083753369692),(1269,16040476847),(1270,115457101795695841719935038),(1271,9445872508950932054229),(1272,1540282755446104086),(1273,38388006841633956014825497),(1274,3383679),(1275,3137917),(1276,314474553264204533479919493149),(1277,41209272804524322362035595350922215484),(1278,123709488226505),(1279,7969952822025367494789),(1280,119858781192347),(1281,1067452076055724084),(1282,134702322122872),(1283,141303955292256),(1284,138546787385374),(1285,977347095474798616),(1286,3137913),(1287,15973802055),(1288,15503605929),(1289,136347495694366),(1290,103367843513964111937658905),(1291,1482918),(1292,10268442654),(1293,2892119),(1294,3137889),(1295,210562987049040),(1296,2393611563732978195513216317554708),(1297,127004935749768),(1298,977365238222061640),(1299,111225640025578959729721392),(1300,141295700902008),(1301,37783212016542351700336700),(1302,35062427860563493932122132),(1303,139104396001476),(1304,1544788004811014224),(1305,35666890770370808653692998),(1306,127008761233577),(1308,3514721),(1309,139104932864216),(1310,3449173),(1311,945889557857612060775072587798),(1312,9335178535359395627189),(1313,1535780805556273232),(1314,14094060139679417548894),(1315,73752777004220180550230217),(1316,999917878962102407),(1317,86871686496284),(1318,689132662241525788),(1319,1139543212715376797),(1320,29319845686868234897358860),(1321,12618036868861838139414),(1322,38387859353252509715259417),(1323,136905640345652),(1324,1153060609002799292),(1325,1153060608666992819),(1326,139104663568468),(1327,139104663273524),(1328,689132665060360244),(1329,2150158270771006118241827568320546),(1330,139104663568436),(1331,11946762375),(1332,1098981675319402643),(1333,990910679572709509),(1334,1153060609606779061),(1335,136903694934214),(1336,12752068743),(1337,11342700679),(1338,1556627),(1339,16643973207),(1340,130857387409574),(1341,2007206),(1342,9335025395928627650708),(1343,134153036538004),(1344,67103426624814251013980302),(1345,1053947328648847525),(1346,977365239832690760),(1347,3579060210201847570461),(1348,1040442028197224580),(1349,12752117929),(1350,3514709),(1351,9297843613625530097688),(1352,98966314942516),(1353,116558500986964),(1354,117658012614742),(1355,3449209),(1356,299617157098853708131478446100),(1357,1728678),(1358,1139534415481462938),(1359,2105522),(1360,1153060609002946736),(1361,14905446625006743552034),(1362,1040442026653720711),(1363,131407076188334),(1364,9445872513899808129203),(1365,123615801299355078483943430),(1366,945889557857612051978509598742),(1367,85838345315539249942134796),(1368,132502493905032),(1369,972894631460675720),(1370,4686036011203080978492),(1371,114852638899398225428914205),(1372,16711876821),(1373,972894631594893460),(1374,14020097521899197530204),(1375,84121163374627),(1376,103065538353164898097922108),(1377,1099002567919771844),(1378,134155586904269),(1379,9335043411976606335181),(1380,2040024),(1381,1724931989905834064),(1382,124259109773476),(1383,16711852185),(1384,16711852233),(1385,9335151498367663227085),(1386,2271904730338006202848682145497134),(1387,3449175),(1388,3137879),(1389,14130737436900431904838),(1390,3449161),(1391,257520848090887012944982867976),(1392,13023869734385554604040),(1393,31435650401713008532832264),(1394,2040033),(1395,76171329727822176865321156),(1396,1556667),(1397,9445872506202488479932),(1398,9298240007366002417800),(1399,1139539361270243502),(1400,140754200232117),(1401,15385147574505182036028),(1402,37783433390982036238073916),(1403,37783433390982036103757884),(1404,76171182126843590505758853),(1405,1153058410180911319),(1406,140750106255527),(1407,12618144956902162448454),(1408,134155586797677),(1409,1139544861311606980),(1410,1099008066618564777),(1411,13023973340269748404286),(1412,1035937873579024425),(1413,3514711),(1414,262470492037476336092465086468),(1415,128654874362028),(1416,1126034062429536437),(1417,12544308442110800461844),(1418,12544222866021097578525),(1419,13356122247),(1420,134153036537877),(1421,209463475404880),(1422,2097401),(1423,981897982155882520),(1424,16711950489),(1425,37783433354950489835978772),(1426,1585329197751697481),(1427,9445818463006959935664),(1428,188572754493532),(1429,1126034062765080754),(1430,9003002018649834406021),(1431,3514697),(1432,1585329197751713809),(1433,810733700538114069),(1434,2576175540341064627155384631164976),(1435,14094388937636923261046),(1436,940937193163764738970586939412),(1437,5192893617573557321015804430975120),(1438,309521886338902317915691253780),(1439,114852565098911131373248581),(1440,277331515939624790701357154348),(1441,1458335),(1442,134153036538020),(1443,14020088509750529646652),(1444,134153036538029),(1445,99136086609449551411879944),(1446,99136086609449551411879961),(1447,102762974748764479068282900),(1448,3023201),(1449,1098977826827509908),(1450,8634089656273023344775),(1451,16980582644),(1452,2072825),(1453,900799097895395409),(1454,9335178535359059820717),(1455,139103388934308),(1456,14093884494344268267571),(1457,2941257),(1458,1482815),(1459,6896643234174050055772321172045844),(1460,1482911),(1461,1126034062429560979),(1462,16711753881),(1463,124259109470341),(1464,38388006841633956014825492),(1465,1585329197751713865),(1466,1139528917520195737),(1467,1080990362527146057),(1468,139104932782233),(1469,136905573867673),(1470,140754200109209),(1472,122060287959253),(1473,4612235510914549719069),(1474,117658012532766),(1475,12752167078),(1476,114852565098911132782338093),(1477,12544348966810663755796),(1478,12544222866020157857817),(1479,1482927),(1480,1040455769877504071),(1481,131957435981998),(1482,972894630654935133),(1483,140754200305877),(1484,16711950549),(1485,15503769766),(1486,16443228326),(1487,136905574064343),(1488,136904298913973),(1489,15503769735),(1490,118761685827731),(1491,140754200305865),(1492,15973802150),(1493,8486475169637500076200),(1494,633901773896676369865131942062),(1495,136904700715105),(1496,792726454291046533),(1497,123705258901528),(1498,108203399286036679835312198),(1499,114852565098911130903347229),(1500,127006345150639),(1501,1098995419684708505),(1502,299617157098853709230990049302),(1503,12544308441011691626564),(1504,1724945185656176744),(1505,990910679573217428),(1506,4686036011203080994878),(1507,1013431976781865170),(1508,123709958054101),(1509,1099002567047020653),(1510,1153060609606951100),(1511,8855473099851636269140),(1512,1035945576267300947),(1513,8855401035659521876039),(1514,127008760733831),(1515,37783396443445195127889940),(1516,7969952822025031950489),(1517,4464580491881843695638),(1518,1099002564899315845),(1519,124807187701924),(1520,124806717800596),(1521,968391031027835033),(1522,1067447680156934276),(1523,25942836127355921462632720756362311845709443399697),(1524,99135754491495030840434705),(1525,15503605895),(1526,1139548710138978476),(1527,11946500231),(1528,8523368653936024158343),(1529,1359935),(1530,516135),(1531,111225861386506744800010288),(1532,34897455272798138047227799558209602813957587583056),(1533,9445818464103182475345),(1534,8855121781692070961176),(1535,1585336894333083677),(1536,38388006850642804537008153),(1537,139103925936302),(1538,1153060609606910140),(1539,6641539505101927538740),(1540,12544348966810663952413),(1541,114852565098911131373051949),(1542,15973802182),(1543,73752444949314401467441285),(1544,1360031),(1545,1302567),(1546,4686035992510107918365),(1547,16711950551),(1548,136351522684969),(1549,136349642825769),(1550,1080973869852729385),(1551,1130537662727880868),(1552,14093884498192089202719),(1553,136901815607460),(1554,1585336894333083733),(1555,12818825246),(1556,314471832406347153318309511188),(1557,9445872510600199241915),(1558,65289669037080275546341511),(1560,119860593524862),(1561,1585329197751640141),(1562,115457101795695840444506143),(1563,10536337424),(1564,1585335794821406800),(1565,14314948152665208881180),(1566,1711436585663029340),(1567,9003002018100078518420),(1568,8117535783463566090397),(1569,14020088509750529458235),(1570,14093884496544902029359),(1571,1153054011597389993),(1572,1040453574143418569),(1573,122060220833993),(1574,16980025508),(1575,16980025492),(1577,12027736547755672788998),(1578,1720444884563615838),(1579,141295700902000),(1580,1071983720075550921),(1581,9003002018100078477460),(1582,108312969494662),(1583,99135754568056224505602065),(1584,127008023158985),(1585,38388007003775639711367199),(1586,1360019),(1587,73752592532275842887622813),(1588,14094172729670101811294),(1589,118761685827679),(1590,14610325770565971460142),(1591,636377649436780569850360422435),(1592,70730204196258027646017668),(1593,132506655146159),(1594,981902380337037398),(1595,140750106263727),(1596,140750106263711),(1597,31435650401713008532815880),(1598,8117540287063193264261),(1599,972895731106521223),(1600,118761685950662),(1601,122060220833990),(1602,31435650392705809278091272),(1603,34155991763780352061521928),(1604,38387896309796550080167998),(1605,140750106263615),(1607,8523368657784785150088),(1608,9150670547930928717944),(1609,9445872510601608528059),(1610,38388006990260992337477694),(1611,1134993975838253151),(1612,77380587633871627650302125),(1613,38388006981253793082736700),(1614,38388006981253792948256799),(1615,70730204155725630730969234),(1616,122408425186410819356295234),(1617,119688342092277903713206338),(1618,314471832406347149468475039769),(1619,9187577547977144311956),(1620,1909579574628024400),(1622,1585335794821480533),(1623,132506856145073),(1624,1040453574143295654),(1625,1040450275608510599),(1626,1873550777609060432),(1627,7859209291241918349444),(1628,1661881595122647120),(1629,972891882211819653),(1630,73752444949314404689027219),(1631,11946811561),(1632,1482787),(1633,38387896309803697107091548),(1634,38387896287281850679541852),(1636,14093884498194169970782),(1637,972894630990520467),(1638,12101960372664677203976),(1639,108203214755541699263078479),(1640,1585336894333091871),(1641,104465551450281),(1642,1896081971496255592),(1643,309521584107501464051801358396),(1644,1153058410180829337),(1645,12987016787982040137801),(1646,207264452165724),(1647,139100368904345),(1648,16712081624),(1649,140754200207561),(1650,1585320401457192977),(1651,9187451443338951557268),(1652,1040450275608436883),(1654,13872496543863466156105),(1655,16980025513),(1656,314471832406347149468475039764),(1657,8892344072204908527752),(1658,1153054009718317232),(1659,130870499888153826834022420),(1660,117110606307481),(1661,1715924790651093072),(1662,16980582616),(1663,118761685328007),(1664,35666890770370808653692950),(1665,314471832406347149468475236381),(1666,2576175540341175249067532026814493),(1667,1589837196835061864),(1668,1071983720075485385),(1669,4612122919273994035229),(1670,37783396443450693290205213),(1671,36574359997418665878995024),(1672,1728702),(1673,9445872513900344737965),(1674,4686035998008270037021),(1675,4686035998005518393373),(1676,103366241099924),(1677,1153060607593250989),(1678,36574359997423613681320009),(1679,1153060609606951132),(1680,1433769),(1681,13872496543863466238025),(1682,1067452079008948356),(1683,118761685827750),(1684,15089778950056423038980),(1685,7785431306752970793092),(1686,1035950523265114246),(1687,69521204589670402100879494),(1688,8486475169637500256390),(1689,15973802159),(1690,14093884491596093440062),(1691,34156213156237184021954608),(1692,299617157098853710880727277597),(1693,8486403086198965608488),(1694,14093884494345812033598),(1695,1153060608667254941),(1696,972888031773270164),(1697,1008928925903593630),(1698,9445872513900345000093),(1699,1098994319703179412),(1700,9445872513900345131181),(1701,118761685926095),(1702,136904097587413),(1703,67708074128179588696260766),(1704,139104932765849),(1705,9002984002601856114836),(1706,118757524570133),(1707,1859750),(1708,1531270607046877209),(1709,1099008066618826953),(1711,9335025395928628043977),(1712,1139528917520589001),(1713,8892303534860459868296),(1714,139100369002644),(1715,139103388999853),(1716,8523368650087397916807),(1717,1153060609002700969),(1718,9003002018649833898131),(1719,1135039063399170189),(1720,972894630990479507),(1721,134155922342052),(1722,134156258009284),(1723,8892303539259311775945),(1724,7969930299079226892441),(1725,9445872510601273245907),(1726,77380587498748243787522253),(1727,122060489294039),(1728,118211795820692),(1729,136905372737752),(1730,60450976985213066310975555),(1731,4685968444013859700798),(1732,1153054011597381808),(1733,9445818463005751771311),(1734,15237542081323005001798),(1735,122060220833945),(1736,130857387614409),(1737,1585320401323089951),(1738,2535600817613557656704286534025284),(1739,2105510),(1740,1693419988264484949),(1741,99135939067026007887781958),(1742,815248301188522150),(1743,1067469673342738564),(1744,12752216230),(1745,115457101809206640400670807),(1746,102763306875732796166021140),(1747,131957435981990),(1748,959382182840967316),(1749,2040049),(1750,15503532103),(1751,92367097339939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514247,get4 s2514247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc1ed82f91205 0x222400288f5095a 0x23ac0c989010546 0x172c63742f99982) (w 0x1c5447f819511f2 0x1447a8abf1206 0x37c66088eb0d1e 0x64c48086ab05f2)) (q (w 0x23ac0c9890102ba 0x24046d789051982 0x1666088eb0326 0x165206fc0e1111d) (w 0xcbc3d540e1865e 0x64e19783ca82bb 0x329a0cac3ef1add 0x356406f42f98d36))) (q (q (w 0xb6625482d8865f 0x33a21e5c4c31995 0x12ec42043db896e 0x12fe264883087df) (w 0x37a2cac6a918cd 0x1a9c04747ab8546 0x8ce3528232811f 0x324a3dcc3e11af9)) (q (w 0x1324424480b8d3e 0x21063518a409063 0x11a2424c4a91aed 0x14744f744698d4e) (w 0x22263588d8490cf 0x2582447c693156d 0x1abc54c48ab8bc2 0x23a63458ac09197)))) (q (q (q (w 0x1e5a41bc65f106d 0x1acc51f47978aae 0x23b63458cd691d7 0x40e081800f020d) (w 0x232a083c6b31b45 0x1a4c68248cb8d1a 0x1e5e20e879691e3 0x23ce48e808310fd)) (q (w 0x23d648e807512b9 0x23de5d2893f0941 0x1c2a47cc19f1899 0x140c1db470b8d62) (w 0x5c64f48fb89f2 0x23fe5848d3a91fb 0x195a391c0050e45 0x125a12fc60304be))) (q (q (w 0xf940f7490187ce 0x1abc35a89b09207 0x25861ae85b4920b 0x15f24f7c10b0925) (w 0x41251bc6bb0a7a 0x32da51fc013001a 0x5c40a14a4181fe 0x13fc238414382de)) (q (w 0x143988723076e 0x143c59f84709533 0x37255bc9e30f96 0x37600287250e9a) (w 0x2dba392c42d146d 0x69607b81a517c2 0xf1c19885390911 0x152c4cd474d8776))))) (q (q (q (q (w 0x15244734abf8aa2 0x7a255fcabf11b2 0x1a143a68071063a 0x1aa442a81a7051e) (w 0xbac17681a501ee 0x21c20d2c0f71a32 0x10ac218897104a2 0x10c4216897284a3)) (q (w 0x2b0633c8a108e9b 0x540088017104d 0x286c4ec487b90f6 0x2c2628285731437) (w 0x11d4239833f129d 0x1b7e00286df0be6 0x2cfe10e82250c7d 0x18ce33486630c65))) (q (q (w 0x18e431f82051155 0x2f8650f886896ff 0x1c22617c04d0945 0x154c38147658eca) (w 0x156c4754c518d9e 0x182437b4c67821e 0x19d4340848898df 0x15ec1e885768ceb)) (q (w 0x27e002809e991b 0x187a5f3c00517cd 0x14005461f800a 0x1c9e00287268017) (w 0x1cc24a7c005129d 0x143944731800a 0x1cbe002872e8e53 0x1df2551c0051545)))) (q (q (q (w 0x143bb477d800a 0x1cb6002872c8eef 0x7c23a5c0050e95 0x1445941f1800a) (w 0x298e0028a629167 0x2aaa3c7c0050f1d 0x106c5314005800a 0x19963328b609557)) (q (w 0x265a5b0c781132d 0x225a649c8a3095a 0x324e64984ab098a 0x1c464fc1bf03cd) (w 0x25ec25c8894994f 0x32de273856c9957 0x353a660c72f1545 0x324c6554cc78a3a))) (q (q (w 0x165c4a34cab8d6e 0xa640dc81fe9997 0x194266bc67f0daa 0x6da674c2130416) (w 0x34163bb8ceb8eda 0x18fa69dc4b11475 0x13e45164d4f8856 0x543ff4d598a82)) (q (w 0x35764d080170022 0x2c7a6b7c731076d 0x33526bbc5310a42 0x127a6bec7f10cbe) (w 0x17f432b4d8588ce 0x1bfc4524da3888e 0x24026d7c4f70a0a 0x1b4c29a43e587ca)))))) (q (q (q (q (q (w 0x2f2a480c6f9092e 0x1ff25e5c6830cf2 0x2a9655281e700fe 0x36c60f3802d03c1) (w 0x1aa554c67f1551 0x1ab44da4db39832 0x32c45b4db58d56 0x6b42d24db781a6)) (q (w 0x155c1ac848e9b73 0x140c94dbb8d56 0x1712002c35d06be 0x3720c9c1c306fa) (w 0x6e458741c3816a 0x35ba587c29b052e 0x130c2414dbd8676 0xeaa6dfc34b01ea))) (q (q (w 0x37061a584830056 0x1acc2ad810f0925 0x37160e085c89b87 0x371e4dc82631231) (w 0x19326e4c2a11231 0x372e2f485eb088e 0x30162f485ef1809 0xefc2d081ef0b45)) (q (w 0x27020f7c5ed0bd2 0x17a427b8505092e 0x17a43528d5a9b9b 0x1341bf4d5b8bda) (w 0x17b42f589469b9f 0xa945dd889e928f 0x17025ddc6a9137a 0x17b42f585c300a2)))) (q (q (q (w 0x374e6ad89709ba3 0xa3434380bd0f41 0x1a9c2f685ef1296 0x1eec3d183689bab) (w 0x5760ae87ba9baf 0x17a42f786a30df1 0x174c0d389189bb3 0x377634b86f89bb7)) (q (w 0xefc2f582671675 0x371a59dc5e9078a 0x12926e3c5cb0ba6 0x10c451b4ddf8cee) (w 0x378e15289189bc3 0x37724f6c6c913d9 0x7ba6eec5e90bde 0x1b141d28b3b097a))) (q (q (w 0x1c6c34c87390c9a 0xe962f685e90bd6 0x28da59dc0671675 0x35744608de58a0e) (w 0x1a341e483bf078a 0x373451b4de79306 0x260c3468de705d6 0x2cec6e58d5b1aba)) (q (w 0x168c32687d50832 0x17a42f581f70b42 0xf241e289190bda 0x2cee1d289bd077e) (w 0x28da6e5c2a11265 0x214c3ec88c10a1a 0xa8449981fb1776 0x2cea5ddc9bd085a))))) (q (q (q (q (w 0xe944de8dc70d5a 0xd245dd89709677 0x141458c84729777 0x20d43e58bbb1306) (w 0x1a2c19c87d50d76 0x35744e085a10b46 0x2cec38f8715063e 0x24642f685e903ee)) (q (w 0xf241e2826710f6 0x26f46e386ad077e 0x1a9c6e54b19874a 0x24641d289bd1632) (w 0x243e34c890e874b 0x7be34c87e903dd 0x94459a854918ea 0xf141df81fd0472))) (q (q (w 0x1c444e085cf0792 0x2c664e286130d62 0x141422a87cb08e1 0xce44c188570d22) (w 0x264c39c8d5b020e 0x27143098b19121e 0x17b42f487111382 0xa8414889329633)) (q (w 0x357458c8b3b937a 0xf241e283bf00ce 0xe944dc8919062e 0x2eee03389a09633) (w 0x2cee48c83171675 0x152459a8d5b04a1 0x7f411c86bd1326 0x37362a489409b97)))) (q (q (q (w 0x15444998b6911bd 0x94458f8b35053e 0x7f411c86c119b2 0x7f61e483c5077e) (w 0x7f4128cdcd1325 0x7f634c8dcb1306 0x7f2360c5f514c5 0x2cec58c89190b9e)) (q (w 0xe944dc86130d62 0x32e20fec9191776 0x15246e98d4f0856 0xf141df8d5d0a6a) (w 0x173c03384f70792 0x17bc2f486f70c26 0x1af429a4bbb8d32 0x1bdc5dd8c7515f6))) (q (q (w 0x7f44e08c0505e6 0xf141df85ef0472 0x26e448c85e90792 0x2cec34c8b19074a) (w 0x3943d041fd938a 0x1af63888ddc874b 0x1f643d0c2a31265 0x17a40fd85ef0df2)) (q (w 0x1a2449e4afb9382 0x2a5c51c86bb0afa 0x10c451388231052 0x8e418f87171aba) (w 0x98443d85e90bde 0x1ac41df83c9078a 0x98c4dc8dc70c26 0x2bea18fc9c503fa))))))) (q (q (q (q (q (q (w 0xc7e4e0831f0d3e 0x17bc34f831d0df1 0x24ca414c9c10bd2 0x1a34347898310da) (w 0x289c4118a970d76 0x20a438b8d5d0862 0x8e46e3831f113e 0xf241e2826110f6)) (q (w 0x271430986b1077e 0x27040fe82631372 0x26f418e86bc863f 0xe4218fc9c1063e) (w 0xce44c986bd86ba 0x17b42f4873903de 0x18fc4118add070a 0x20a630985cd085e))) (q (q (w 0x12d46ae82511305 0x20a44b884c70982 0xf241e283bf0d8a 0x237a128c6130d62) (w 0x264c63386c582fa 0x268426484af163e 0x27d44128a270862 0x1aec419883b13be)) (q (w 0x1ac41e483c5077e 0x9444de868b0c26 0x16440c3853a9053 0x106421889a11ab6) (w 0x20944348a270a7e 0xefc419883b13ea 0x1b2436d86130792 0x17bc22f86868a77)))) (q (q (q (w 0x24f635482730bda 0x1ac4414853b0d75 0x9444de868b1b8e 0x21ec13189b9138a) (w 0xefc1e483c504c2 0x14ee18f823903fa 0x289c4118a971a45 0x1a2c29d8971085e)) (q (w 0x21ec11c8251137a 0xefc1e483c504c2 0x26e418f86130d62 0x7f64e281fd04c6) (w 0x7f20f7c90f03dd 0x305c4d041fd8646 0x17046e882ab06fe 0x26b42f683c50bd6))) (q (q (w 0x20bc4d0425183fa 0x17b42f582510556 0x3722128c1fd135a 0xa44499829b0382) (w 0x26f418b81fd135a 0x31644b841fd84a2 0x7ec3ec8dd884a3 0x1f542d0431f9382)) (q (w 0x17a40fb853b8b46 0x19c03541f78bda 0x1f643648bb69047 0x14d437f48298592) (w 0x270418f87170d46 0x17a41e483bf0bde 0x17be0728126877f 0x21ee2f685e91609))))) (q (q (q (q (w 0x3712513ca9b093d 0xe9257dc5ed0bd6 0x1a9c43d43a581ea 0x2c162e88dd290f7) (w 0x12822cec35d0b39 0x20042ce4b1980a2 0x1441c0459d93be 0x185e30b8a629677)) (q (w 0x25c25ddc6c90dc5 0x217451c8b7315a2 0x1c444e08613020e 0xaac4d689c50a92) (w 0x1c6c4dc85ed0bd6 0x2dce58e871d1342 0x15245b989411305 0x184c35887111382))) (q (q (w 0x1c744d082ab135a 0x1c6c4dc85ed0bd6 0x264a5b9cb1d138a 0xa320f7cb7303de) (w 0x20044b04b7381ee 0x15ec5f087ed0cce 0x184c358842b0b9a 0x2141d74c058a92)) (q (w 0x33662a88be09973 0x15b26adc50d1181 0x15242b94dc782ee 0x14e26e6c42b1b97) (w 0x37462408ce701e2 0x21a26ecc53f093d 0x258256dc6b115b6 0x2b6c42c866d100a)))) (q (q (q (w 0xd7430986b110d2 0x30c19c8b949bbb 0x13e0278380972b 0xc345e2855111bd) (w 0x379e0f789bd05fe 0x17a44dc85eb0c9d 0x31044c94de983fa 0x14342a489831182)) (q (w 0x28dc2bd84f70a0a 0x7bc4de868b0d56 0x251c6f14c418832 0x31026f1c1ef137a) (w 0x1a2c35586bb0a7a 0x246229ec1ef137a 0x14f42e98c4190f6 0x7f432881ef137a))) (q (q (w 0x26b43d085e90bd6 0x14f60f789bd1bc6 0x1e823c8c5490f21 0x21ee0f789bd10f6) (w 0x21ec6f3849903ed 0x26f46f189ad0ba2 0x271429e897103de 0x1c7c4d087151382)) (q (w 0x17446f382911372 0x14f44b88de3135a 0x270438f89a1138a 0x7bc4de89b90e2a) (w 0xbac6ad8ab483ef 0x14f60f789bd0592 0x24640f782a51379 0x153430e870290f7)))))) (q (q (q (q (q (w 0x227c0fb8de89ab7 0x10d63e3843483ef 0x123a3e3c6a1187d 0x1cc2319c3f50c66) (w 0x1b8a61fc10b0222 0x227a6f1c6cd059a 0xd5c57d487b90f6 0x251c4d64afb935a)) (q (w 0x1e826f4c5cb1bcf 0x7bc4de8717063e 0xc7e4e089a1113e 0x26f23d0cccb1359) (w 0x21ec0fb81ef1bd2 0x37ae30d87769bd3 0x1e826f6c6c910d1 0x1aec41989f510d2))) (q (q (w 0x7dc345887b0bd6 0x7bc4de86ab1bd2 0xc7e18f89c50d92 0x1e8631f82050c71) (w 0x27041518cef1265 0x227c0f789bd10f6 0x37c628685769bdf 0x32b44c188531182)) (q (w 0x1abc35d883d1472 0x37ce0f789bd0d16 0x141447682c91ba9 0x264c49e8a671306) (w 0xa8c49982731be6 0x26f418f8def1bd2 0xc7e43d889f03de 0x15f26f9c5491389)))) (q (q (q (w 0x30c09d4df58a06 0x1b841e886389bef 0x209441a89e30be6 0x20a44604df99076) (w 0x37bc34581fb05d6 0x260c6ea81ef137a 0x21ec139893d14ce 0x27142ad86c483f7)) (q (w 0x278c0fd46c5863e 0x37bc34586bb106a 0x1aac6f482a31266 0x7bc4de889f138a) (w 0x7ec362899283f7 0x14f463c88de83f7 0x7ec4d087210aa2 0xa8c4998de9138a))) (q (q (w 0x18c418f8def0db6 0x26f40fe889f03ee 0x115455b41f783de 0xc7e07d8a6a83f7) (w 0x7da29ec1b30b75 0xefa362c9a10316 0x1a8c176886d0e02 0xefe13981f70db6)) (q (w 0x21a4390c6670b6d 0x6cc4d688298c26 0x26f4357829b0bf2 0x2004362854903de) (w 0x2bec57f487b93ea 0x21ec17f89dd1a6a 0x27d44ef86c50a92 0x194c38a89c090f7))))) (q (q (q (q (w 0x246443d8832913f 0x1abc34782a10d76 0x21ee0f789bd138a 0x2d945e283bf1381) (w 0x27142a481ef137a 0x21ec499893d8d8a 0x1064447889e90f7 0x26e40c0857b1182)) (q (w 0x7f42f485eb10f6 0x20d44f1854903ee 0x1a3c35d883d1472 0x2714357893d1266) (w 0x21ee0f789bd0d8a 0xd5244fc0f5024d 0x12dc6a0493d805e 0x27145e289c09343))) (q (q (w 0x60439988c0956f 0x24ca57dc6c503ee 0x1aac4e24dc99b92 0x26f435d81ef137a) (w 0xefc55b4dd583de 0x7bc4de829105fe 0x2ade1048640877f 0xf145c0816d0535)) (q (w 0x12b4362856f0792 0xe940fb416d83ee 0x26f41df8dc8874b 0x28e457d4dc983de) (w 0x24cc3478dd5107a 0xefe0f789bd077e 0x7041d289a10701 0xf140b684a1037e)))) (q (q (q (w 0x260c0fb84ad08be 0x372443d8993077e 0xe9634284a482db 0x237a1dfc18103ed) (w 0x5b44e2855102ee 0x1ca20b6c1f70d8a 0xffc54c487b81b6 0x41c05a8029008e)) (q (w 0x27d4238847515fe 0x1fb43e581fb13be 0x15242b98b090fde 0x27044e286c90a0a) (w 0x194432784190e2a 0x17ac2ec85dd1372 0x7f44a885e90bbe 0x1abc362868d02da))) (q (q (w 0x310422a81ef137a 0x37cc57d45df9326 0x24cc58a87cb0fde 0x177c36284551182) (w 0x26b22efc993077e 0x17ac2e985dd04a2 0x5b40f789bd0bda 0x4142b68d8484a3)) (q (w 0x26b40bb80351bb6 0x316425b89a103d2 0xf241e285eb010a 0x7bc4de81fd0bda) (w 0x24640b686c50ade 0x379a082c1f704a2 0xefc08289710ba2 0x5b42ef82511232)))))))) (q (q (q (q (q (q (q (w 0x4160f789bd08d6 0x4144c185dd1ba5 0x7de0b681ef137a 0x26b40fb89471231) (w 0x26f40828983160a 0x70a082c16d03de 0xffc664416d808e 0x14520f7c557091e)) (q (w 0x9c20fbc7790fce 0x1b1c43441fd855e 0x9c63098b7e84a3 0x236a1dfc639136d) (w 0x1c8a1e2c173030e 0x1aa1c4c01f0712 0x7c43cd43c9854a 0xd641db41f185b6))) (q (q (w 0x4440858c3f0e46 0x38c3ff42db8656 0x29fc14c894b0396 0xd646b745df84e6) (w 0x337c46445e9867e 0x17b613987008bd7 0x62443146c59192 0x268a3cdc1810ef3)) (q (w 0xbb452c8a6d04a2 0x2fd469a42519352 0x1c544d188c19052 0x20cc40089f504a2) (w 0x26a42ef899d0d76 0x13dc28989a705da 0x1c0445d86af0d1a 0x226446582730d4e)))) (q (q (q (w 0x2fb2128c3c9125a 0x2ff432045df820a 0xebc1d4806f0832 0x72c2e248df9142) (w 0x224c4e9889b1233 0x17c42fe859b11be 0x31343fe85df1b5e 0x1a9c04780e701f2)) (q (w 0x11ac26988a5110a 0x141c2018455091a 0x184c6eb408f8a0a 0xeb420c863907fe) (w 0x3e61ab88b500e6 0x3e44e989191179 0x1c542f8859b1186 0x642ef8a6d0dfe))) (q (q (w 0x31344a580e30356 0xd5c1398cdf189e 0x17b446340f98d46 0x11c04780f90d4e) (w 0x123c62a833906ae 0x277c4fa882508ee 0x20d4419883b0f96 0x1a3435b86bb17b6)) (q (w 0xf2406f84550d5e 0x100c28184f909ee 0x1b12047c5050a0e 0xf2404788a70d4e) (w 0x23e03382510a0e 0x3e63638c69052d 0xa5c183830b03fd 0x604457459b820a))))) (q (q (q (q (w 0x141c0478db30bbf 0x232c03382510d6e 0x14042888d6e811f 0x17ac453425181ae) (w 0x100c3538a7e8bd7 0xfd41ff86388bdb 0x237e19d83b68d8b 0x2f1211dc23b0eed)) (q (w 0x313c4d3893396ca 0x9fc04780c300ce 0x25463688c34928f 0x17a400286cf1055) (w 0x1606484550676 0x25c626484470751 0x19c4c1c2a11259 0x313c4464947928e))) (q (q (w 0x7f41ff87829327 0x315433586650e06 0x19961fa857a83fb 0x268636882ad0e0d) (w 0x31544d6c66511f5 0xffc3a888fa9373 0x1b444a88703022e 0x23ee0238c5501be)) (q (w 0x26b662a80df1359 0x7522f6c5ed1271 0x5a2112c21f044a 0x16cc0ea41698146) (w 0x5a4672824106d2 0x315438482251546 0x7563cd899282d3 0x58455182410159)))) (q (q (q (w 0x1dd43d481690606 0x11c62a80df0f06 0x45c2f681d50cca 0x1d1c3af87510262) (w 0x140c28288fb135a 0x840138471177e 0x2d406e801d0052 0xa8404787330186)) (q (w 0x27d451c848f008e 0x1d9c3a487cb13be 0x20d4419883d0ee2 0x251c35d8bdb107e) (w 0x37c22a86af0d1a 0xd641a0401d8792 0x1f943f387730f4e 0x572010c3d70a2a))) (q (q (w 0x1dda013c35906ba 0x1eea056c243047a 0x8ea06ec50f09fe 0x17f42d241178482) (w 0x7403389a88263 0x58646f847082bb 0x17b40b4c5eb1275 0x741e485050a0e)) (q (w 0xa8404780c302ba 0x123c014816c803b 0x20cc3e589df08e2 0x1a3435d8bdb106a) (w 0x5b606f84550d5e 0x34e20eacc4f1275 0x8ee35782258d1a 0x23c00e816d82da)))))) (q (q (q (q (q (w 0x760ae83c90542 0x17a2047c1d513a1 0x293a0aec33b06be 0x313449641d58bfa) (w 0x5a44e84241934e 0x741e485490a0e 0x156c50c41698542 0x5a444c89a90683)) (q (w 0x232c033801d0792 0x145633d85a082d3 0x24b2128c0c704a1 0xa8403389a7189e) (w 0x23a2d9c1690186 0x5a406185b30a92 0x26a20b4c2a1003a 0x18240d845b38316))) (q (q (w 0x17b62cb85a08bd3 0x1d1e4978a030d3e 0xc3a0ffc10503fd 0x41457c430f820a) (w 0x1dc608287bc8ea3 0x2b9a173c10505cd 0x4142de479b820a 0xb7e08282de8b7b)) (q (w 0x300a3d3c1051505 0x41457747bd820a 0x4608280108fcf 0x5241fc10512a9) (w 0x41400b4015820a 0x237e0828cae802f 0x2eb247dc10518e1 0x4142b84947820a)))) (q (q (q (w 0x25560828b548ae3 0x2c3a47ec10511f9 0x4140de49ad820a 0x4160828cd6837b) (w 0x26f60e786db02d1 0x15f24e0cc3d137d 0x20f451c846f079e 0xf3e357868d0d76)) (q (w 0x2d424a83870af9 0x20cc4ef84550e62 0xa4586883d1472 0x278c4e083cf076e) (w 0x11bc35786bb106a 0x151c2a0868d137a 0x73c1e480df003a 0x27160c4886a816b))) (q (q (w 0x309c1484a4f911a 0xe5c2168a4f1507 0x2c3405a835f00b2 0x278c59789c1079e) (w 0xa435d8835107a 0xa84357868d08de 0x152c4de83c901be 0x742a085490a8e)) (q (w 0x1a346ca401d839e 0x1abc22a801d02d2 0x2d4c2cd401d839e 0x24b413986a7016b) (w 0x7406182a100ce 0x22640be8886803b 0xbac53f43cf9432 0x22ea4dec8c908df))))) (q (q (q (q (w 0x232a4e0c1810316 0x1c0445d4a4f8a0a 0x24b4353827317ae 0x73c15083c91132) (w 0x73c411801d149e 0x2b9e0088818803b 0x760e7801d02d1 0x11da0b4c72d1875)) (q (w 0xf244454aef84a2 0x5cc4614af9803a 0x5ec0b9886295f7 0x2e609580b8960b) (w 0x2c2649d82a3114d 0x34c59981871259 0x2d4e0bb88ce961f 0x1baa5aac08519e5))) (q (q (w 0x1a9c164828f1796 0x100a147cd19034e 0x2d964528d19019a 0xf1445d817d1151) (w 0x11c419c828e975b 0x1aec41a87cb13c6 0x2be4357868d08aa 0x2be40618b650186)) (q (w 0x5cc442428f9196 0x223444380d916cb 0x2f2e0b988ce977f 0x152c5df8b3301a6) (w 0x223406c8bb2977f 0x2ece1478bbf1132 0x2b9e00b801515cd 0xa3c5df8b0f1765)))) (q (q (q (w 0x68c30085a2851f 0xa3e14788ca961f 0x230a5d9c01d00d5 0x18042d24bbf8302) (w 0x5dc55f4bed8346 0x309e2d9848d1807 0x1ec0f4428f851e 0x33bc5844c3586aa)) (q (w 0x292a147c28f15f2 0x309c1474a4b82ee 0x2be60d481e4851f 0x2eca022c0451161) (w 0x24b2458c0c30276 0x125261dc89901a6 0x13245aa435f86be 0x6ee0dd81e4892b))) (q (q (w 0x2d5645080d31269 0x2ccc44280d91119 0x31060d38b44987b 0x35ca132c26503cd) (w 0x224262cc6a7034e 0x2262634c35711a2 0x23444ce4c718546 0x93c12c81fe995f)) (q (w 0x335e468889a849f 0x31021afc11506bd 0x34e61758c418d4e 0x26d26cac19f0b35) (w 0x61c4d44daf91a2 0xa3c28988c90a0a 0x232407387e29b93 0x252c55f850714e6))))))) (q (q (q (q (q (q (w 0x252e351827305da 0x252c4d481051081 0x274427b893b11f2 0x2484147848d0546) (w 0x309c4538dc9003a 0x1a346838cac851f 0x43c5ed48418d5e 0x1abc346838e9297)) (q (w 0x5b60b688ca984f 0x4400b80150031 0x372609d892c9a0f 0x1eda6e9c3e30759) (w 0x9cc53347b78d96 0x376e22386549bab 0x11541ac815d15dd 0x2e2577c5010d1a))) (q (q (w 0x11441d940b984de 0x37a63de83249bcf 0x31ba6f7c27b1421 0xc1c0ff4c6f8d3e) (w 0x37ee151893a9be7 0x2a0a6fec0cd1071 0x229c49d8bdb021e 0x2a0e14788a70546)) (q (w 0x24ec2f5850702d9 0x17ae28388c882db 0x26a4420816d13a1 0x62c5418119051e) (w 0x1b5c464416d9506 0x26a422a8dff8302 0x5b6541828f02da 0xa3e1ab835d1b5d)))) (q (q (q (w 0x5b6541818b02d9 0x20aa541c5491081 0x2292013c4ff004e 0xfd41db49939326) (w 0x15ec6128c8d187e 0x36be195854901a2 0x30c6d78a831325 0x20f451c854917b6)) (q (w 0x1aec41989df15fe 0x11540b686af0d1a 0x293c2018c409507 0x115454184750a0e) (w 0x1a3435d88350f96 0x2f2a201cbb30d5e 0x100c44688af021e 0x11d4283854917b6))) (q (q (w 0x20d43e584551506 0x1abc346816d0d76 0x293e51a87fa8807 0x2eca541c1c10529) (w 0x6e46084e019a72 0x22a462085bd1c07 0x2f5c2ad8bb31c02 0xa52458c16d1162)) (q (w 0x5f44674bd78d06 0x100c4588e01925a 0x166a458c16d0ab6 0x6e45c34e0584e6) (w 0x1f6668c87d90616 0x381e13186431bb5 0x22c4504ccef1411 0x2ecc201816d0ab6))))) (q (q (q (q (w 0x5b42ad84031c02 0x3806499816c9163 0x1f62704cc4f118d 0x2ecc4588e010186) (w 0x20ac2d880e08fb3 0x1b244fa8703055e 0x20ac2d88dd6855f 0xc1408981fd02ba)) (q (w 0x1e7c11480470d1a 0x1c0c1ff83290f06 0x1abc4ef848f13ea 0xffc3c182af08aa) (w 0x11dc24787030652 0x13fc3e589df13ea 0x2f6c41a88330a1e 0x1b245e286bb1196))) (q (q (w 0x5b4357868d08aa 0x2ecc2018a0883fb 0xabe45887d903fa 0xabc4a58cef1149) (w 0x22c43ec81fd1766 0x1f6612781e6855f 0x233a458c1871879 0x24b4446817d14aa)) (q (w 0xabe0b68403055e 0x586128873102c1 0x69c16e857103d1 0x152450c82ae84a3) (w 0x582201c16d0ab6 0x3822063c0d7018e 0x60461388410a0e 0x24cc6b289a681af)))) (q (q (q (w 0x2ac206bc18b01ae 0x28e459888c3037e 0x141c41e88630032 0x1abc3468c270d76) (w 0x37ca0b0c1810312 0x23e453888418616 0x7f40b087ff134e 0x30c07180f30242)) (q (w 0x2ecc0b6818b01ae 0x22ba06bc403055e 0x48654881810476 0x58649a8a030c9d) (w 0xabc20180d70241 0x48619f8dbc81af 0x2c320fec337149d 0x186c382423b8652))) (q (q (w 0x11543648026855f 0x9e19586af0d1a 0x100e4688b931995 0x28441d182790fb1) (w 0x28621d1c1c111a2 0x1f660b6855b0a92 0xca40ae826f004d 0x24ce15187fc804f)) (q (w 0x156c0be82a3110d 0x31c406b816d0fb2 0x5b406b87d90a92 0x36c39480dc8fb3) (w 0x252e23b84710192 0x16c4338826b052d 0x37401387a306d2 0x1b240fd82ff09fe)))))) (q (q (q (q (q (w 0x27d466483ff1296 0x1f2c4ef848f008e 0x115434686af0f56 0x32406d8cc0804f) (w 0x2ad423a8c0b1342 0x33240238229004e 0x278c4ef89f5091e 0x2f6c41a88330f96)) (q (w 0x1b245e286bb0f56 0x5b4357868d08aa 0x22f2013c7d901ae 0x7fa1b4c1c1030e) (w 0x60445d45b195d2 0x11c39889b91297 0x123c06480d901b6 0x277c4fa8a3908ee))) (q (q (w 0x20d4419883d0f96 0x1a3422a86bb17b6 0x1f6406b816d0d5e 0x28260c5811901be) (w 0x20d43e588b108ed 0x1abc34684550d76 0x286650480d704fe 0x26e2527c27f1161)) (q (w 0x32406d80470e62 0x27d451c8477091e 0x20cc41e87cb13be 0x1aec3d58bdb106a) (w 0x5b4357868d08aa 0x31c23d5c7d901ae 0x35c50487ab1432 0xda43678a448f57)))) (q (q (q (w 0x862b783290042 0x347c2fe869f0a29 0x1e3c08983ce86d3 0xd74010850115de) (w 0xf5c194833f1b76 0x1abc24780470ade 0x43c442402188aa 0x2f6c2b78187175a)) (q (w 0x1c5c1318da29373 0xa8c45288a11126 0xc14087889a9413 0x1d2c14d879d0382) (w 0x87c10286d105fe 0x1b1431f87030e12 0x23046eb83f507fe 0x844dc85011412))) (q (q (w 0x27d4412848f008e 0x20ec3e589df1002 0x1aec5ed88351066 0x5b4357868d08aa) (w 0xca401387d901ae 0x860c587ab07ae 0x292a1faca8911a1 0x13e4283815d0226)) (q (w 0x1eac194835d195e 0x277c24783570042 0x1abc34686bb1066 0x5763ec8bdb08aa) (w 0x2344280c1811179 0x26e60c088b48d8b 0xeb4504c4190af5 0x27020fbc1f7010a))))) (q (q (q (q (w 0xd8c4dc81f709f2 0xf5c19483390d8a 0x1ef452c41f786ae 0x98c04281e70372) (w 0x269c4d1871512d6 0x13dc22a81f7162a 0x1b161ab86c483ef 0x23043628b15195d)) (q (w 0x123c1ab815d03ee 0x277c40089f51472 0x20d4419883d0f96 0x1abc34684550d76) (w 0x9c3ec80d702da 0x335a0aec0210f56 0xd7465784f90f1e 0x11542478dbb06ae))) (q (q (w 0xf5c194833f0d5e 0x98c38a832483ef 0x2a2c46087bd1346 0x236c468830d133a) (w 0x1b1644c89a7021e 0x229444281d51141 0x1b1428384f70546 0x249422a848f06ae)) (q (w 0x277c01389f51002 0x1abc0b686bb1066 0x1f640ae80210d1a 0x19946eb478f81ae) (w 0x1b1427c878f1182 0x20041eb8329004e 0xd5c41e8a3913ea 0x249422a848f008e)))) (q (q (q (w 0x1aec41989df03ee 0x840ae868d0d5e 0x860b687d90f56 0x232c61380d91295) (w 0x10e4317402781ae 0x1f640c5802682bb 0x15dc44c40278042 0x232c41e8a39149e)) (q (w 0xa8c3ec868d0d76 0x9c35780d70042 0xe42010c01d00d6 0x16dc4d5402787a2) (w 0x17942f181b30382 0x35c135829881af 0x11542f388350ce2 0x1aec41988010bca))) (q (q (w 0x8400e89170d1a 0xb54374401d8d5e 0x170a010cc090a26 0x65401d40d79726) (w 0x2d4431f403b8b4a 0x28446d385aa82db 0x123a0cac1c111a2 0x2c2c51c89d91b5e)) (q (w 0x2d20fbc6b308aa 0x156c1e240b584e6 0x5a22f2c54907a3 0xab411481698412) (w 0x275c66486e50dc2 0x1afa2f3c6c90a0a 0x199649c871114ae 0x7dc427885d0bce))))))))) (q (q (q (q (q (q (q (q (w 0x6044468187125a 0x7de35981450bca 0x31a338c5491521 0x11c1ac87cb0f6e) (w 0x28cc68087ef028e 0x248c364857715ea 0x31e22a86b30a0e 0x31c362cb571271)) (q (w 0x24b434c8b7b124e 0x22bc61e86710316 0x31e6fb893703ee 0x1a741468cbf0b79) (w 0x24ec0618273139e 0x11da063c01d018e 0x210454541f78242 0x1ba617485bd0ce3))) (q (q (w 0x1f2447189f51841 0xa445c582ff061a 0x1e3e4e78455140a 0x1ba43c78d951689) (w 0x1e3e139801d118a 0x1ba42cd819f1845 0x31c1398d390f1e 0x1eae28282108f1f)) (q (w 0xe8c3eccdcf03cd 0x2e4c20881ff04b2 0x16ac51a86c3046e 0xa6413c86830536) (w 0x27d442785e68747 0x141423a87c9151a 0x1acc2f2892d0cca 0x11540a2893b030e)))) (q (q (q (w 0xc9459b864e8bcb 0x41c05788ee8bcf 0x1f244fa8981125a 0x24dc36284551716) (w 0x7041d146c5803a 0x123434c86c50747 0x22bc49d801d126e 0x31c3c789370bca)) (q (w 0x1ba462040c7803a 0x1c0c5d7892e8bcb 0x68c5af46c590d2 0xa6c18786830f1f) (w 0x43c0d988cf0532 0x24bc477888d0b6e 0xd5c63488d116f6 0x2b5c402848f13b2))) (q (q (w 0x24ec2a486c510b2 0x24d435f870f125a 0x179449b89390f02 0x196432d865d0d22) (w 0x7422a80c70d12 0x9960418264818f 0x194a3c0c6250b85 0x1c44ae48cb8c4e)) (q (w 0x26063098bb4924b 0x7fa502c5fd0b45 0x2d7c0ff4a198c12 0x8ac3f3846917be) (w 0x214522c1e503d2 0x23d40dd4a4f834e 0x9dc01b833103fe 0x2f7c14585a716be))))) (q (q (q (q (w 0x69c0e784690512 0x9de0d38a448377 0x169c2d180371b3d 0x107c1b1873c806f) (w 0x1a743fa42898a8e 0x1b062f986c088d3 0x22ba522c54b1a01 0x10c443f4a5585e6)) (q (w 0x2ba61aa879a9513 0x281403d8071066d 0x21560d3885504ee 0x2bbe2ff83450b49) (w 0x271a59bc5971409 0x139c29a4b5f90aa 0x34645ef8036975f 0x146c2948ae69767))) (q (q (w 0x104412787d88a53 0x284446882790b56 0x10241c14bb58382 0xe8a5edc3af0766) (w 0xd342d243a39582 0xc3c4d64bdf8352 0x3640c188c4935b 0x302e3308af48307)) (q (w 0x1acc35a83a31369 0x2c5c1994c23891a 0x32be0ca89b0984f 0x7465fc18b1349) (w 0x34660e08a7899af 0x156c6ee8b6d12d5 0x1b244ce817711b6 0x1c6c4d483a31346)))) (q (q (q (w 0x335e2468cd70e3a 0x2544181861914c5 0x21745c48c210e06 0x2c2c28784ff13c6) (w 0x156c4ec82110fae 0x308636480d30d2a 0x308269cc2d513e5 0x61c4624c21821e)) (q (w 0x228c4e78d391acb 0x1c74063801d08aa 0x34e46108bac9b2b 0x1c6c4d489a30d66) (w 0x36544d289491132 0x31c00e845519ae 0x2eb450389cc975b 0x5dc4514bad803a))) (q (q (w 0x231266bc01d1843 0x365636b8d398302 0x335c6cfc8e30a96 0x2eb406384551146) (w 0x15246564cd7803a 0x11d43e587ef139e 0x11544e6850501a6 0x31c5d68cd70d2a)) (q (w 0x28c44e94cd7803a 0x11546804a318856 0x345c5df4da78a0a 0x22844e5817711c2) (w 0x229a6d7c71b018e 0x12342a48abf02ee 0x141422a8d011b77 0x327414080049b7b)))))) (q (q (q (q (q (w 0x122c2388aff06be 0x1f2c4ef88dd136a 0x15cc3f787ed0746 0x1154246842b1462) (w 0x22d2002c5050d2a 0xc6c0c0849916f6 0x18d4591428181b2 0x141422a86c9020e)) (q (w 0x25e42668d7886bf 0x15cc1ab841906be 0x277c4fa87ef091e 0xa0423a87c90f96) (w 0x1a5422a8177000a 0x2eb42828cd7018e 0x32406d8a98800b 0x11c3e581fb08ea))) (q (q (w 0x377456d836310ae 0xe8c364889b10d2 0x36f46dd8005114e 0x1a5422a848d1b5e) (w 0x141406f8cd7018e 0xd7c2b94005975a 0x1f243e589f50fde 0x7ee282845508ea)) (q (w 0xd744e986671019 0xa0630985491bba 0x25dc5bd831b0931 0x12341d189b30502) (w 0x28a4452871b1392 0x2eb400e8455000a 0x223c57d400599ae 0x2a3442789cb11c2)))) (q (q (q (w 0x1154069850508ea 0x15240fd435f8d2a 0x122e218857c83f7 0x239c245817b1105) (w 0x1fbc6c9835f03f6 0x115428284750f96 0x2c321afc0d30d2a 0x21744604499883e)) (q (w 0x201e3ed8b0b100e 0x2394403810f13b1 0x12341d181731366 0x152436b88c71392) (w 0xd7c22a801d1452 0x2eb466b871b000a 0x1666b8c23018e 0xa721afc4111b9d))) (q (q (w 0xc460e084030622 0x21fc58a842d1485 0x20360c08189118a 0x34e2521ccbf1145) (w 0x30846cf4afb9a2e 0x290c585c8a308aa 0x2eb600e80c7161b 0x21fc289806305dd)) (q (w 0x43c0c3818d118a 0x7422a817d11c6 0x2fea610c0d30d2a 0x41c37085730c22) (w 0xe5a5fdc6c90a92 0x23426f811f05b6 0x18c2168c5f0122 0x21fc16a8151029e))))) (q (q (q (q (w 0x1d6c0b9817b118a 0x1f3c3d987d30ec6 0x34c23a87cb0fde 0x30844d2850508aa) (w 0xb6e00e80c70d2a 0x1bf4177838d0ae9 0xb6c471810f0a96 0x1f243e589df0fde)) (q (w 0x30844d2850508ea 0x34c34a801d08aa 0x846b242db818e 0x1a5422a89cf0d92) (w 0xe361318b270be2 0x273a26fc4410cad 0x1fbc546884f17f6 0x11d43e489f50f96))) (q (q (w 0x2694282845501a6 0x98c34a89cd071a 0x273400282db12ea 0xb6e0638bad003a) (w 0x241414281991445 0xedc2ac821113e2 0x53c3988091025e 0x14c02a805b02a2)) (q (w 0x1cec3b180b913be 0xb543e987c905de 0x231443f8c090a26 0x238c0878187031a) (w 0x256c34a845502fa 0x2eb4069801d139a 0x5ec43f42ef818e 0x1fbc6c9848b11c6)))) (q (q (q (w 0x269428284750f96 0x34c16d89c705de 0x31c34a8455175a 0x2c7216dc01d139a) (w 0x18ba002c2db000a 0x286c59842db8876 0xd941b18d6e85df 0xd74403848e871b)) (q (w 0x1cc611b829a8ab3 0x273c53b8559195d 0x34d44d847cf938e 0x115438a87ce9437) (w 0x25d438b89a50a92 0x7436d8a29003a 0xce451047cf800a 0xec41d9855b06ae))) (q (q (w 0x60c0bc858f11c6 0x21434a84550992 0xc6465341798d66 0x27d4460418394e2) (w 0x2c543e484c99002 0x6544d88181118a 0x26942a486b308aa 0x5e438a801d138e)) (q (w 0x28a400e8005018e 0x1f3c00e80050db6 0x26920bcc01d1146 0x1b6c51487170a92) (w 0x1f3e00e80050b1f 0x7400287171349 0x7c21584989183 0x1fb423b811f0af6))))))) (q (q (q (q (q (q (w 0x1f5c4ef875b0f96 0x276428184f90fbe 0x1c543598799138e 0x256c36d86951452) (w 0x238a24cc45501a6 0x12640878a2182e6 0x2304511c6d7118a 0x31c22a81790f9e)) (q (w 0x273a0bcc01d000a 0x35ac4e347cf8a92 0x1fbc2ba84190862 0x21fc3e5854b1183) (w 0x62458a850711c6 0x11540c088c502ee 0xd1428a86f697f7 0x273a28ac69f0c0e))) (q (q (w 0x18c3914c218ab6 0x47c23b805500b6 0x1f5c3ad80b90f96 0x1e644ec85110fbe) (w 0x34c34a84550d66 0x31c4e78055821e 0x61c4628bad12b6 0x238c610818d10fe)) (q (w 0x273a05cc01d02fa 0x2e44d24c238f32 0x1f2c46040b9803a 0x21fc4628b150a0e) (w 0x1f3c22a817b02e6 0x317e42083249183 0xbba657c2630c06 0x32bc24b42ef8d66)))) (q (q (q (w 0x84417784f7138e 0x61443f8a77139e 0x308a177c7cf05e6 0x43c17788c50a0e) (w 0x1a543e788c111c6 0x2eb405c82ef81a6 0x14063801d02f2 0x5e604181e88173)) (q (w 0x1f2c3cb832f03ed 0x10ac2bd87ef0fda 0x7de34a84551ab2 0x1605c87110009) (w 0xcbe0028b1d0171 0x2c722acc6b30ab1 0x3644644005800a 0x18e45a8857a9183))) (q (q (w 0x132635984c896a3 0xf3a5d6c5071459 0xa7c03543cf8ab6 0x48619481209847) (w 0x2b9a657c1ab1081 0x18441554cd789ce 0x3e633f80f89acb 0x1bea4b0c6b512c1)) (q (w 0x83c0d84d6b8da6 0xd5417883e49af3 0x16842d180390faa 0x367e2cb869f0bfa) (w 0xbc46d7c8410ee1 0x60428388c49b77 0x11546ca480d901a 0x745854dbd9146))))) (q (q (q (q (w 0xd144804b0b96b2 0x38126e7c69f0b42 0xbb40c08dcf0c12 0x11ac4ba8b0b126e) (w 0x2d644d885971146 0x2032585c56f003a 0x373e4e7854908aa 0x9cc62681ab0b35)) (q (w 0x373c700c9371be7 0x2d6400e88a31616 0x2c2c03389a49617 0x2d6400e80b9123a) (w 0x26942c78dbc9617 0x745ac8b0b0e2e 0x38266b38e049b9f 0x7fc1bb81c90b89))) (q (q (w 0x24dc18d82908393 0x2d6400e8b0b1b9e 0x18dc6288dd69617 0x18ce2b984270c66) (w 0x17a62d085e90b4d 0x373e2a48b591b79 0x277c4fa87ef0c65 0x8443e487cb008e)) (q (w 0x115406c8b15057e 0x8462a486b30d2a 0x84215fc69f0bd1 0x208c4d242118a0e) (w 0x228c6e78cbe8bd3 0x10c465a463396b2 0x273a6e7c54b0f96 0x3822319cb590c66)))) (q (q (q (w 0x6bc2d34e098b2e 0x38244d84e0b869a 0x38365ac8633126e 0x6bc1f2c3e506a9) (w 0x1b4c31188fc9c1f 0xbc412e8bcd0c9e 0x168c2d083450faa 0x228434f85970bfa)) (q (w 0x2a923eac88b0bb2 0x384613181c11bde 0x100c420824d0649 0x385613d82949c27) (w 0x15c40de8aa51082 0x165c3c78e1305c2 0x226c44987d51c22 0x1f565858e0d04fe))) (q (q (w 0xd1447e84390cad 0x168c2d086d311be 0x1ef43128aa091fb 0x2a96150806a9543) (w 0x2432708c80b11bd 0x17644614e17983a 0x2a947064e19915a 0x79c0428bb49c37)) (q (w 0x98c2468e1d8382 0x15c418b8da09c3f 0x38860e081e71b43 0x100c665827b13d5) (w 0x214038807b0f86 0x1f5470d8e1f1c42 0x386e2b881e693d7 0x23f270fc18b12d5)))))) (q (q (q (q (q (w 0x1a7c5e6880b0cf6 0x1b5c4ce48fd8bfa 0x156c0c0818b117a 0x11544f5817711ba) (w 0x23f46cf49eb8faa 0x24842ec89ca9c47 0x2a82711ce231c4b 0x38941708aa191be)) (q (w 0x23f44bc4e239c46 0x123455f8dfe9c4f 0x268a6ffc17708aa 0x37fc2d94e298316) (w 0x249a2d9c7d513d6 0x23f42d185a11c1e 0x11ac34f85970bfa 0x176445047d58b66))) (q (q (w 0x176448349eb9116 0x30c6274dff926a 0x1154716ca2d1c57 0x17640354e2f8a92) (w 0x1a342838e2e9c63 0x38a270cc1811c32 0x27ac6ff8e191c62 0x16cc7068b0b0faa)) (q (w 0x237c312864e8fab 0xbb45508dfe9c33 0x383458587d505c2 0x387444647d58b66) (w 0x2cda550c263091a 0x16cc55086a7034e 0x1e3c7094aa18faa 0x6f40f04b378b2e)))) (q (q (q (w 0xb740d3878f0ae2 0x141c71642dd8b2e 0x2cda709c4551186 0x386a550c7d51542) (w 0x6f44468927010a 0x2a8417882e105da 0x26ba3eac5b30faa 0x2452550c5d911fa)) (q (w 0x24bc1768aa1149e 0x2c2c3ea889b12da 0x38923eac5b31c1a 0x26d471182ed1c4e) (w 0x388e16e893a9543 0x388c4b68a4f125d 0x16cc3ea88a71542 0x16ce7068b0b08d6))) (q (q (w 0x168c2d082ed1c1d 0x1a7c2cb85fd1b3e 0x16823eac8ff1236 0x28142fe81a907ca) (w 0x11ac1f2c69f0b2e 0x10342264a05966e 0x193c0c5818907c2 0x98c2fe8a590cae)) (q (w 0x1f545028b771136 0x11ac1c285dd0bae 0x193c11a8730940b 0x2ddc13187bd0bfa) (w 0x175c3ea8a051b76 0x11ac2d983850bba 0x1faa2d9ce0d1616 0x1c0453482750392))))) (q (q (q (q (w 0x1a344d185491c26 0x382c6b38e250e2e 0x1c5434f85971c2e 0x2a946ff806b0bb2) (w 0x17644d741c98e2a 0x1bc429d4275922a 0x165c0e482f105da 0x2c2c4f5869f04ea)) (q (w 0x7262d987151c1a 0x1cc61a681a91ae5 0x24562cb878f1b5d 0x722502c1bd1c35) (w 0x8442804a69922a 0x26d40428251125e 0x226c4b689af133a 0x2c2c0e48a6901be))) (q (q (w 0x7262d987170e2a 0x175c5bb89151235 0x16cc38a81c90bba 0x26da0e4cb0b1c1a) (w 0x2ac2108c5d911fa 0x245c0ca80850382 0x744d5889d0422 0x7244b78b591376)) (q (w 0x2c540c088be8423 0x215c16e87cb1262 0x17642a48c55122e 0x1c5c4db899f1386) (w 0x227422a82110e2a 0x26ec00e86af1356 0x2812108c1c916b2 0x1c5470c4251810a)))) (q (q (q (w 0x245c2ec89b70bfa 0xbc417087bd04a2 0x26ac44e896f0422 0x2d640e489bb003a) (w 0x1c546dd83e48423 0x17742eb8917136e 0x26ac00e8211070a 0x2d6423581c91376)) (q (w 0x84647e89748393 0xa6c0c48afd04d1 0x31340d58841064a 0x2e41088b0d126e) (w 0x271a108c8a31376 0x32fa128c5cf11fa 0x2474527893717f6 0x228c0e4821104a2))) (q (q (w 0x2762108cb5912ea 0x2692128c6b5100e 0x20a2134c7171b7a 0x1cca280c80113ea) (w 0x337c26488c50fda 0x271c4518269126e 0x9a638b89a50e2a 0x24745278d95126d)) (q (w 0x271c4d282690b9e 0x1c5438b8a290b1e 0x115445189750422 0x8460e48b590db6) (w 0x9a644988fd1141 0x16ce48688fd1235 0x296448083e10cad 0x6040c5869f0bfa)))))))) (q (q (q (q (q (q (q (w 0x268a403c46b04c6 0x6040c588c30dae 0x2384527855b126a 0x5dc22a880712e6) (w 0x22fc40389ca917f 0x2efa134c2690b66 0x293c2a489350dae 0x25cc48d88a11346)) (q (w 0x9a438a871718ae 0x84400e85d30b96 0x8460e486db08aa 0x238c2ad86d70bd1) (w 0x2e4451845502ee 0xbcc46289cf1376 0x2d6410882ed126e 0x1f2c20c8cb484d3))) (q (q (w 0x15242838b150cae 0x271c46f8a430bfa 0x386a403c4550b9e 0x245e04288bf8372) (w 0x25d44518807123a 0xb840e48269139e 0x24dc17988c50f7a 0xc845ac821105da)) (q (w 0x106454342698422 0x17f459386571132 0x222c45088850ae2 0x8d432748079126) (w 0x290e2fe8a059c36 0x26e42b880850f7a 0xbcc17088ad1186 0x11542a48bac915b)))) (q (q (q (w 0x244a527c0d90d1a 0x290a534c90d1b46 0x29a4550ce1f010a 0x246a527c8df149e) (w 0x293c48bc973122e 0x201c45682e10f7a 0x174c10882f305c2 0x724134801d0b96)) (q (w 0x5440488be6900f 0x21c44b788d50123 0x27545218081010a 0x1f4c3e4876313be) (w 0x36422a8507162a 0x24840bb8aa10436 0x245c00e85d311be 0x174c17082c90f7a))) (q (q (w 0x229c456801d0b96 0x174c10880df100e 0x724134801d0b96 0x1ef42b88a04900f) (w 0x241c49a8a03010a 0x1b6c4038927111a 0x174c10882ed05c2 0x724134801d0b96)) (q (w 0x22b645f87bc900f 0x25cc48d88a1010a 0x174c2e588070e2a 0x8441708269003a) (w 0x152c40642118392 0x62c0bb89a511c6 0x32bc145426988aa 0x2f3446f867f064a))))) (q (q (q (q (w 0xa042f448079016 0x1ad422a8807138e 0x17a64e785d5039e 0x247406385cd16bd) (w 0x18cc53289370bd2 0x228c4dd82110392 0x9a449b45e996b2 0x228c10885e905da)) (q (w 0x1734140426996b2 0x1c5c51489c7134a 0x1b6c22a82690e2a 0x8440e486b516b2) (w 0x9a42e8801c84d3 0x34ca0e4c1c90422 0x35c2e24211845e 0x72408c8c1a81af))) (q (q (w 0x15443f426996b2 0x61c0c6855b118a 0x15617789a51426 0xa060e48b5912b6) (w 0x2d64134891d139e 0x3062134cb591c02 0x2d64177c1c90232 0x14c20c8bf08bd3)) (q (w 0x39c08f857b12ba 0x277c462875b0fda 0x291424985070fbe 0xd45b488e3021e) (w 0x17a47158c4f189a 0x163c4d8897508aa 0x11ac38b84d3134a 0x12345ac81c90232)))) (q (q (q (w 0x1b6c1348a290d66 0x1c540ca891c81cf 0x26c413480e716b2 0x37cc2f440e796b2) (w 0x134e47c884084d3 0xa0453281bb126d 0x273c5ac8269123a 0x173c128426996b2)) (q (w 0x238c2838b0484a3 0x94408785771662 0x7242e784c90fda 0x271c2c786db1452) (w 0x2d6438b89a50e2a 0x6ec511893684a3 0x2694128891d0d3e 0x115413487170b1e))) (q (q (w 0x2d644ba89bb0392 0xbb417740e781ce 0x24720ddcb5901ce 0x1ef417881bb0ce2) (w 0x24d2073cb5901ce 0x6ee151892711fa 0x5c00880150f85 0x98c269832484a3)) (q (w 0x310448d42698b66 0x6ee15281bb04d2 0x1ac1518195125d 0x9a600e85cb0c62) (w 0x310413ace0904e9 0x742e5863104d2 0x72407382a50376 0x1ef4338806a8377)))))) (q (q (q (q (q (w 0x39c0dd82a505e2 0x385419941bb8392 0x23440e0830b06ee 0x1a7c49787310806) (w 0xa8c49389350b96 0x39c0e483c9003a 0x9d2134c1bb0e2a 0xa94620891b0b96)) (q (w 0x39c00e81c904d2 0x9a417681bb0e2a 0x17a402a891c81cf 0x7245ac895b126e) (w 0x193c31287bc80ab 0x280c13183e50377 0xa8c36d8935125e 0x175c2e887d504d3))) (q (q (w 0x11ac02a801d0bba 0x15607383850392 0x1264088810b03ed 0x163c4e389a501a6) (w 0x7245ac89bb126e 0x15438b871501ce 0x84431487d883ef 0x28d42018ccb0382)) (q (w 0x2ddc48d82758b2e 0x7dc00e85dd0bae 0xe1424680550e2a 0x6ac702405581ce) (w 0x1566f9805483ef 0x273a140c1a71765 0x722177c05516b2 0x315c3ea85d104d2)))) (q (q (q (w 0x175c2ee86db00aa 0xbbc00e80e7070a 0xbb414041c988d6 0x315c3ea81c90d46) (w 0xbbc00e85dd0bae 0x11ac073838500aa 0xae414a40558db6 0x2c0a073c24f0576)) (q (w 0x1e3c08241c9868a 0x180c0ff41058cf6 0x1b54639849704d3 0x3422140c6fb0cf6) (w 0x8ac32742bb8c46 0x1b5450c422b846a 0xf962f8863c85df 0x126630385310ded))) (q (q (w 0xb9c37d82ef092d 0x16602c8b4a85df 0x185a269c30f0b61 0xcc04e458f8c2a) (w 0x16c6139890a813b 0x31422d9c1451495 0x12b42f745e98d66 0x18563558cc88bdf)) (q (w 0x382a30bc68b1579 0x1a7c24c46258d4e 0x18ce196894e8933 0x1c8a338c5cb17ed) (w 0x1a2c69143298652 0x1f5635889ec8e47 0x1d1a0e1c0df0385 0xcac1c447478db6))))) (q (q (q (q (w 0x1f663498b888713 0x2cc2403c6b11ab5 0x1a7c177480d8aa2 0x167635a859c85df) (w 0x8245fc32b1bad 0x178436040218d26 0xe36195838c8d83 0x163a280c6b10a01)) (q (w 0x1abc5de458f8bc6 0x242e22d8d5891f3 0x3772414c6b11051 0x17342ac49178b9a) (w 0x1b7636e86de8ab3 0x2e5a36fc6331531 0x1041c4470f8e1e 0x215634f88548713))) (q (q (w 0x29120f6c6ab03d9 0x178436e494f821e 0x1b7e34886de8dbb 0x28b24f6c4c71475) (w 0x84c37c4a0588aa 0x176c2ea89ae9433 0x125c36a82689447 0xb9e17382698df6)) (q (w 0x195621c86270ca9 0x7fa51dc67f0539 0x3644934a439772 0x18340084a45916a) (w 0x222c2e9889a8c1b 0x24842e989b49117 0x29963418296949f 0x165c1da820f0a75)))) (q (q (q (w 0x2a661bb833294d3 0x184414e82ff0e11 0xd5c2e285c70d06 0x15244ef89f515fe) (w 0xfd61fa8bb49543 0x7fa2d7c5af091d 0x1f9e35187e71856 0x5400b8011066d)) (q (w 0x2bfe11b8402957b 0x2c0e49a85cb125d 0x1f9c0dc822d0529 0x69c2d286f10dea) (w 0x8b662082f704e6 0x1bc64b985cb12d9 0x15ea3f3c4611085 0x118c53e416d82da))) (q (q (w 0x1c3c4964b0581d2 0x29745ab4b0b9252 0x15244534b0d80aa 0x2d2e2978d3e966f) (w 0x2dbc5abc0350905 0x2c346d94b5f86a6 0x2e262a480f8961b 0x12125cbc5971599)) (q (w 0x11845b58b2d0202 0x36ca5d6c6a10da6 0x2c365868bb38d6e 0x2ef628e852b1085) (w 0x225dfc43f0765 0xc4c54540098382 0x6a45b74a8b8f7a 0x184453c4bf78b2e))))))) (q (q (q (q (w 0x19a44ee870305fe 0x29e64fa85491542 0x2a8619b83331469 0x2a8a57fcaff1995) (w 0x2c32168c2cb05a2 0x2f5c2e44915922a 0x27741ab861105fe 0x27d4249849111d6)) (q (w 0x35140804b0d93be 0x8cc241867d08c6 0xd2438b84bb0a4a 0x3066074881897f7) (w 0x3a44ae4c2b8496 0x28e3a280a298a3 0xcc23a2c5d70c71 0xd4c1a78015002e))) (q (q (w 0x1acc0e08a7898af 0x22cc1ff8c6c995f 0x31b6359849111d6 0x2772504c7ed1411) (w 0x31b447584930452 0x1acc5564c6d8d66 0x277c4fa8c6c955b 0x337e2958ae698db)) (q (w 0x337a684c6810391 0x116c2494cdf8a3a 0x17dc6f54d238aa6 0x2b421286410c7e) (w 0x45445940ad8f76 0x2e4424745f78e52 0x1ffa5c8c9dd0e12 0x208a699c0e501ea)))) (q (w 0x6545524d3f832a 0x24b26accd3f134a 0x249269fcd591a7e 0x39c70e492580f6) (w 0x149435081c10502 0xe78e26 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9187239715325478625365),(4,8523413693230765908102),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,66527433515093),(16,37783433354946641343717405),(19,99135754550044025355288644),(27,9003029038047702581397),(29,76171181955672715442585733),(34,7261830582517546880698291272876055),(39,1035941177416278159),(42,16979255381),(44,99136086609449551411879943),(51,1843241),(53,1376296),(71,81372317188148),(72,386578382959305066761281567924922548912145),(78,108313439338637),(79,2150128559605231334346751075393563),(81,14942214005765513011206),(83,896311993962717318),(86,4416048466056957611287766147088211074752135209),(87,16712106225),(90,16376045716),(91,1121523314164293729),(92,9150346227178059522133),(99,6235476935654773530676),(107,1080990919329956006),(110,119688268305299409180672066),(111,548888),(112,27112816739),(115,626470506182443390138743857305),(118,986386185466314899),(124,1720513054888607838),(129,954862087519273109),(130,16980598953),(131,14093884498193632993367),(139,14610298719827592028177),(144,262470492295739760873408970758),(152,139104395755684),(154,117108659953811),(155,1139531116677685405),(156,75564874335441879278280851),(157,12148088980),(161,549711270910478344306996428942),(164,708130115659372115451963482134),(174,8892407130296810021038),(175,703178657696796512912113115156),(176,77380033916260051200114740),(180,32947139568993738032529436),(182,34156213156237184156172336),(188,905320293467455633),(193,141298586820743),(200,1040449725517078681),(201,1040455773166313607),(202,16108019881),(203,127008023060649),(206,1315075283132653572),(210,1008923426667438233),(219,1324083581899038726),(221,77380587593334832286376112),(222,1040433780048076967),(225,15717068780757343856017412),(226,81304430810679363213336642),(228,1139544861311606985),(234,139104395952285),(245,9445818463007295275182),(246,1693423287000694837),(247,945889557857643590370040889423),(248,37480611392548597035008028),(251,1482917),(253,314474553190503132176749076500),(254,7305671841799350550630),(255,12483674284),(264,15503597743),(271,14093884494344268161071),(274,36574359943371621858451485),(277,1153054011597119655),(278,139101375733929),(281,1013430876733325513),(285,32039854985043498058162180),(288,1008896484806754356),(293,990909030104375444),(295,132503634845865),(296,981897982156275784),(301,123314603042287727034376258),(303,9445872508950126370961),(306,1085478022457639057),(308,77380587606848379209351342),(312,500916748117353100495127143215725992837186),(314,1080990918524862633),(315,139100369002632),(318,9335151503865355395219),(324,4169428084752130891798),(327,761177612097232967),(328,1556661),(340,297137649283476309473445183528),(341,1121527164602957921),(343,115457101795695841719599151),(346,1270082716897075218),(347,124826092160020613624643610),(349,1085494518957596873),(350,9445872513898734117019),(351,9335070422577039343748),(353,1099002567986733211),(354,314474552673922235021151223861),(355,981901280825409620),(359,14020088509750529450013),(360,14905446626656480772125),(364,120960709206217),(365,8892407130297883828398),(366,139103724544169),(367,12685000861),(369,314474553079800153585719427120),(370,37783211994024354570174524),(371,77380587606848379209236637),(375,1153060607593136285),(378,4612217496515839189014),(380,1121517267924459668),(382,1135011022027219100),(391,12819202207),(392,1080990916108689567),(399,990910679572783237),(403,1040453574210543748),(404,2804229396311381688324),(407,761166618121920597),(408,108311694327940),(409,109411205955716),(410,116008275722372),(411,124804368744580),(416,689120568419278935),(417,7969952819276588228756),(419,7969930301278451204229),(426,954875284611965060),(431,1076477972109123721),(435,12027664488512367419431),(436,1153060609002799300),(437,12027736550504854511622),(447,963883583378350214),(448,1035941177416278150),(449,1035945575865442438),(452,342312608973602825),(454,262474421489161483201370275844),(455,36574359997418665878995036),(461,131957436039345),(462,12148048020),(465,136904701558953),(466,122060220711091),(474,134156258173092),(475,15053020595190753755202),(477,112709740839044),(479,111230030337156604477898832),(480,113809252466820),(482,10536878110),(483,120406322233476),(484,11275280409),(485,117111478493331),(487,572009935610241048),(488,707134966928760919),(493,1040449724912705683),(498,13577871053491706396720),(503,1085491219550249096),(506,1085494518151979140),(510,886471457954358396583274094671),(512,68629144009654251201440942259461283910),(513,131956898906281),(514,968384434159108228),(515,128452427041132916653998094),(537,2271892346101135253292025345753104),(538,2271892347914856037619194541916176),(564,136904298799285),(567,134152566579348),(569,1531274456545656852),(573,35062427851552446051024916),(577,990910679573102740),(581,1585329197751697425),(584,1540282755446259734),(586,8892344063958235553945),(587,1153060608667254972),(588,1153060609606656157),(607,8892371098750474723463),(612,124826276857169123925016663),(615,136905037242564),(617,11678351519),(623,9445818463005617758384),(625,1040450275608510665),(626,129661795582611912733114394),(640,124826276857169123925016614),(650,1153060607593390281),(660,9335065932723052249140),(667,1135030266232471708),(669,9003074081739215569064),(670,108205022599515166275854406),(679,1585320400517718047),(684,38387564200847579160395849),(688,2555846082063747991168796903096350),(696,12483698857),(704,123709488251078),(706,9335178535359395651772),(711,279808000370424893023302664236),(714,8117535783463230546077),(717,1458348),(718,124825428261900238379884582),(722,15839297700),(725,130857387319462),(727,846786654278528858547206938706),(728,117110136447109),(729,10537345054),(734,12685058222),(735,131404995559591),(751,98966314582044),(754,1482921),(755,7748514366741540558406292519993462),(756,1720444884026613847),(757,702630817612669013),(758,134156258173124),(759,968391028141875336),(763,65969876167093161302309371872375095300),(764,15503704233),(765,1639378441399271468),(774,9335119974269313196165),(775,1135039063399170220),(778,14093884498194371297374),(779,14020097521899533074524),(783,314470321470415540720478142508),(784,13503521126143398363182),(786,124258304303237),(789,131957436235982),(790,131957436039342),(791,131407076245678),(793,32039670540121858879045636),(801,72241804197143180798927044),(804,12950091770787864870978),(810,9445818447062430515375),(818,136901278269492),(824,111225861422538290866479152),(826,1022438075987951764),(862,99135754595085519656919108),(864,309519165997544756919495245870),(866,63475687564417844236139054304015925300),(875,3579091735399373381661),(876,138555311210682),(878,462804790492092631454458246583918480490502),(879,462804790350056340991316879557594156417028),(884,12685058217),(886,77682819061743790233108658),(888,8855473093254163800136),(889,2535593389368158013301776670228502),(894,12618009843414641926169),(896,1098977826827378841),(900,1720444884026638398),(901,314470019275912684102266372134),(903,139104932864213),(912,108203399286036679835312166),(913,13872514559911377379401),(914,299617157098853710880592961553),(915,1769950938648330244),(916,1787965337157812228),(917,11400650838089163833364),(918,1751958533056086060),(919,1823994134176776196),(920,1099005316161675397),(921,1585320401457291293),(922,4685909894469455069254),(923,4686036004055785652309),(924,136905037201604),(925,3547445),(926,3579091736498750930966),(927,3252489),(928,14315015698960621871108),(929,3350797),(930,111225640025578960065265737),(931,9334935305787561263156),(932,3547409),(933,1769972931565568044),(934,1080973868241920017),(935,1139548160853287132),(936,9298240001319292731525),(939,2892057),(940,257515709381291290243394338824),(941,3547417),(943,3350811),(944,2892061),(945,3547421),(946,314470926191642825358326612016),(947,3547423),(948,3252517),(950,3252519),(951,3350823),(952,15503704236),(953,14352044320389790793794),(954,14499618272979467206722),(955,1783483730447679532),(956,85772174852112),(957,16711876789),(958,1842030525603495980),(960,1085494518957334694),(961,14942340130748496445506),(962,3137845),(963,792728653515522181),(964,99517748904069),(965,1126004373065261210),(966,9002984003701568995476),(967,139103388934313),(968,38388007003775089955758153),(970,17181942009),(971,15237582624165011775561),(972,314471832295657678928018063380),(973,9298258023415256023236),(976,13577312605488242360365),(977,3252551),(978,12618144956902162473030),(979,105015844151461),(981,2535593389368158013299027756630036),(983,14020088509751603462227),(984,12581242475301330190396),(985,3481929),(986,9335065929974743187652),(987,126035128804232467466305562),(988,9445872495206566863053),(989,14610298737421724516418),(990,16980091054),(991,80273342496875),(992,756685010740740136),(993,900800198816596040),(994,954843394345042004),(995,9335043411426850447508),(997,3416405),(998,1040441476293132328),(999,1116958684795887703),(1000,314471832406338143370275766292),(1002,14093884498193834369086),(1004,14020088513050473570349),(1006,4612235505416387600413),(1008,1134987379439861884),(1009,80273342496894),(1011,9150544443292870344824),(1012,16711868629),(1013,1080944183911415920),(1018,136905574064329),(1019,963850593599782998),(1021,1035908187637710950),(1022,684627416702812184),(1023,1008886589873487968),(1024,3383655),(1026,3449191),(1027,14093884496543895789647),(1029,1153060609002537147),(1030,12987079847173117173777),(1031,96768365756549),(1032,14093884498192559169598),(1035,3006791),(1036,810728206269186100),(1038,15053047628335000698926),(1040,2576175539736601708340871393149008),(1041,1843368),(1042,3481969),(1043,657604719426961424),(1044,945894393560867997995703713830),(1045,124826092412252981700476978),(1046,36574286151890077655572502),(1047,16711950537),(1048,1085491218744549509),(1051,4612231011163079073852),(1052,102763306898245296610058260),(1055,77380587606836832189685934),(1056,1564844),(1057,1117012568181407864),(1059,16711868569),(1060,1085485721992159433),(1065,14295670941),(1066,1139543209023971481),(1075,1153060609002791125),(1076,14093884496544566927454),(1078,139102516584601),(1079,959370086871089300),(1085,119989023840511190087385094),(1092,7379269648765816537155),(1093,8486258962214796730392),(1095,14020097521897922011165),(1096,8486403092793753395252),(1103,972894627769155717),(1109,37480722203628425615786028),(1110,1139514622057193608),(1112,1013408882406105109),(1113,8052963399303364416785811996065796),(1119,262474119257666047147497807878),(1120,702630816807034901),(1125,77380144848943670346776751),(1126,1013430876733251732),(1128,15503769769),(1129,711649014467035166),(1135,16174760113),(1140,12581242474750769070140),(1141,115465033918161135642271766),(1142,37783396443450693290524732),(1143,8855473082259450224692),(1144,314474553264218049226603929629),(1145,9150490359409638965264),(1146,74960817064825511073480744),(1147,972895730300952708),(1148,36574286156393677283016726),(1149,8043748802220925706372),(1150,1153060609002643644),(1151,1035937876733272169),(1152,5192923329947888899567644306800796),(1153,995412079304810661),(1154,136354877857879),(1156,38388006990268139364401244),(1157,4280081524298089144340),(1159,16711868617),(1162,1139537711398584407),(1163,38387896287281850478157897),(1164,127008761233543),(1170,9150346253019401756792),(1177,5608467797629438206005),(1182,954875284611965065),(1183,116009819324548),(1184,38388006990268139364401237),(1185,77380144799411771899838671),(1187,77380587633871626241040558),(1189,123155570753564),(1191,35666890761360860283920409),(1192,14093884494344268242975),(1193,31435650392705809278074888),(1194,1013429776953188487),(1196,950367285595668612),(1198,1116972980930379896),(1199,108203214796074095909396553),(1200,108202919607636519910301769),(1202,12544276913065118244884),(1208,8892344063958369992857),(1216,886403456061535570322036416582),(1217,1008905280698449961),(1225,684628515542695960),(1232,14093884494344268259387),(1238,11544109215),(1244,109961431023644),(1246,1098977824813858844),(1248,10268442652),(1250,98966314582032),(1257,12618036868861838114889),(1258,12618036870511105556559),(1259,14093884498194169839678),(1260,12618104422856248696854),(1261,940937193163764747767149928516),(1262,1720444882952806462),(1263,3383639),(1264,60450460408816211336028227),(1265,3416445),(1266,3121505),(1267,309521886338974382107604516944),(1268,37783433390988083753369692),(1269,8855193843688987762712),(1270,139104932864201),(1271,103367511432038389123325971),(1272,1540282755446104086),(1273,38388006841633956014825497),(1274,3383679),(1275,3137917),(1276,314474553264204533479919493149),(1277,41209272804524322362035595350922215484),(1278,123709488226505),(1279,7969952822025367494789),(1280,119858781192347),(1281,1067452076055724084),(1282,35062427860563494066364436),(1283,141303955292256),(1284,226513421869150),(1285,977347095474798616),(1286,3137913),(1287,15973802055),(1288,15503605929),(1289,136347495694366),(1290,103367843513964111937658905),(1291,1482918),(1292,77380587633871624093409445),(1293,945861151900920934069114224702),(1294,3137889),(1295,210562987049040),(1296,136349978918942),(1297,1080990361453142057),(1298,977365238222061640),(1299,122060287959206),(1300,141295700902008),(1301,37783212016542351700336700),(1302,35062427860563493932122132),(1303,139104396001476),(1304,279805582297442758076450619465),(1305,35666890770370808653692998),(1306,127008761233577),(1307,36574359997418665878978640),(1308,3514721),(1309,16845881510),(1310,3449173),(1311,954862087519248519),(1312,959376134184804486),(1313,1040435980010930348),(1314,7379508363184359145493),(1315,73752777004220180550230217),(1316,999917878962102407),(1317,10267901980),(1318,689132662241525788),(1319,1035920281728655465),(1320,29319845686868234897358860),(1321,12618036868861838139414),(1322,1139514621653581852),(1323,136905640345652),(1324,1153060609002799292),(1325,1153060608666992819),(1326,139104663568468),(1327,139104663273524),(1328,689132665060360244),(1329,262470492037476332793191841836),(1330,1859774),(1331,11946762375),(1332,9003074084488598683816),(1333,990910679572709509),(1334,1153060609606779061),(1335,136903694934214),(1336,12752068743),(1337,11342700679),(1338,1556627),(1339,16643973207),(1340,124830114018639881152766039),(1341,2007206),(1342,9335025395928627650708),(1343,134153036538004),(1344,67103426624814251013980302),(1345,127006345150633),(1346,977365239832690760),(1347,3579060210201847570461),(1348,9150233644884560715857),(1349,16980091049),(1350,3514709),(1351,9297843613625530097688),(1352,98966314942516),(1353,116558500986964),(1354,117658012614742),(1355,3449209),(1356,1040442028197036164),(1357,1728678),(1358,1139534415481462938),(1359,2105522),(1360,1040424432454123652),(1361,1819512527466643500),(1362,11275280437),(1363,131407076188334),(1364,1153060608667254963),(1365,17614238560735380151456110419145769004),(1366,115465033918152339079282710),(1367,85838345315539249942134796),(1368,132502493905032),(1369,972894631460675720),(1370,4686036011203080978492),(1371,111225344837124888237309997),(1372,16711876821),(1373,972894631594893460),(1374,124809201172684),(1375,117658348167263),(1376,16443564201),(1377,1099002567919771844),(1378,134155586904269),(1379,9335043411976606335181),(1380,2040024),(1381,1724931989905834064),(1382,124259109773476),(1383,16711852185),(1384,16711852233),(1385,9335151498367663227085),(1386,2271904730338006202848682145497134),(1387,3449175),(1388,3137879),(1389,314473646385412919117069566022),(1390,3449161),(1391,257520848090887012944982867976),(1392,13023869734385554604040),(1393,31435650401713008532832264),(1394,2040033),(1395,981897982156111924),(1396,623995533130283236387110584452),(1397,9445872506202488479932),(1398,9298240007366002417800),(1399,132504910110884),(1400,140754200232117),(1401,15385147574505182036028),(1402,37783433390982036238073916),(1403,37783433390982036103757884),(1404,92919873732741),(1405,614064505584184886568753209375),(1406,140750106255527),(1407,131956899045545),(1408,134155586797677),(1409,8855473082259047522356),(1410,1139529467276009619),(1411,13023973340269748404286),(1412,98966248079481),(1413,9335173996566738010164),(1414,1022608294040697906403258064918),(1415,1099010815397568681),(1416,1126034062429536437),(1417,12544308442110800461844),(1418,12544222866021097578525),(1419,13356122247),(1420,972895731106242695),(1421,209463475404880),(1422,2097401),(1423,981897982155882520),(1424,16711950489),(1425,37783433354950489835978772),(1426,1585329197751697481),(1427,9445818463006959935664),(1428,188572754493532),(1429,1126034062765080754),(1430,9003002018649834406021),(1431,3514697),(1432,1585329197751713809),(1433,810733700538114069),(1434,2576175540341064627155384631164976),(1435,684600476050317336),(1436,940937193163764738970586939412),(1437,1035941177416278183),(1438,309521886338902317915691253780),(1439,13577312602188096593959),(1440,277331515939624790701357154348),(1441,1458335),(1442,134153036538020),(1443,14020088509750529646652),(1444,134153036538029),(1445,1153060608667197597),(1446,99136086609449551411879961),(1447,102762974748764479068282900),(1448,34156213174255431157792848),(1449,98966314582046),(1450,8855247886883912065045),(1451,8117540287062857785477),(1452,2072825),(1453,900799097895395409),(1454,9335178535359059820717),(1455,1017934476562047109),(1456,1139543211238162518),(1457,2941257),(1458,87421375184920),(1459,6896643234174050055772321172045844),(1460,1482911),(1461,1126034062429560979),(1462,16711753881),(1463,124259109470341),(1464,38388006841633956014825492),(1465,9002970478057132277913),(1466,1139528917520195737),(1467,1080990362527146057),(1468,139104932782233),(1469,136905573867673),(1470,140754200109209),(1471,61147003104704681136571173945312116802),(1472,122060287959253),(1473,4612235510914549719069),(1474,117658012532766),(1475,12752167078),(1476,14094442945647475433559),(1477,12544348966810663755796),(1478,12544222866020157857817),(1479,1482927),(1480,63477573954810790385986745141834735678),(1481,131957435981998),(1482,972894623742074901),(1483,127007888842916),(1484,16711950549),(1485,15503769766),(1486,16443228326),(1487,136905574064343),(1488,136904298913973),(1489,15503769735),(1490,118761685827731),(1491,140754200305865),(1492,15973802150),(1493,8486475169637500076200),(1494,5132009245120630334746427953217688),(1495,8265145769249046364316),(1496,792726454291046533),(1497,98967322034297),(1498,1085494518152233129),(1499,114852565098911130903347229),(1500,127006345150639),(1501,14020097521899197530172),(1502,9335169515514951745656),(1503,8302007723402242588808),(1504,1724945185656176744),(1505,990910679573217428),(1506,4686036011203080994878),(1507,1013431976781865170),(1508,123709958054101),(1509,98966583017502),(1510,1153060609606951100),(1511,8855473099851636269140),(1512,1035945576267300947),(1513,8855401035659521876039),(1514,127008760733831),(1515,15235268774),(1516,7969952822025031950489),(1517,69521204585161854402232454),(1518,1099002564899315845),(1519,129755862343813),(1520,38387896287281850679541840),(1521,968391031027835033),(1522,1067447680156934276),(1523,3166850113202627131669033295454382120826470417),(1524,99135754491495030840434705),(1525,15503605895),(1526,132504305901737),(1527,11946500231),(1528,8523368653936024158343),(1529,1359935),(1530,516135),(1531,127007888580741),(1532,34897455272798138047227799558209602813957587583056),(1533,626471412655393121881541509252),(1534,8855121781692070961176),(1535,1585336894333083677),(1536,38388006850642804537008153),(1537,117658012622943),(1538,4685981958111478079561),(1539,6641539505101927538740),(1540,12544348966810663952413),(1541,37783322710517593980764220),(1542,15973802182),(1543,73752444949314401467441285),(1544,1360031),(1545,1302567),(1546,4686035992510107918365),(1547,16711950551),(1548,64381941429492603098791988),(1549,136349642825769),(1550,1080973869852729385),(1551,1130537662727880868),(1552,1116958684661604383),(1553,11274723353),(1554,1585336894333083733),(1555,109413353537668),(1556,314471832406347153318309511188),(1557,4462657538736124996885418804805684),(1558,65289669037080275546341511),(1559,999917878961578119),(1560,119860593524862),(1561,1585329197751640141),(1562,524948239253386518023917306009),(1563,10536337424),(1564,1585335794821406800),(1565,8264952076524132671509),(1566,810733705034899477),(1567,15089828501747556081668),(1568,12617949353),(1569,14020088509750529458235),(1570,14093884496544902029359),(1571,1153054011597389993),(1572,1040453574143418569),(1573,122060220833993),(1574,16980025508),(1575,16980025492),(1576,74961259836229473207877752),(1577,12027736547755672788998),(1578,1720444884563615838),(1579,119861063303365),(1580,127006747828393),(1581,9003002018100078477460),(1582,108312969494662),(1583,140750106263724),(1584,127008023158985),(1585,38388007003775639711367199),(1586,1360019),(1587,115465033918161135172050969),(1588,7379508370331318935604),(1589,118761685827679),(1590,68623971425745345577507974570825662468),(1591,1153060609606779053),(1592,1008889887535661109),(1593,132506655146159),(1594,981902380337037398),(1595,140750106263727),(1596,140750106263711),(1597,31435650401713008532815880),(1598,8117540287063193264261),(1599,972895731106521223),(1600,118761685950662),(1601,122060220833990),(1602,31435650392705809278091272),(1603,34155991763780352061521928),(1604,38387896309796550080167998),(1605,140750106263615),(1606,193520556818509),(1607,8523368657784785150088),(1608,9150670547930928717944),(1609,977398225181523992),(1610,38388006990260992337477694),(1611,1134993975838253151),(1612,77380587633871627650302125),(1613,38388006981253793082736700),(1614,38388006981253792948256799),(1615,96768365756551),(1616,122408425186410819356295234),(1617,119688342092277903713206338),(1618,314471832406347149468475039769),(1619,96768365895815),(1620,1909579574628024400),(1621,1121515609998917656),(1622,1585335794821480533),(1623,15238051029315268386903),(1624,1040453574143295654),(1625,1040450275608510599),(1626,1873550777609060432),(1627,1008928926910234782),(1628,7969898772232433639577),(1629,972891882211819653),(1630,73752444949314404689027219),(1631,136349710483552),(1632,262463237744553761983627837444),(1633,38387896309803697107091548),(1634,38387896287281850679541852),(1635,5132004294267241344913696802619550),(1636,14093884498194169970782),(1637,15973802153),(1638,12101960372664677203976),(1639,108203214755541699263078479),(1640,1585336894333091871),(1641,104465551450281),(1642,1896081971496255592),(1643,8228243265655498244148),(1644,38387896287281850679427103),(1645,12987016787982040137801),(1646,207264452165724),(1647,9335047913926496256052),(1648,16712081624),(1649,140754200207561),(1650,1585320401457192977),(1651,9187451443338951557268),(1652,1085498366040055973),(1653,1787954343518199814),(1654,13872496543863466156105),(1655,16980025513),(1656,314471832406347149468475039764),(1657,8892344072204908527752),(1658,1153054009718317232),(1659,130870499888153826834022420),(1660,117110606307481),(1661,1715924790651093072),(1662,16980582616),(1663,118761685328007),(1664,35666890770370808653692950),(1665,314471832406347149468475236381),(1666,32038674249289998237229062),(1667,981897982155915292),(1668,1139544860304974025),(1669,4612122919273994035229),(1670,37783396443450693290205213),(1671,36574359997418665878995024),(1672,1728702),(1673,9445872513900344737965),(1674,4686035998008270037021),(1675,4686035998005518393373),(1676,130857387409577),(1677,1153060607593250989),(1678,36574359997423613681320009),(1679,1153060609606951132),(1680,1433769),(1681,12618144968447303016470),(1682,1067452079008948356),(1683,118761685827750),(1684,15089778950056423038980),(1685,7785431306752970793092),(1686,1035950523265114246),(1687,69521204589670402100879494),(1688,8486475169637500256390),(1689,8265100695865148883040),(1690,14093884491596093440062),(1691,34156213156237184021954608),(1692,136349710483484),(1693,139104932864215),(1694,14093884494345812033598),(1695,1117024664486838368),(1696,972888031773270164),(1697,1008928925903593630),(1698,9445872513900345000093),(1699,1098994319703179412),(1700,9445872513900345131181),(1701,118761685926095),(1702,136904097587413),(1703,111225344864159682557190192),(1704,139104932765849),(1705,9002984002601856114836),(1706,118757524570133),(1707,1859750),(1710,1008926177124515936),(1711,9335025395928628043977),(1712,1139528917520589001),(1713,8892303534860459868296),(1714,1121523315975774305),(1716,8523368650087397916807),(1717,9445872510600199495868),(1718,9003002018649833898131),(1719,262470492037476332790507159556),(1720,972894630990479507),(1721,134155922342052),(1722,134156258009284),(1723,9335047910074916995096),(1724,851279296895164548),(1725,9445872510601273245907),(1726,1589837196834963539),(1727,122060489294039),(1728,118211795820692),(1729,136905372737752),(1730,122060287959187),(1731,4685968444013859700798),(1732,1153054011597381808),(1733,9445818463005751771311),(1734,15237542081323005001798),(1735,122060220833945),(1736,130857387614409),(1737,1585320401323089951),(1739,2105510),(1740,1693419988264484949),(1741,99135939067026007887781958),(1742,815248301188522150),(1744,11879653542),(1746,102763306875732796166021140),(1747,37783285731459403904360470),(1748,959382182840967316),(1749,2040049),(1750,15503532103),(1751,1892524),(1752,96768366002309),(1753,136351522816152),(1754,15436030071),(1755,954848886466486293),(1756,129755526832261),(1759,990909029500002437),(1760,66498890031625530464845957),(1761,12618144951404268347417),(1762,1071983720075411625),(1763,1008928926708908185),(1764,1008899235196436532),(1765,12987079838376689066064),(1766,106390158108042179981795401),(1767,103065095523207542730907665),(1768,343046003027137383000660290911573294743705),(1769,8744680039376146169992),(1770,12148088967),(1772,118761685925983),(1773,9445818464106471563440),(1775,134705074331846),(1776,299617157098894247125865693201),(1777,14020088509751603191861),(1778,299617157098853710880123256861),(1779,4868332967303595988703676942385288),(1780,1153060605579886766),(1782,14093884498193834369118),(1783,15503532179),(1784,1585335794821480477),(1785,2072757),(1786,1585320400853270605),(1787,12148088853),(1788,933444573054567718107344601165),(1789,98964503207961),(1790,102763306898245296610058265),(1791,8855247895680609230900),(1793,11745435807),(1795,42540184495352216104079571086688682153),(1800,1153060609002537137),(1805,102265924141192),(1806,8892371092701483180185),(1808,15503532168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514247 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2072140c18b1229 0x98c70e47138efa 0x123414089a5154a 0x208a40ecd3f122a) (w 0x34fc40e892d01ce 0x24546a88915091a 0xed634f83b481cf 0x17f41a48d751575)) (q (w 0x1184240481d8d42 0x228269fc6a10a3a 0x9fc6d94d518546 0x29a62fe8a689ab3) (w 0x25d20cfc19f0515 0x12226adc87f00c6 0x4400a83350202 0x1a843038c57002e))) (q (q (w 0x1a842978d449acf 0xda43698c569a8b 0x1b4c68f43699a3e 0x365633e84809aeb) (w 0x367e4968aa51349 0x232a6d1c4150ca5 0x232e17087bd11be 0x22626ddc86d1131)) (q (w 0x19fc5b98dbd854a 0x2dce35082ed179a 0x7fa134c7bd04d1 0x1b543c7824f1b16) (w 0x194a127c5fd0cf6 0x93c1b44d8b8886 0x357a127c5251a3e 0x2ddc3784d5f8986)))) (q (q (q (w 0x69c33f828a8de3 0x16425bbc2ed14da 0x1f9c25d8dd7886e 0x6e43de47e78466) (w 0x359c6bd87b49bbb 0x359e29286a118ae 0x19f424c80150669 0x359c3da8b05063e)) (q (w 0x25b224cc52518ae 0x288e51189730b9e 0x108c582c50b0af9 0x31dc0d581fe9acf) (w 0xbb44058e11189a 0xbb44658ae69af7 0x2aa4178859a9197 0x3212554c5fd14b2))) (q (q (w 0x174c493889100ca 0x624497843910d6 0x10646d98a6915ce 0x17f435b88cb05da) (w 0x24ea465c06b154a 0xbfc5834a699af6 0x152446f83250aee 0x2f3440586c714d2)) (q (w 0x13dc35786a11196 0x2a94554852b0a3a 0x15dc6be8a329017 0x2dcc6cf48cb8d5e) (w 0x202e40589130d6e 0xcae195832d091d 0x23a196c2ed14a9 0x2956453808f94c2))))) (q (q (q (q (w 0x15436d8aa5054a 0xacc1824a6980d6 0xa6a159cd3510d2 0x91c0b688ef038e) (w 0x1ef40c4886b0862 0x36cc49a8dff1082 0x1ac2a486b7154a 0x202c53482ed05e2)) (q (w 0x2c1e07b80b49553 0x156648b86690ab1 0x120248bca391661 0x22825b9c3490986) (w 0x1dc2642c93510da 0x1c1c17f8b891a26 0x196c49787ed13ea 0x10ac68e8c050af6))) (q (q (w 0x2c025c4c5490d5e 0x209447786410b2e 0x10c412387f302da 0xd240c4886b1662) (w 0x15243508b89124e 0x21b41528c850bb2 0x2c060e582948c83 0x1ac3208df31b65)) (q (w 0x29a440586b7154a 0x365437d46419552 0x36ec496480b8d42 0x19044898aa5054a) (w 0x29a62138b048c83 0x17de45981130bed 0x1882554cc551385 0x274a582c7030452)))) (q (q (q (w 0x1c543204b8993ba 0x21b449746418ade 0x35ee59889c498ab 0x15436d854914a9) (w 0x31543088a0e94ab 0x197c4348703091e 0x27d454b86bb0cb6 0x1abc3f687f113be)) (q (w 0x1b6c49a808f1af6 0xa9452a864100aa 0x23e4368aa500d6 0x12c2808a090759) (w 0xd2414d81b300a2 0x2c0444d85591126 0x31343fe81ab1082 0x228407f80eb04e6))) (q (q (w 0x23c6d988a71326 0x295432086b70db6 0x146552806b054a 0x190402885d91909) (w 0x146552806b054a 0x15ec2bb84fd04b5 0x3fe1818708811f 0x311a27ec4c31a81)) (q (w 0x19062fe85d98e2a 0xd2426180850765 0x1d340c4887090db 0x264e20c886d0c82) (w 0x14ac51b868f15cd 0x10341b484f70a3a 0x98c2ec864f0832 0x2154504c5fd0e2a)))))) (q (q (q (q (q (w 0x21f242ac0510d5e 0x20f451c8ce50312 0x1abc49a868f0d76 0x1fb46348d8c941f) (w 0x10ac32f868f0af6 0x1abc0d28a0f1a3a 0x21541c280510ade 0x277c4fa8b8890ab)) (q (w 0x29562ce8bf5141f 0x24fa5c4c1a5124d 0x2b9c27b8d5f1b7e 0x9dc1ab84091196) (w 0xd241e58d3f075e 0x2e24261808510da 0x9de42a80510ade 0x20f451c89930af5))) (q (q (w 0x1abc13b868f0d76 0xefa13bc85500a2 0x9da1dfc5e10bc6 0x228213bc48d1806) (w 0x20cc44d8a090992 0x1abc13f81ed122a 0x9dc02888a7166e 0x144677888c90ab)) (q (w 0xeb242ac85504ee 0x24fe1ab88cb8692 0x28224c9c2a310a9 0x2b6a504c0510d5e) (w 0x196c32f8083127e 0x2cc435d841910d6 0x13243f688330af6 0x282449a8c05124e)))) (q (q (q (w 0x14435789931276 0x264e151892e927f 0x9dc48a8855127e 0x24fe04188ca84ef) (w 0x9dc2a48dfb10a9 0x21561ab85ba84ef 0x9de13b8cef00a1 0x20ca187c30f14e1)) (q (w 0x2a641d74a098992 0x130c04283cb0692 0xa8c5814a9997ee 0x277c4fa8aac966f) (w 0x22825c4c2ff0fda 0x357a601c89b0b96 0x10241c180151a12 0x2144368d3f075e))) (q (q (w 0x21b61a486a10986 0x1132623c6f11806 0x193c20683690a56 0x98c38a85d90312) (w 0x123443683698bfa 0x168262ac0510ade 0x315c0088015066e 0x219c3dc840d002e)) (q (w 0x98c38a85d90c9e 0x1adc26b85fd0d42 0xa546ee88fc8bb3 0x168434187151082) (w 0x17f42ec834917da 0x15bc350848d18aa 0x2fdc1fa45d980a2 0xfd6028848d0bb2))))) (q (q (q (q (w 0x25e22ecc0110669 0x249a3dcc9b50ba2 0x224a62ac92f0ba2 0x2cda634c89b0ba2) (w 0x1bc46238349045a 0xfd413b8051091a 0x2a640d38914845b 0x2bfc5384277972e)) (q (w 0x2344208827706fe 0x1441fa822d1996 0x260c4894051891a 0x33e46de422d80a2) (w 0x144489822d05da 0x9de07a8958845b 0x21a21fac8230459 0x1341d449138cce))) (q (q (w 0x298445349838766 0x1ef41898cd2966f 0x11040084c858d0a 0x11744f74cd38872) (w 0x33e602889a893df 0x33e667c818b114d 0x156c0d98c1111b5 0x268c30985590b76)) (q (w 0x25ac1ae86af06d2 0x1aec419880100a2 0x1abc246889910da 0x33e434783f500a2) (w 0x342638a824e86d3 0x28263578a090d75 0x22840be88870ab6 0x342467c868f0316)))) (q (q (q (w 0x22621b4c3f506d2 0x1744684896b10da 0x3dc6e4486d988e 0x21b41b48899125a) (w 0x311e246805107ea 0x1c5c5bb4cf98316 0x8cc3408acc9a83 0x156c18788869abf)) (q (w 0xbdc3fe88a70ab2 0x4ec2d88c4101d6 0x22340d38d5f1126 0x14946848cf91142) (w 0x12344368369188e 0x902075c3f500a2 0x1b6c151892d034e 0x6a46af424180a2))) (q (q (w 0x350449d42f797f6 0xa8c12085250d42 0x301a187c3f501d6 0x24d42ac836982fa) (w 0x342429286a11a82 0x249a2d8c2a30482 0xc3c2d88d4105ee 0x149408c86a10546)) (q (w 0x3ae1fa80eb0482 0x226c028818b1339 0x35044c9424181d6 0x267412085250d42) (w 0x3ae1fa805101d6 0x2e1a120c3070f15 0xb7407342f78382 0x146116805101d6))))))) (q (q (q (q (q (q (w 0x3502073c0eb0502 0xfd407386a10a4a 0x1cb43bf405180a2 0x3ae1b985c481cf) (w 0x8b64db842b077d 0x227a140c4b914dd 0x19dc24f42dd80fa 0x117c253849c861f)) (q (w 0x16c6688849e87eb 0x289c17f853f0e11 0x188c606478b8536 0x75e0eb83248c47) (w 0x33a2436cc570901 0x7cc1dc84410c5e 0x269c38c89c8913f 0x120c13b84809327))) (q (q (w 0x29be2ed8d4e84ef 0xef41e18867089d 0x2e1e230851b0466 0x1d3c2274c07930e) (w 0x1b4c28d83bd0786 0x15bc6bf8a94889f 0x311e151892a8e9f 0x146c369889714da)) (q (w 0x1543a78d7f00aa 0x35fc58e89968e9f 0x113a3a7c74f00aa 0x113e28d8591031a) (w 0x24a267cc2a31129 0x22545368d098546 0x1b4c5d38c071526 0x113c2248b870ade)))) (q (q (q (w 0x11263a7851b0b22 0x4fe36982bd027d 0xe0463788411485 0x4c09e80bf094a) (w 0xf0c0be8187027e 0x11943698a9d0a36 0x1c5c2b18449095e 0x180c1788496817f)) (q (w 0x1a5c35084d4827b 0x13c42248a8b0df6 0x2fc28d86d30e2e 0x1bea09fc8230316) (w 0x24aa15ec677190a 0x265a227c92900aa 0x261a26ac8970546 0x113c26a805519f2))) (q (q (w 0x161434b84f18d42 0x13d40c580bf14da 0x1b4c38b8823057a 0x208c545813f0a36) (w 0x13c454586fa827f 0x29b4411813f13da 0x2fc38b86d30a36 0x33e422740bf8316)) (q (w 0x1f1209fc05500a2 0x24da15ec05100aa 0x13c64948b0b00a2 0x271c48a85591361) (w 0x14438b824f16ee 0x93e41186a10a4a 0x308425d8975139e 0x1c3c028856f1426))))) (q (q (q (q (w 0x2bac2cf880a89eb 0x149438b8c4d05da 0x10dc2078dc08a37 0x149438b87e717f6) (w 0x25d22c8c3b90d42 0x12644e78591049e 0x1c3c05f87170a36 0x284c61084f500a2)) (q (w 0x93e2b780510e1e 0x261c67782a309e1 0x225438b856f163a 0x375a127c823049e) (w 0x159424c44f18aca 0x126622f84a7093e 0x33bc62344f5932e 0x33bc27a8499112e))) (q (q (w 0x208c12780bf0e2e 0x34244c344998e1e 0x25ec44a8cef1a76 0x93e12788230932) (w 0xa5c06083070281 0x125a0a0c27b08ce 0x12842bf83330c1a 0x126625789fd093e)) (q (w 0x159424f85891a35 0x2fc24c85811676 0x19dc68944998e2e 0xa6418984990cfa) (w 0x299c50882970b36 0x1c5c0c3817d0282 0x2f1c37d40bf817e 0x19e43428a8b0b0a)))) (q (q (q (w 0x2fe38b80bf0cfe 0x5066d8808903cd 0x2fa24cc6ab1b31 0x11ac0c38cef0206) (w 0x182410c40bf849e 0x146e208865289eb 0x24aa2bfc7171639 0x15fc02a84d519de)) (q (w 0x266a05fc0bf049e 0x2fc411424f8d56 0x31d402a82c68aff 0x15fe0c5857e858f) (w 0x1a7c2d386810939 0x102400a83808b03 0x11262b184488b0b 0x1626346868f1251))) (q (q (w 0x1646373865b0dd5 0x128c25084ed0ad9 0x167e1a485a489db 0x78a306c5cd0d79) (w 0x78e0d485a7005e 0x4e636a82e10271 0x315c35ec5230901 0x119c13d80c08dcf)) (q (w 0xccc19a849c8183 0x1bae3c28704893b 0x14343e285950031 0x17ea2cac4f70a0a) (w 0x2d22fdc77d1026 0x48e34e877b0246 0x2ea2387cd5717a9 0x7cc0e38771046e)))))) (q (q (q (q (q (w 0x29946b28cc88e9f 0x23c442282ff13ea 0x24a40c088b7111e 0x262c2a486b30246) (w 0x1dc65ac89888247 0x2dc53d41238246 0x25ec65582810d86 0x25f2091c1190246)) (q (w 0x237a091c1231642 0x5dc46b428184f2 0x25f4602898a8f0b 0x2b242658a0b1956) (w 0x48c4bf81190d6e 0x274a091cdab130a 0x2bb2265c45b0aa6 0x1444be4553805e))) (q (q (w 0xc5c65347e780aa 0x2a645ed880b94e2 0x113a409c0850692 0x1ce2227c92b00a2) (w 0x27b634c85a71a4a 0x290e1ae842b0e79 0x9a1dac5fd0769 0x19242af402787ae)) (q (w 0x363c69684a087af 0xe422afc4ad08be 0x2d3a324cccf06b6 0x32443d4a6d8d1a) (w 0xfd61c083f490f7 0x2df253dc3810949 0x2fcc3ea4a998e36 0x20dc23a4a9d93ea)))) (q (q (q (w 0x39e0738248906f 0x276a575c82516fd 0x33524edc33b0be6 0x15dc66187f10cb6) (w 0xd9c2da4b0b8d56 0xa943fe43678b6e 0xf0c2b183f4969f 0x20de346883687eb)) (q (w 0x37125bbcc410f81 0x34d438487fb0c22 0x276a5c3c333066e 0xccc25049db8a1e) (w 0x12cc6e34ba7866a 0x12945d383c70782 0x18b25e3c3350666 0x17062e285c1046a))) (q (q (w 0x17025f9c4ab19cd 0xf0419983370c62 0x14fc2c6849c97f7 0x1aec41989f50c2a) (w 0x1fec2e586b10c26 0x1c5c3f0868b17f6 0x2d122c6cba112ba 0x9cc374829503ae)) (q (w 0x208c2c686a703af 0x172c6cc458d85fe 0x12d4254895d0f8a 0x21642158a9704a2) (w 0x1274363886919b2 0x234c2b686870aa2 0xcd419b8b6904e6 0x35745fd87fb0d62))))) (q (q (q (q (w 0xf1c1dd83c10b1a 0x1e8c1b3449d8d4e 0xa8c4ae458d8f76 0x2f1c3fe8699168b) (w 0x24ca5d0c49d1032 0x127624e8819178e 0x18c458e87110f35 0x12744218331066e)) (q (w 0xf1c1dd83c11742 0x32940b98d06893b 0x1f145b488190d2a 0x12ac29f856d0ffa) (w 0x15bc25084a50972 0xf0424e83350666 0x35725d0c3bb078e 0xf1c1e08ba1182e))) (q (q (w 0x18c43cd4ba18776 0x301e2e087fa978f 0x1b9442289f50faa 0xf0419983370c62) (w 0x257434586c9093a 0x129c2404c219742 0x144c6ae87c50d52 0x6461084f70b2a)) (q (w 0xb2417682eb0fc2 0xf1c1e083350662 0x1aa424042eb8776 0x30863538bc68b2b) (w 0x311e19b83310776 0x31643e04c4d8afe 0x1c1c3638b1098b3 0x311c3518335066e)))) (q (q (q (w 0x2e844ae86ab093a 0x15445b488d28d47 0xf046268d5d0d46 0x301a351c3c70776) (w 0xccc19b86310b96 0xa945bb48d38782 0x1a343e28be30ffa 0xbac35588d30d76)) (q (w 0x2a5c1988ba112ba 0x2572175c6a310b2 0x3472351cba111a6 0x28345c348d38aa2) (w 0x2a94252853f0d76 0x1a8c17588190d1e 0x12745d0895d0d56 0x15ca175c3350666))) (q (q (w 0xbac3f1449d8a0a 0x1f042f2881885d7 0x1e6a351c2a50546 0x2c464218a0d8d32) (w 0x2dde26082c71419 0xcdc31886db1419 0x1f825c3c3310776 0xcc419b8b87057e)) (q (w 0x25725c3c1cf04fe 0x25725c3cb870542 0x2e863cd84c1057a 0x18c419b86a50902) (w 0xbac63a83350662 0xeec1e083c704a2 0xebc041845097c7 0xcc43188c478752)))))))) (q (q (q (q (q (q (q (w 0xf041e382510666 0x31365c387c10776 0x31342938cb90201 0xcd41998331090e) (w 0x2e1c3e0827f04a2 0xeec1e086a517c6 0x18c43528ba1078e 0xbac63a8331066e)) (q (w 0xeec1e083c704a2 0x2e42e581fc9743 0xcdc3188a0d12ba 0x1f0419983310f7e) (w 0xb1c63a87c5170e 0xeec1e382eb1742 0x11a462340b98782 0x94419983310c62))) (q (q (w 0x20641dd83c1078e 0xcdc3188b770172 0xf1c12882eb0662 0x20620fec3bb0782) (w 0xcdc19880b91842 0x25741758c75057a 0xeec1e083c703fa 0xcc45ec8b4e83fb)) (q (w 0x743e287c1066a 0x9442618b4e88d3 0x1f041dd83c1078e 0x2e440c846903fa) (w 0x31d400e87c503fa 0xf1c1dd83c105d6 0xcc419b86311622 0x1b6c1dd83c1078e)))) (q (q (q (w 0x2c46260848088d3 0x2c4413986ed15e1 0xaf416388430982 0xcc419b84690fc2) (w 0x9441758c75066a 0x20641dd83c1078e 0x743e242518172 0x94434e86a912ba)) (q (w 0xeec1e082eb18ea 0x2e605c8819078e 0x1f0405c85cf180d 0xccc19b863103fa) (w 0x31643fd40b98782 0x2e419885cd0bb6 0x94619b8bc683fb 0xb1e3fd8c050fc5))) (q (q (w 0xbac63a80b91542 0x11a61e383bb0782 0x11a46ae84bd0d85 0x31d43df80c70f8a) (w 0xf1c1dd83c105d6 0x7f60fe869d04fe 0x7f60fe80670f81 0x7f46ae8bfb058d)) (q (w 0xeec1e082eb18ea 0x28320fec0b9078e 0x15419883370c62 0xeec1e082eb18ea) (w 0x2b3c48a4469878e 0x357425e87b48ddb 0xeec19882508f6b 0x94623487c50d36))))) (q (q (q (q (w 0x1f1412886ed058d 0xbac63a81fd08d2 0x2e41e383bb0782 0xcc41e382510f6a) (w 0x1f1419a83bb0782 0x13146e841fd88d2 0x1a943cd42518d36 0x1f1419883370c62)) (q (w 0x31d415e85d7003a 0xf1c1dd83c105d6 0x2e605c81fd12ba 0x27320fec67914cd) (w 0x1e6a15ec0550d22 0xb41d642c79586 0x168410983e30362 0x3d424342eb8f36))) (q (q (w 0x3de07b886e88d3 0x1bb6038807b0fed 0xa14335866f1679 0x25e2395c6910e56) (w 0x28cc55284fd051e 0x123455f8b830cd2 0x5dc28686b714ee 0x13f628289d0851f)) (q (w 0x1ed621185090af9 0x7aa311c3790c45 0x7ae0f9820b0426 0x2d5a0fbc1f71275) (w 0xd244ac420b8072 0x1f0661188a68f7f 0x35fa3dfc7bf1575 0x2b3c3e0486f8ad2)))) (q (q (q (w 0x152c52147c1939e 0x2a8656789ce941b 0x151e2a3841b0e79 0x6843f1827b1685) (w 0x26b63e08a73135a 0x7da561c45f17e5 0x1afa4d6c98b135a 0x36b439e4af18d36)) (q (w 0x43c2a58a0d136a 0x266a59ec42b114e 0x2b444bc8b3d0fd2 0x1c7438d89a91396) (w 0x2a844d688e715e2 0x262c4e781f70f82 0x1f060d487e283ef 0x26b62cd827903fd))) (q (q (w 0x17742cb81931241 0x36d2550c9790f72 0x1af46184af19966 0x117c2b2856318ae) (w 0x1f0449046bd8d4a 0x1f064bc85dd1542 0x7040ff82c10539 0x2a86639827b16d6)) (q (w 0x117c1e58c7f0fc5 0x248259ec98b0952 0xa8c152893b034e 0x2cf45abc8a7169f) (w 0x262c0fb8d81006a 0x2dde5ab81f6967b 0x139c37d8d0d13a1 0x365c2b6867f0626)))))) (q (q (q (q (q (w 0x26a40bb8b170536 0x2c6429f86bd06f6 0x12b43528d8f1902 0x1f043f188c908be) (w 0x2ddc0728a6101e2 0x2cf40fb898b006a 0x12b435e8d8e86f7 0x33345cd46bd9316)) (q (w 0x254c3f887b915ba 0x14c4bc81d90afa 0x1ecc29f8ca88f83 0x22c2ee8be9185e) (w 0x220c21687c11242 0xce40c4812712f2 0x121c01c848509ee 0xdec352845f095a))) (q (q (w 0x26a40fb898b167a 0x103c62b437b8d7a 0x117c19384a109ce 0x7dc1bd8b568d7b) (w 0x148c28c801086f7 0x1aa465e420b8416 0x1f8e55f88ec8f83 0x70470d82791505)) (q (w 0x254e5a781f691db 0x293e52781ab1b5d 0x16423e0c4630f81 0x1c9216bc2d70bea) (w 0x1fe2392c68b0a1a 0x15dc061866b19ee 0xb54286828f1706 0x274434581811192)))) (q (q (q (w 0x26a40cc854b00a2 0x239a0d2c1a51276 0x262c0c581a502ee 0x229c1bd899b03ee) (w 0x14343f141a592a6 0x29fc52789bd0592 0x2744552893b0d52 0x262c0d2899b00a2)) (q (w 0x24ea147c37b03ee 0x6941478aa516d2 0x2cda147c1f71352 0x24844a981f70542) (w 0x694411828f034a 0x7de2b18d7e834b 0x1dea147c6991ae5 0x98c0f0437b8972))) (q (q (w 0xd2e1a584688fc7 0x2bb2234c51f0909 0xd345ef83b3087e 0xd405d83329243) (w 0x137e30284de92a7 0x26f61dc83c30a71 0x42527c5491935 0x6f247dc8fb06da)) (q (w 0x1e3c075881904fa 0x1a7c2cb87310326 0x2b9a075cdff1606 0x6f6273840b07c2) (w 0x1dd465186cf10d1 0x163213ec7a90f46 0x24aa1fecc3307fa 0x2e4c5d4458d921e))))) (q (q (q (q (w 0x3408047318e9e 0x20a40d9878a94c3 0x16ec0d98a268f17 0x1e2c29f84a306ae) (w 0x2b9a3c5c80113ea 0x249a21dc43b0886 0x2f043ea4b17921e 0x24d45818a08966f)) (q (w 0x113c49c868b125e 0x52259ec55b091a 0x1b8c37082c91916 0x217c42b876713c6) (w 0x376c2f886110c2a 0x249c59e8263164e 0x233c2ad810f105a 0x61c0be888d115e))) (q (q (w 0x1b2449788230316 0x123422789390d16 0x2a720a4cae5126e 0x37b2371c5bb0366) (w 0x1aec41989f506d2 0x24e4345892f0d62 0x2c0c49a848d089e 0x2b9449b81490e3e)) (q (w 0xda62788ae68293 0x154a278c66308e1 0x6a42d185a707ce 0x12943428b4287cf) (w 0x1544467853f06ae 0xaa22a9c5491256 0x248c39c8355079a 0x15340e783851262)))) (q (q (q (w 0x24dc572892d0a86 0x1ce651c857c8553 0xaa42f88b1b0dc1 0x24a428286c90d22) (w 0x24b46d589350856 0xaa649b866515ca 0x17342da87391011 0x165c49788ef0d62)) (q (w 0x1ce649a842b0b26 0x154c39c83e70551 0x199436d89290a0a 0x2b944968dab0d32) (w 0x152449587e9126e 0xaa649b8ae5125a 0x1fa42b985051251 0x301442e892b1472))) (q (q (w 0x10ac33286c910d2 0xce427886c48aa7 0x1fb426787cb13ea 0x279c2b985f10fde) (w 0x199436485050d22 0x27d436244f18856 0x199435986c90fda 0x24a43f4892b0af6)) (q (w 0x10ac2a9892f09e2 0x36ac49a82a909e3 0x24ec49b8ae5125a 0x154e5b185ba8553) (w 0x1b1239cc5d5169a 0xdf464046c59596 0x24d4278893a953b 0x2b944968b1d0e36))))))) (q (q (q (q (q (q (w 0x23bc358873889e3 0x12941ab80b7125e 0xa5c14d86850366 0x24d4483888d061a) (w 0x233c29f8b1d0e36 0x13c42a4892b0aa2 0x5dc572892d1276 0x24ec2788551119e)) (q (w 0x24dc572892d0552 0x143421886c4816f 0x6040c488af10d6 0x1e62154c6650d92) (w 0xaa2278c5490d22 0x2c5c49585490d66 0xaa64938a99126a 0x249c362cad11251))) (q (q (w 0x19946d38937016e 0x249c417892d0d66 0x281239cc937016e 0x1b14502c5050d22) (w 0x223433287390236 0x249c417892d0552 0x249c2c68937016e 0x163208dc937016e)) (q (w 0x20bc496811b0a92 0x24ec49b80b7124e 0x46e1408324816f 0x30f44f486691459) (w 0xa0634888af0a1a 0x1544467830d0b61 0x9f41b342a98a7e 0x1a1c27986d884fb)))) (q (q (q (w 0x110467a42c38586 0x94c3de8e1089e7 0x352c2ff8cd684a7 0x3d40d885a5093e) (w 0x1a94256848704ee 0x1b9c573427788be 0x13bc343458d8d4a 0x121a2d8c0bb093e)) (q (w 0x117c2d884850d7a 0x17b22d8c5970d4a 0x1b1662b86bd8bfe 0x20642d8862315ce) (w 0x241c49a819317ee 0x31542ee85d70b2e 0xea2373c6a5124e 0x1ce66248373037a))) (q (q (w 0x2a661d481bd0945 0x6a45ef864b03d1 0xe845738d85078e 0x2a641ba88490882) (w 0x206258bc34905b2 0x2c5c1d9807f1b0a 0xd2416c8a9906ea 0x7644a98298962f)) (q (w 0x6f457383b315de 0x2a641ba8b1709ce 0x2c0c2e98849120e 0x360416c8739125e) (w 0x2a82373c6e70692 0x64c5fb8819161e 0x177448387398d4a 0x165c49385d7126a))))) (q (q (q (q (w 0x1b9e37384a918aa 0x16c2550c5630b19 0xa944834b17801e 0x121c01a8d729637) (w 0x2c5c54e881906a6 0x168254ec6a508be 0x2b9c62b848107d6 0x165c352845f153a)) (q (w 0x2eca54ec45f1a96 0x234254eca9d095a 0x65454e449b8936 0x1ce62cb8739153b) (w 0x3942d88c57090d 0x16c6352845f095a 0x122258dc7391635 0x185c0d884f7006a))) (q (q (w 0x169c49c85f10c02 0x16b435287470bda 0xf1a3a3c6310b2e 0xd4c62b85b11966) (w 0x180413b45b188be 0x16c213bc6a50bda 0x2c6c4468277095a 0x9de54e86230e72)) (q (w 0x21aa2d8c0671259 0x175c49a47398e4a 0x12a454c4a9d924e 0x1aac51b85890692) (w 0x3ac22784f71276 0x106421b8439125a 0x315254cc409089e 0x106451b4b1b981a)))) (q (q (q (w 0x2a6458d8b3d89ee 0x24ea54cc40d0812 0x161c2514b1b8d56 0x6f458d8a99125a) (w 0x162254cc44f0812 0x6f42048a991906 0x6242264a99889e 0x6f46bf84a5073e)) (q (w 0xf8457384e9089e 0x127a5a6ca990a52 0x6f424f4b4f896e 0x13641f08ae709d2) (w 0x2d3466f844f0d6e 0x35fa294ca990a52 0x13a429484a5073e 0x6f42278a9915ce))) (q (q (w 0xe7c26c452987c2 0x13a40de8d7f094a 0x1adc29483e10a66 0x11544a78bca873f) (w 0x14dc27b839f1256 0x22342948929125a 0x11c0e1439f8d72 0x11c424789d90052)) (q (w 0x1fb43e589df08ea 0x11542a485730fde 0x2d3c0bf844c8387 0x106449d81c31256) (w 0x24e434581bd09ee 0x4640a2892d0a52 0x13a41cf83e11636 0xf8429985370786)))))) (q (q (q (q (q (w 0x70e2c589290a52 0x2b9c21d84371539 0xe7e0e183e10a32 0x15242b98caf0fd9) (w 0x31542ee89071276 0x24b427b8419124e 0x70c373892b073e 0x1a942cb879a8877)) (q (w 0x1914665444d8692 0xd2435285970b42 0x14a421d83e1089a 0x1d1c49d45338386) (w 0x1fbc4f185330692 0x13dc20c844d0afa 0xe7c496852907c2 0x14ce0e184610876))) (q (q (w 0x17c435cca650b41 0x210449d86170e8f 0x278c2e9890717da 0x1a941a4857d0fde) (w 0x14cc4978b03125a 0x14a449c84f70832 0xe7e21d81c3073e 0x2b9c21c844d1605)) (q (w 0xf840e1843b073e 0x165c2e041c38a52 0x10346658822873f 0x7424f892a8877) (w 0x2b9c28c84e91252 0x161c0e183e1037a 0x1aac51b41bd8876 0x70c34584f70832)))) (q (q (q (w 0x14a449c81bd125a 0x70c59e41bd9276 0x1ab429489390d16 0x24b20dec1bd125e) (w 0x17b20dec1bd0b16 0x6f405b41c38c02 0x10ee4748836837b 0x113638a87bd11f9)) (q (w 0x19540de8d7515cd 0x94c22684f30cae 0x3ac274c5fd0e2a 0x1b6c3328937089e) (w 0x15a42b58ae681d7 0x94e38a825289e7 0x1bda014c0290475 0x6f436986ff0642))) (q (q (w 0x2dfc477893a8643 0x140c27c883b104a 0x24bc3568a370d76 0x103421b8d91125a) (w 0x3ac4918ae707e6 0x24a420c84e9126a 0x113c0de82d90b12 0x13e636d8665126e)) (q (w 0x1bfc6da8de50659 0x10fc33d8597125a 0x3ac19084f90392 0x162449484190d3e) (w 0x24dc22781bd05b2 0x23ba190c6db0cca 0x2fe4294c6111b22 0x20cc41d89f5104a))))) (q (q (q (q (w 0x233c35585510d76 0x22bc19681371276 0xb642c4869f01d6 0x24dc2748935089e) (w 0x28da299c6db0cca 0x199449b856981d6 0x2c6c49b45878db6 0x161a2c5c6db0cca)) (q (w 0x162449485330a0e 0x199449b844f05b2 0x11222c3c58b0db6 0x161c49684af0e2e) (w 0x6f419083e309f2 0x199449b844f0832 0x14541b443218db6 0x113c25787170892))) (q (q (w 0xda636d8665126e 0x233a224c185115d 0x91445544f982f6 0x18fc31c8c33184a) (w 0x24d407589230862 0x24dc22784e90a52 0x241a122c6db0cca 0x24bc31d81970486)) (q (w 0x1bfc1fe8a630be2 0x1b1c3338303065a 0x254438187090e66 0x30940bd88cf0aa2) (w 0x123449889231866 0x20cc4fa8801070a 0x24ec122886b0a52 0x28e441d882507e6)))) (q (q (q (w 0x13a449a86bb107a 0x1a7c2c5858901d6 0xb644948369125a 0x1b6c3328937089e) (w 0x20c70d451595ce 0x184c2db80990366 0x68c49d82f305c2 0xc437f892f1af2)) (q (w 0x19ec2c985970b4a 0x181c0e4834507e2 0x24d435d88331002 0xb642c480eb09d2) (w 0x1b6c3328937089e 0x2c2a018c69f0b16 0x154449d40998aa2 0x5ec467873307e3))) (q (q (w 0x1aec41e8a39065a 0xb642c480eb1252 0x1b6c3328937089e 0x65c48346078b16) (w 0x298c1b38243125e 0x1c0c4a8821f0cce 0x1ea41c2848d0aa2 0x13e449189310eea)) (q (w 0x161c31d8427083e 0x1bfc49d85f10a52 0x20cc4fa88010c0e 0x24d435d883b104a) (w 0xb642c480eb09d2 0x113c26d869f0b16 0x1b4c36d8665126e 0x10c46f285328487))))))))) (q (q (q (q (q (q (q (q (w 0xc428a824310d6 0x24a42c48369125a 0x24dc22782d90b16 0x24d407586db0cca) (w 0x15a2018c32109d2 0xc428e858909ee 0x90e36d8665126e 0xa6536802908e1)) (q (w 0xd9c4978373073d 0x12340ad85610a52 0x1b6c3328937089e 0xf0c27480eb070a) (w 0x24c426d87750f52 0xa433687331246 0x107c3e588011472 0x20d4419883d084e))) (q (q (w 0x26435d8243119e 0x162449d86ab0a52 0x148428e88af1252 0xe14227893109b6) (w 0x24d401884f701d6 0x1b6c332893709d2 0x27d413e892e8053 0x20cc2c985971002)) (q (w 0x1a3429a86bb0392 0x1234498892308d6 0x15bc34f80eb070a 0x24dc22785290d56) (w 0x107c21386db0cca 0xea20e4c4e9126a 0x12a46b0834911f6 0x5140e48a368487)))) (q (q (q (w 0x24a42c484f701d6 0x24dc355844f0486 0x21aa0e4c6db0cca 0x2b9c1f98245030a) (w 0x28e40e488af0a62 0x1aec41d8825107a 0x162407586ab1252 0x199449b844f0486)) (q (w 0xc84014893b0db6 0x15fc49640298062 0x15442bd40298052 0x165c11a85c48063) (w 0x3ae315862d06e6 0x7264578c3d14d9 0xff211ac07d1a55 0xee46a14243984a))) (q (q (w 0x9f65828706848b 0xdaa190ca111675 0x1061c883990082 0xd9e2a6841b0ae5) (w 0x275c30882ff1a31 0x1aac3f689f50c2a 0x64e2cb819286d3 0x165c49383771469)) (q (w 0x98c49a8b030bae 0x24e21b5c0b703ce 0x24ac22786af0e4a 0xe7e0d181de8723) (w 0x32c21fecb1b016d 0x13462a84d70936 0x107e2b786b700ea 0x346068863308e1))))) (q (q (q (q (w 0x202c05b841f06d5 0x107e03a8ab086d7 0x202c05b86b709ae 0x18bc328449b8ade) (w 0x40404e8c5a89d3 0x7cc05280b3030a 0x15dc20c84f704d2 0x1c5400680130af6)) (q (w 0x1b4558409d8d42 0x249c2548928814b 0x129227ccce5195a 0x2cbc1cb851586ae) (w 0x12a4493842d00c6 0x1a2c35d883d08be 0x107c27c84d90a7e 0x21ac35d883d1472))) (q (q (w 0x2dc35b868b014a 0xdac2b7880b111a 0x63a052c49b07fa 0x2d2c0f38a7300da) (w 0x1c5413186311406 0x29449c802909b2 0x2dc35b856f1016 0xdae53988ce814b)) (q (w 0x27449c43fd8aa2 0x22bc283850d1252 0x33944358577030a 0x13408c826307fa) (w 0x10ac018836a813b 0x4646d9809d126a 0x6fc052409d8d6e 0x3404e8db311ee)))) (q (q (q (w 0x10ac49a86b70232 0x316c49440a58062 0x21044578b9d0a0e 0x77c0d08c5d030a) (w 0x319440c80791762 0x297c134407989ee 0x141c28689390e2a 0x1e40dc844909ee)) (q (w 0x99c35b81191b66 0xdae074824a80f3 0x24bc1c6801b1855 0x31c49481bf0382) (w 0x249c27b84911262 0x36c403a8c2a87fb 0x13dc49383fd1562 0x28e42bb8c8d19ca))) (q (q (w 0x24a4229845d13be 0x31c47c8833107a 0x1abc13189310d76 0x43c0c3892d016e) (w 0xdae231836a818f 0x232a1fec07f15f1 0x206220fc07506e2 0x2c0a1fec3fd18ca)) (q (w 0x79c558831711da 0x253a1fec3fd00ea 0x166a224c50508aa 0x68c40c849b84f6) (w 0x195a27cc1bf0352 0x2fb4300831b074e 0x206413d859b052e 0x98c27c81e900fe)))))) (q (q (q (q (q (w 0xff40df81c11606 0x2ed40c98140874f 0x175c0e0893504c6 0x2a41d3892718aa) (w 0x24a20a0c6b71b66 0x19fc54b8d451b32 0x249c0528a670fe2 0x2f1449c8029089e)) (q (w 0xbfc18d893b0aa2 0x24b40b988cf0536 0x245c49a43fd830e 0xbd435d80c7107a) (w 0x152c08789390d16 0x31e495844f0d5e 0x117c49384a918fd 0x148607a8c0e89f3))) (q (q (w 0x117c6c785651541 0x9ec5d54529895a 0x21403e81911032 0x12b422f892709f2) (w 0x2e941bc8cb680fb 0x56c256855f1b1e 0x14c603e83850ade 0x1fcc299cce51389)) (q (w 0xd5c29f83950f66 0x120c19c84a1093e 0x117c40c80e50a62 0x1f43738053095a) (w 0x12b40268c808a63 0xd5c29f8ae28ac3 0x21ac21684a1093e 0x1f42b0853100ee)))) (q (q (q (w 0x1b9c02984ad08be 0x1dc294892c80ef 0x139c62b407796a6 0x206407282f91586) (w 0x14842508d4b009a 0x1dc49b869b1a9a 0x2a4203bc4ad08be 0x298a03ec1890e72)) (q (w 0x1c5468f42f98a8a 0xa9a04cc09911de 0xe540e987830f26 0x200456e85b90c92) (w 0x248c29987ed0fe2 0x197435581191262 0x249c26d8339125e 0x233c04c850b0052))) (q (q (w 0x1b4c29f834f09e6 0x24b4373893b04ee 0x337c2408c570ac6 0x22bc34484ad08be) (w 0x266345893916ea 0x12b404c83571901 0x12b422f8d4b1b1e 0x74e3508ad28133)) (q (w 0x74c573871510cd 0x13e20e9c4ad08be 0x3d4526833300fa 0x1dc23585ef024e) (w 0x117c25684a10dce 0x352c0e9893900ef 0x24ec35584ad08be 0x24ec355807680fb))))) (q (q (q (q (w 0x74e35588d280ef 0x24ec2bf892d16a6 0x249c03e89350132 0x2dc03b89390052) (w 0x1f635b80b680ef 0x24da04cc0fb1831 0xe3a05bc07d04ee 0xa9e27b8d530d12)) (q (w 0x1a2c1318a030ca1 0x1fc454b86bb1b66 0x2c2c2bb88ef0c26 0x117c1538ae7082a) (w 0x24dc35586e700ee 0x6f427b853f00fa 0x2de05b892f09ce 0x24b42b2852315cd))) (q (q (w 0x117c5e184e7016e 0x37642bb40b79702 0x1a2c35d883d1472 0x148c295892d1272) (w 0x1aac373845f09ee 0xe3a0dec07d126e 0x13e2153c6ab0d16 0x14344578099013a)) (q (w 0x127c250853f054e 0x20f451c80b708be 0x1dc446868b0d76 0x24dc373892d0d56) (w 0x2b1c49c409d80fa 0x16340de845f013a 0x2761de83b908be 0xa620dec50d054d)))) (q (q (q (w 0x337c5d686830642 0xa46a584a115ce 0x117c0a281bd1272 0xaa46d9809d0dce) (w 0xa9e03b807d126e 0x22bc04c81bf07f9 0x1aac3738db3054e 0x24dc03b888d016e)) (q (w 0x4c530409980fa 0x158c2b28ae6816f 0x27404c892d1792 0x6f432089388133) (w 0x10ac49a8185115e 0x2a2c192409d8832 0x9dc17f88ef0e2a 0x1a2c38387031272))) (q (q (w 0x27d454b86bb0cb6 0x27401887ed0fe2 0x1aac37384a9124e 0x984253892d0aa2) (w 0x26425589371b66 0x1e449a409d80ee 0x1e60188cd10856 0x2b8a04ec09d119d)) (q (w 0x21ac031842d0a2a 0x117c4678551013a 0x24b437384a9124e 0x2642558937094e) (w 0x2a0204ec077111a 0x9ec1c083c30826 0x29cc5a181c104f2 0x2742528c11061a))))))) (q (q (q (q (q (q (w 0x12a403b845f1b66 0x316a04ec0990956 0x1c540b041bd8d4a 0x23bc129863102c3) (w 0x1c0c49c82770c22 0x2a5c35d865b0d16 0x1b9c3f687f113ea 0x26425589370d56)) (q (w 0x23ba153c09d0a7e 0x1c0c434861102c2 0x1be20b0c92f1272 0x17f438a8a8b020a) (w 0x16dc60988ce820b 0x24d4477842b19b2 0x58442c8805020a 0x1a2c49c8277125e))) (q (q (w 0x1b9c344865b0cba 0x339443582610d56 0x24b404e853f054e 0x36cc2548927094e) (w 0x1dc04c84ab126e 0x34d45fa8828820b 0x5ec03c88ce82c3 0x1e213bc29b037e)) (q (w 0x9dc18688cf014a 0x2234672886b1b66 0x1a2c5dd4079926e 0x14fc1538078814b) (w 0x129c493892d013a 0x1dc04c84ab0952 0x316a04cc93b00f3 0x2c4204ec6a506a6)))) (q (q (q (w 0x106c2a742778d36 0xaa66498484854f 0xce01983e906a9 0x22e2127ca77049d) (w 0xa72190c8970196 0x128c34283570a7a 0x19b4022429d893e 0x20044ef8491091e)) (q (w 0x4240868728808b 0xd561bb89188213 0x6ac2d182150515 0x1a9c13985970357) (w 0xa4415c8a7e8517 0xa4205ec6a7017a 0x165c05e86870582 0x7fa05ec6a704e6))) (q (q (w 0x9cc2cb81c70356 0x2f650b80bd0d4e 0x6bc31280370f11 0x210458040378d4e) (w 0xdc05e828b0fc2 0xcc201bc59704e6 0x1faa05ec5a716de 0x2f40d780b98172)) (q (w 0xdf448c40bd8d4e 0x6be15288a08357 0xa2e36c83c30c59 0x2d220d7c1af138d) (w 0x2e3c35388410b7a 0x225a160c2910573 0x16821bec89500aa 0x74495438f98ae))))) (q (q (q (q (w 0xe3a1cac929126e 0x1544cb438f8d4a 0x72c14d43bd930e 0x22346fe88ae87fb) (w 0x2da242c9391252 0x118424384810a3e 0x2e4c0fc86d8890f 0x115c27f87b6891f)) (q (w 0x145613c87a689f3 0xb72294c6a9160d 0xd240e142dd8986 0xab40b441c38d4a) (w 0x17b448183b482d3 0x1a9459545318bfa 0x15ec27d8aaa8a67 0x11ca2a2cc8d0aee))) (q (q (w 0x61c45740d181a2 0x2fc49c85130a9f 0x1586215892d1046 0x15a6391857f1271) (w 0x10941c3856101a1 0xd84446868d1262 0x143c31940d186b6 0x17408e847708e6)) (q (w 0x2cbc41a87cb0732 0x2e2c2a7411d907a 0x22c441a87cb125a 0x47419d833f0c66) (w 0x24c41b0835b01a2 0x20d43e585d70d1a 0x2fc49c86ad0ad2 0x2fe4968823111a)))) (q (q (q (w 0x9c30b83d31b35 0x20f4597883513c6 0x9e34586ab0d76 0x34640882291991) (w 0x47628c85231085 0x93a15ec68d0579 0x159c5e4424f8d6e 0x67e174819e870f)) (q (w 0x291a1ccc6a516e5 0x1a4c6f144258976 0x4e6184813888ef 0x9a2184c71511f9) (w 0x17842fd42698e2a 0x1586578824e8a9f 0x1c4a0b4c5e102d1 0x123409f45678bc6))) (q (q (w 0xd661ac8546827f 0x17da2a3c32b1165 0x130c409432b8656 0x161e3598a788ad3) (w 0x2c322c5c07f1241 0x176c056458d8d66 0x25dc2e889b2815b 0x21042b88d9c8b73)) (q (w 0xbde0e082f7060e 0x2c242f6c5e51045 0x2c9c2f880208bef 0x98c0c38893110a) (w 0x300c36485d10e3e 0x52415188a51136 0x742f6845500aa 0x1ec22fdc5f71046)))))) (q (q (q (q (q (w 0x1b24604851305aa 0x181e15188a5110a 0x27d40be8c67119d 0x223424287c913be) (w 0x15423581870c0e 0x17b422a86b7057a 0x17ec66586110bee 0x30d45f644859046)) (q (w 0x62c24245ed8346 0x17de2e589b2890b 0x24e22fdc6191991 0x2722303c8a501a6) (w 0x210454145f78bee 0x18ae1a286bc8c2f 0x3322076c27b01d9 0x96459345af8b5e))) (q (q (w 0x174445e42598c02 0x4405c4633916a 0x192616089268c83 0x19242ee82c1120d) (w 0x51c27c86c08cab 0x293c3f78169055a 0x32b430c861b1912 0x1cdc4a08505140a)) (q (w 0x37d20a3c6c90d66 0xd342d341698846 0x19760748d6c89f3 0x1a1e02a805112fd) (w 0xfe61fc83f70c29 0xd4c30ac6750b4d 0x7fa33ac6a50352 0x1a263418279161e)))) (q (q (q (w 0x343a0bcc26102f1 0x1af635784310a96 0xffc10482ad0acd 0x27a464e8c890452) (w 0x152435981471282 0x37b20a3c5050d92 0x2d0c47242ad93ea 0x26242e6832e87ff)) (q (w 0x26cc4c984bd12ee 0xe8c35f86c30fea 0x1a6448f856f137e 0x19c34c8b9f1332) (w 0xcbe1bf85c080cf 0x8ca1d1c10f07fd 0x22021ffc4610a32 0x1fb44638b31030a))) (q (q (w 0x1e6425ec9df0a0e 0x269c2a483a314a6 0x1d470d456780ce 0x9e41f387e1037e) (w 0x1a542b3868304f6 0x229430389991272 0x243c34c85e51312 0x17344bb8ad116da)) (q (w 0x26ca2b3c9d11392 0x159e6d58567032a 0x181e03384851399 0xa8c03585e51271) (w 0x28b235fc9cd054a 0x141c36b89391bee 0x24e236bc181118e 0x26cc01b86d9954a))))) (q (q (q (q (w 0x11ac36b891f0ba6 0x229400e82bd08aa 0x27344e885490d7e 0x1f8201bc607134e) (w 0x38e6ea80f301c6 0x2d9a079c2fd15f9 0x2c52077c0c301de 0x239444085071b9e)) (q (w 0x6040bb8189118e 0xaf630389a708aa 0xe8c68084bd13b1 0x115414f866504e6) (w 0x1524359891f006e 0x181c4d389c913a2 0xbfc69e80ee8747 0xa4405a87cb13ea))) (q (q (w 0x141c2bb87ef0fda 0x295c1398701118e 0x1acc01b84550cca 0x181c4d389d10a92) (w 0x27241d188a5057a 0xda05ac0371b56 0x26fc00280b50ace 0xa6a002c0b5006e)) (q (w 0x12dc04340b58096 0x2bbc1d683a9005a 0x1b62077c3450882 0x374c2d042bd8582) (w 0x152452a43a3868a 0x159e33b8d46897b 0x482071c0e30275 0x11cc23a845708b2)))) (q (q (q (w 0x26641bd89cc8277 0xaf42948989000a 0x152424940e381c6 0x10d215ec65f0cb2) (w 0x1a221bdc4ff0a1e 0x1ab435d44358cf2 0x2582303c92f1606 0x199c36585f30b1e)) (q (w 0x7ba32cc6e50b22 0x11041a341ef8d66 0x8d41ba88fb1032 0x127c2518d7f08ce) (w 0x25640168acc868f 0x19a457944678d02 0x150422d8a328ccb 0xf9e1f388188a83))) (q (q (w 0x1a0c004807f1031 0x36cc5418a711c42 0x233c09a807d091a 0x1414494850d115e) (w 0x36ca004c9151272 0x46403e82ff0bf2 0x10c1c588be8bf3 0x43c0b586fd07f6)) (q (w 0x233c18680088087 0x2b5c51c857b0086 0x217c42c885d0ece 0x14242fc8707178a) (w 0x1b2435585ad09f6 0x46448a89390a92 0x26498807d126e 0x242bb83691b65)))))))) (q (q (q (q (q (q (w 0x24dc08c89151272 0x2649d854900fa 0x165c30b87810d11 0x7043f181a30d4a) (w 0x1f449b84851252 0x10e4968823126a 0xe14318848d04e9 0x24b441180090086)) (q (w 0x82c4ac416b8012 0xd243cd83b9084a 0x18c43528597172e 0x2dac40c420b8976) (w 0x23441ff8355091e 0x1a942cb8ccb17ee 0x18c40b589270416 0x24b424289290086))) (q (q (w 0x1f449b89150012 0x65c49540098232 0x2e7463283e68087 0x165c57f81930afe) (w 0x7042c481d3125a 0x1e40218927126a 0x24dc49d80091256 0x78c40c404380fa)) (q (w 0xc44117867904f6 0x165c66584030326 0x24ac02188cf0382 0x64c40c40438012) (w 0x7041318c651b62 0x36cc004892b0086 0x3442004c11900fa 0xe545e2819105fe)))) (q (q (q (w 0x223449d807d126e 0x10e01489390012 0xd1c07784f309d9 0x73c25b83730312) (w 0x2444685b10ade 0x3be2cb82bb06aa 0x115428281470e69 0x24ac49d892316a6)) (q (w 0x24a42d885ad01de 0x223403e89370b12 0x3be01489390012 0x10c25b837318d5) (w 0x22340778dff072a 0x1f449b81cf0012 0x3be34f8b5c8087 0x14142838939065a))) (q (q (w 0x1aac07c857309ee 0x2d4a0a3c07d126e 0x24446893b0aa2 0x51c21689c482d7) (w 0x27d451c8daf02d6 0x19546cc8833107a 0x1aac4948043124e 0x16c40e78009111a)) (q (w 0x10e49d807d126e 0x13dc3008dcd1269 0x6b449384890b52 0x206416e80f506a6) (w 0xa5c14d86850396 0x204407c82ff16d6 0x16c449585490d56 0x1dc22789391276))))) (q (q (q (q (w 0x1f449b8009111a 0x51e02186a50b2e 0x24dc6ff81c30ca9 0x28e40a3416b80fa) (w 0x1aec419883d13ea 0x24ec0e786ab02d6 0x1dc22789390d16 0x24dc004888d0086)) (q (w 0x1a22004cdaf00fa 0x10e5088ac10e9e 0xa6c57f8009120e 0x2600489070382) (w 0x1e6a03bc50d0af9 0x20620a3c5a107d6 0xcc10c416b94ea 0x18045f681a3164e))) (q (q (w 0x1a343568cec8327 0x227c24a81b08387 0x78e57783451062 0xa72105c41b0af5) (w 0x10d414b422f85fe 0xa7633c86fe84eb 0x14242b983d30dc1 0x24e428685de8623)) (q (w 0x1f449b848d089e 0x31a196c54b0aee 0x22bc0c2886b074e 0x364c416850d124e) (w 0xcb44468db3021e 0x1a2c2a58009125e 0x24dc246844f1272 0x50449b40c780fa)))) (q (q (q (w 0x24ea0a0c86b00fa 0x15a449484550b5e 0x123422789390d5a 0x2449785d3120e) (w 0x24fa196c07d126e 0x24a41ab81410896 0xcb444684490dfa 0x1aec49385d3120e)) (q (w 0x27d454b860719da 0x31c3f687f113be 0x152c22789390d16 0x2449786ad091a) (w 0x249a063c07d126e 0x24e41f8802919ca 0x1fc454b8cec865b 0xfc40148577124e))) (q (q (w 0x2449786ad1272 0x31c49580990b12 0x13a21a3c07d126e 0x112c13283f30372) (w 0x99c4938db31682 0x33b410483d90c62 0x2a5c3728b8d0c0e 0x115c2f887cb13c6)) (q (w 0xa043f787f10cd2 0x248c4988577145a 0x1624004892f0d5a 0x2234599807d126e) (w 0x22bc28383470312 0x24ac04c8929030a 0x82643583f1018e 0x7a421a81a30b35)))))) (q (q (q (q (w 0x241c04282631a42 0x1aec49385d30282 0x24bc356860719da 0x24ac04c85890012) (w 0x2a403e8937018e 0xfc42bb40a98412 0x20f451c832d0a0a 0x26449482090152)) (q (w 0x13a2054c0c71256 0x380c13185f106da 0x114c6d986e1094a 0x26449481c90cd2) (w 0x20d44f187cb0012 0x15f420c853f0d16 0x143424589350aee 0x5cc45780291272))) (q (q (w 0x233c0bd886b02ee 0x24dc41e8a390152 0x152449d40c780fa 0x14342bb80c71256) (w 0x5cc45780291272 0x20f451c80a9119e 0x2642838928818f 0x315421683910afa)) (q (w 0x21ac45780c7124e 0x24dc004817b02e6 0x28e405488cf00fa 0x113c49c40c7907a) (w 0x181c3458589020a 0x41603e89370c62 0x249c04c81c31251 0x1f449b8029089e)))) (q (q (w 0xa60638009125e 0x203a0a0cd2104e9 0x24d4131816b00fe 0x33b4493830d020a) (w 0x1aec2e9890714e6 0x1ab401489390d16 0x24dc004892f018e 0x24ec05488cf00fa)) (w 0x2a642081408053 0x241c38f8c5504b2 0x24dc004892f0ba6 0xc780fa))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,138546787311701),(4,15503622196),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,66527433515093),(16,37783433354946641343717405),(19,38388007003775638369280070),(20,12080390196),(24,1585336894332993567),(25,116561655931021),(27,1135043453861421141),(29,76171181955672715442585733),(32,6653437518339196800118881595760708),(33,16175128745),(34,8377363110718388754013192211447848),(39,1035941177416278159),(40,139102516093015),(42,16979255381),(44,99136086609449551411879943),(51,138555177050236),(53,1376296),(59,1585335794821365789),(60,968391029953650740),(62,16711581748),(71,1010265461698437987236542169117),(72,386578382959305066761281567924922548912145),(76,118211795648564),(78,990910129816895621),(79,2150128559605231334346751075393563),(81,14942214005765513011206),(82,14020097521899533074492),(83,896311993962717318),(84,16174645417),(86,539068416266718458408634578121970246172713),(87,16712106225),(90,12751806599),(91,810733705035423879),(92,131951194325124),(94,8855455086006506766470),(95,29910713131036007656167910120815648820),(96,118207835963539),(99,1085491217334870068),(104,115457101809206639326847023),(107,1080990919329956006),(110,119688268305299409180672066),(111,548888),(112,27112816739),(113,138550613057660),(115,32038674262801896899411984),(117,1080995316638531785),(118,120407060545683),(119,1139548159443697837),(121,9445867971813179711644),(123,959370086871089305),(124,1720513054888607838),(127,14093884489946221633567),(129,954862087519273109),(131,14093884498193632993367),(132,14647012049144898576388),(139,14610298719827592028177),(141,1153054008510218419),(142,9150598491986426708088),(144,262470492295739760873408970758),(145,136903425990740),(152,139104395755684),(154,117108659953811),(155,1139531116677685405),(156,1139513522008613011),(157,6896306499370610955911931900362758),(158,1153060609002799277),(159,1139509671972773975),(161,549711270910478344306996428942),(163,9298258023415256162500),(164,8486515682787122143284),(174,8892407130296810021038),(175,703178657696796512912113115156),(176,115465624213973144286584926),(180,1585320400853246025),(182,34156213156237184156172336),(188,110512261333137),(193,141298586820743),(200,1040449725517078681),(201,633898146196736181812334010537),(202,16108019881),(203,127008023060649),(206,1315075283132653572),(207,1098977826827509929),(210,11073994836),(213,127008761372807),(215,1117024659184681001),(219,1324083581899038726),(221,77380587593334832286376112),(222,990910129817288852),(225,1693419987257696329),(226,81304430810679363213336642),(233,38387859407309999700516895),(234,139104395952285),(235,1153055657777602729),(241,72846267147477943760355481),(245,1153054011194450085),(246,1693423287000694837),(247,115465033918169381509677135),(248,37480611392548597035008028),(251,123709756735703),(253,314474553190503132176749076500),(254,16443056263),(255,12483674284),(261,1585320401457242185),(264,15503597743),(271,14093884494344268161071),(274,36574359943371621858451485),(277,1153054011597119655),(278,13577884560991651110985),(279,7261652348774667611242077862289471),(281,1013430876733325513),(282,950370032562618505),(285,32039854985043498058162180),(288,137451571470490),(289,2194797023793024313923347387180801904798579369023982075970),(290,123160269267102),(293,990909030104375444),(295,14362288247),(296,5111783781967674704429161278636185),(297,16980517041),(300,9445818456958035140777),(301,123314603042287727034376258),(303,9445872508950126370961),(308,1139544862318362798),(312,500916748117353100495127143215725992837186),(315,9187469457737461080260),(318,7748786679091591310113873104453710),(324,4169428084752130891798),(325,9298289548613519884462),(327,136904701411492),(328,1556661),(334,9335178530961013309619),(339,1585320400450560031),(340,604181237950603191449312477208),(341,1121527164602957921),(342,15237582630763826569310),(343,115457101795695841719599151),(345,945882304302671851153596465182),(346,1270082716897075218),(347,124826092160020613624643610),(348,1564853),(349,1085494518957596873),(350,12618144967897949855766),(351,9335070422577039343748),(352,181),(353,9298258015717600673947),(354,314474552673922235021151223861),(355,9298258023415256064196),(359,14020088509750529450013),(360,14905446626656480772125),(363,14020088508101261893661),(364,120960709206217),(365,8892407130297883828398),(366,117111478493317),(367,12685000861),(369,314474553079800153585719427120),(370,37783211994024354570174524),(371,77380587606848379209236637),(373,41875631369447671586327062149774770341),(375,1153060607593136285),(378,4612217496515839189014),(379,15503630505),(380,17614238573113873849913672600012554271),(382,1135011022027219100),(388,139104395796668),(391,134705074340055),(392,940940819941250617650820399181),(399,990910679572783237),(400,7895909108658213396501),(403,1040453574210543748),(404,2804229396311381688324),(405,983027758704023976658424029188),(407,72544072590570981651185798),(408,108311694327940),(409,109411205955716),(410,116008275722372),(411,124804368744580),(416,689120568419278935),(417,7969952819276588228756),(421,73752444949314405024342149),(426,127008761258119),(428,436896997912944662),(431,1076477972109123721),(435,12987079838376689000521),(437,990909029500035219),(445,20771459326487225480858085001590751248),(446,1139528367697231896),(447,963883583378350214),(448,1035941177416278150),(449,1035945575865442438),(451,123709488275615),(452,342312608973602825),(454,262474421489161483201370275844),(455,1062973771504853198),(458,9150548947440507879476),(460,990909030104375449),(461,131957436039345),(462,12148048020),(463,792728653515767944),(465,9003029034199479271560),(466,122060220711091),(474,139104396042404),(475,15053020595190753755202),(477,112709740839044),(478,1139547059529613432),(479,1657456611449176144),(480,113809252466820),(482,10536878110),(483,120406322233476),(484,11275280409),(485,117111478493331),(487,572009935610241048),(488,707134966928760919),(491,2150173131189928875084353894891550),(493,1040449724912705683),(498,13577871053491706396720),(503,1085491219550249096),(506,69521536649080877033783430),(508,14093884498194371059791),(510,15503704199),(511,123709756711113),(512,68629144009654251201440942259461283910),(513,131956898906281),(514,968384434159108228),(515,128452427041132916653998094),(527,7859249837935705792647),(537,2271892346101135253292025345753104),(538,132503165059241),(541,37783396443447943907213332),(548,37783285731455555479003161),(550,139104395796654),(563,64383085325809398305849481),(564,73752555643291296035217556),(567,134152566579348),(569,1531274456545656852),(571,1711436585125765173),(573,35062427851552446051024916),(577,990910679573102740),(578,123703179010133),(579,604180935829842289425464361095),(581,1585329197751697425),(584,1540282755446259734),(587,1153060608667254972),(588,1693423287000694869),(589,1409171),(590,12987070831177568526416),(606,124826276816636177120157769),(607,8892371098750474723463),(612,124826276857169123925016663),(613,12618144960200965808201),(615,136905037242564),(617,11678351519),(618,1117010365533306933),(623,9445818445962918887597),(625,1040450275608510665),(626,129661795582611912733114394),(630,8265114240752717185182),(632,314474552489432276285918461972),(634,9334899274795613192332),(636,1099002567382564997),(638,1134976381840236629),(640,124826276857169123925016614),(650,105015374389413),(653,77380144848943670346965168),(656,73752444949314401802985605),(660,14295670937),(664,76473561187227784183447752),(665,1126026914731540658),(667,1135030266232471708),(669,9003074081739215569064),(670,108205022599515166275854406),(672,4353868501142951616582),(674,58488567378209363114513462012817031212),(675,983027758704023976658423955460),(679,4575283464424686731308),(681,99438502590357785601949734),(684,4685981958111276752969),(687,8486470664937689784454),(688,972892977293631607),(691,116010624778388),(692,963887431735910553),(696,12483698857),(703,2072801),(704,76472749417889752642257060),(706,8486484173537817460935),(707,15238051027666000945239),(709,76171182086305695495692421),(710,124830114018639879542071318),(711,279808000370424893023302664236),(712,1711436585126035516),(714,8117540287063797563573),(717,1458348),(718,124825428261900238379884582),(719,129756667912356),(722,15839297700),(725,130857387319462),(727,63477573697288735066695860061899251794),(729,10537345054),(732,9298194951023394496617),(734,12685058222),(735,131404995559591),(736,1080990919330218182),(748,8043730788922128744582),(754,1482921),(755,7748514366741540558406292519993462),(756,1720444884026613847),(757,702630817612669013),(758,596751179531165266615242924185),(759,968391028141875336),(763,9298240003512342618217),(765,115457101809206640601972815),(774,99136086636478846428848196),(775,1135039063399170220),(778,9003002016999425736852),(783,314470321470415540720478142508),(784,13503521126143398363182),(785,132506655056079),(786,124258304303237),(789,1099010815733375177),(790,131957436039342),(791,131407076245678),(793,8486403079601895841820),(800,8855419053362740609158),(801,72241804197143180798927044),(804,13422362676),(812,284382461052190235422374056398614524187300198628147244),(814,9003002018649833971859),(818,15385147571205036466236),(824,111225861422538290866479152),(826,990909027352477829),(835,1139537157682937943),(849,657599221734514713),(860,134156257886398),(862,299616552525263439123412410385),(864,309519165997544756919495245870),(866,73753367367587282646843597),(878,462804790492092631454458246583918480490502),(879,462804790350056340991316879557594156417028),(881,68628656699508942500960928222487044166),(884,12685058217),(885,11400659861783307993150),(886,7895967656007152246870),(888,1080990367828877417),(889,2535593389368158013301776670228502),(901,314470019275912684102266372134),(903,127004734201991),(912,108203399286036679835312166),(913,13872514559911377379401),(914,309521584181288440345229762577),(915,1769950938648330244),(916,1787965337157812228),(917,37782326446705681499455508),(918,1751958533056086060),(919,1823994134176776196),(920,131956899111078),(921,1585320401457291293),(922,4685909894469455069254),(923,4686036004055785652309),(925,3547445),(926,3579091736498750930966),(927,3252489),(928,14315015698960621871108),(929,3350797),(930,111225640025578960065265737),(931,134153573482605),(932,3547409),(933,1769972931565568044),(934,1080973868241920017),(935,1892527),(936,9298240001319292731525),(939,2892057),(940,257515709381291290243394338824),(941,3547417),(943,3350811),(944,2892061),(945,3547421),(946,314470926191642825358326612016),(947,3547423),(948,3252517),(950,3252519),(951,3350823),(952,136903425753172),(953,14352044320389790793794),(954,14499618272979467206722),(955,1783483730447679532),(956,85772174852112),(957,16711876789),(958,1842030525603495980),(961,14942340130748496445506),(962,116558500888606),(963,792728653515522181),(965,8377170021389559978136897388871783),(966,9002984003701568995476),(967,139103388934313),(968,38388007003775089955758153),(970,17181942009),(971,15237582624165011775561),(973,9298258023415256023236),(976,13577312605488242360365),(977,3252551),(978,12618144956902162473030),(981,2535593389368158013299027756630036),(983,14020088509751603462227),(985,3481929),(986,1585335794821341257),(988,1035937873914699881),(989,14610298737421724516418),(990,16980091054),(991,65289853477487868126593156),(992,972894630655205523),(993,900800198816596040),(994,954843394345042004),(995,9335043411426850447508),(997,3416405),(998,1040441476293132328),(999,1116958684795887703),(1000,314471832406338143370275766292),(1002,14093884498193834369086),(1004,14020088513050473570349),(1006,4612235505416387600413),(1008,1134987379439861884),(1011,1139533859148005463),(1012,16711868629),(1019,963850593599782998),(1021,1035908187637710950),(1022,684627416702812184),(1023,1008886589873487968),(1024,3383655),(1026,3449191),(1027,14093884496543895789647),(1030,12987079847173117173777),(1032,14093884498192559169598),(1035,3006791),(1038,9335137987568781041812),(1040,2576175539736601708340871393149008),(1041,1843368),(1042,3481969),(1043,657604719426961424),(1045,124826092412252981700476978),(1047,16711950537),(1052,102763306898245296610058260),(1055,77380587606836832189685934),(1056,1564844),(1057,1117012568181407864),(1059,16711868569),(1060,1085485721992159433),(1065,14295670941),(1066,108206203191135883687157798),(1076,14093884496544566927454),(1078,73752592545788292178264270),(1079,120411020517535),(1085,14647097636781151133702),(1092,7379269648765816537155),(1093,8486258962214796730392),(1095,14020097521897922011165),(1096,8486403092793753395252),(1103,8892366584155731239077),(1109,37480722203628425615786028),(1110,1139514622057193608),(1120,702630816807034901),(1125,959381083329708168),(1126,1013430876733251732),(1128,15503769769),(1135,16174760113),(1141,115465033918161135642271766),(1143,8855473082259450224692),(1144,314474553264218049226603929629),(1145,9150490359409638965264),(1146,74960817064825511073480744),(1149,981902929958609095),(1151,1035937876733272169),(1152,5192923329947888899567644306800796),(1154,136354877857879),(1156,38388006990268139364401244),(1157,4280081524298089144340),(1159,16711868617),(1161,14093884491596093481054),(1162,1139537711398584407),(1170,9150346253019401756792),(1177,5608467797629438206005),(1182,954875284611965065),(1184,38388006990268139364401237),(1185,77380144799411771899838671),(1187,77380587633871626241040558),(1189,123155570753564),(1191,35666890761360860283920409),(1192,14093884494344268242975),(1193,896314743211597958),(1194,1013429776953188487),(1196,950367285595668612),(1198,1116972980930379896),(1199,108203214796074095909396553),(1202,12544276913065118244884),(1208,8892344063958369992857),(1216,886403456061535570322036416582),(1217,972891882211803271),(1232,14093884494344268259387),(1238,1425580),(1244,109961431023644),(1246,1135030266232430748),(1248,10268442652),(1257,12618036868861838114889),(1258,12618036870511105556559),(1259,14093884498194169839678),(1260,12618104422856248696854),(1261,940937193163764750515459170377),(1262,1720444882952806462),(1263,3383639),(1264,60450460408816211336028227),(1265,3416445),(1266,3121505),(1267,309521886338974382107604516944),(1268,37783433390988083753369692),(1269,8855193843688987762712),(1270,9187496469987362930820),(1271,12618104422856248205331),(1272,1540282755446104086),(1273,38388006841633956014825497),(1274,3383679),(1275,3137917),(1276,314474553264204533479919493149),(1277,41209272804524322362035595350922215484),(1278,123709488226505),(1279,7969952822025367494789),(1280,119858781192347),(1282,4612122919274128515092),(1283,141303955292256),(1284,314473344264683521396938883159),(1285,977347095474798616),(1286,34155954870289455863029782),(1287,124826276812127629019258942),(1289,136347495694366),(1290,103367843513964111937658905),(1292,77380587633871624093409445),(1293,945861151900920934069114224702),(1294,3137889),(1295,210562987049040),(1296,136349978918942),(1297,1080990367828746281),(1298,977365238222061640),(1299,122060287959206),(1300,141295700902008),(1301,37783212016542351700336700),(1302,35062427860563493932122132),(1303,139104396001476),(1304,279805582297442758076450619465),(1307,36574359997418665878978640),(1308,3514721),(1309,16845881510),(1310,3449173),(1311,954862087519248519),(1312,959376134184804486),(1313,34155954870293305093595158),(1314,7379508363184359145493),(1316,999917878962102407),(1317,10267901980),(1319,38388006981253792948478012),(1320,29319845686868234897358860),(1324,1153060609002799292),(1325,1153060608666992819),(1326,139104663568468),(1329,262470492037476332793191841836),(1330,1859774),(1331,11946762375),(1332,1585329197751574557),(1333,990910679572709509),(1335,111225344864155832655675433),(1336,12752068743),(1337,11342700679),(1338,1556627),(1339,16643973207),(1341,69521425950599287018160262),(1342,9335025395928627650708),(1346,977365239832690760),(1347,3579060210201847570461),(1348,9150233644884560715857),(1349,16980091049),(1350,3514709),(1351,9297843613625530097688),(1352,98966314942516),(1353,116558500986964),(1354,117658012614742),(1355,3449209),(1357,1728678),(1359,2105522),(1361,1819512527466643500),(1362,11275280437),(1363,131407076188334),(1364,210014640627806),(1366,115465033918152339079282710),(1367,85838345315539249942134796),(1369,972894631460675720),(1370,4686036011203080978492),(1371,111225344837124888237309997),(1372,16711876821),(1373,972894631594893460),(1374,124809201172684),(1375,117658348167263),(1378,134155586904269),(1380,2040024),(1381,1724931989905834064),(1382,124259109773476),(1383,16711852185),(1384,16711852233),(1386,2271904730338006202848682145497134),(1387,3449175),(1388,3137879),(1389,314473646385412919117069566022),(1390,3449161),(1391,257520848090887012944982867976),(1392,13023869734385554604040),(1393,31435650401713008532832264),(1394,2040033),(1396,623995533130283236387110584452),(1397,70617752574672206731010799249809571906),(1398,9298240007366002417800),(1399,132504910110884),(1402,37783433390982036238073916),(1403,37783433390982036103757884),(1405,614064505584184886568753209375),(1406,140750106255527),(1407,131956899045545),(1409,8855473082259047522356),(1415,1099010815397568681),(1417,12544308442110800461844),(1418,12544222866021097578525),(1419,8523382169133892935827),(1420,972895731106242695),(1422,2097401),(1423,981897982155882520),(1424,16711950489),(1425,37783433354950489835978772),(1426,1585329197751697481),(1427,9445818463006959935664),(1428,188572754493532),(1430,9003002018649834406021),(1431,3514697),(1432,1585329197751713809),(1434,2576175540341064627155384631164976),(1435,2576175541247943486333639845535806),(1436,940937193163764738970586939412),(1437,1035941177416278183),(1439,13577312602188096593959),(1440,277331515939624790701357154348),(1441,1458335),(1442,9150242659781671559193),(1443,14020088509750529646652),(1447,999917328870744217),(1448,34156213174255431157792848),(1450,8855247886883912065045),(1452,2072825),(1453,900799097895395409),(1455,1017934476562047109),(1456,1139543211238162518),(1458,87421375184920),(1460,1482911),(1461,1126034062429560979),(1462,16711753881),(1463,124259109470341),(1464,38388006841633956014825492),(1468,139104932782233),(1469,136905573867673),(1470,140754200109209),(1471,61147003104704681136571173945312116802),(1474,117658012532766),(1476,13024261573393068515350),(1478,12544222866020157857817),(1480,63477573954810790385986745141834735678),(1481,131957435981998),(1482,972894623742074901),(1483,127007888842916),(1484,16711950549),(1485,15503769766),(1487,136905574064343),(1489,15503769735),(1490,118761685827731),(1491,972895726811005060),(1495,8265145769249046364316),(1499,114852565098911130903347229),(1500,127006345150639),(1502,9335169515514951745656),(1503,8302007723402242588808),(1506,4686036011203080994878),(1508,123709958054101),(1510,1153060609606951100),(1511,8855473099851636269140),(1512,1035945576267300947),(1513,8855401035659521876039),(1514,127008760733831),(1515,15235268774),(1516,7969952822025031950489),(1517,69521204585161854402232454),(1518,1099002564899315845),(1519,129755862343813),(1520,38387896287281850679541840),(1522,1067447680156934276),(1523,3166850113202627131669033295454382120826470417),(1525,15503605895),(1526,132504305901737),(1527,11946500231),(1528,8523368653936024158343),(1534,8855121781692070961176),(1535,1585336894333083677),(1536,38388006850642804537008153),(1537,8855473066865884733464),(1538,4685981958111478079561),(1541,37783322710517593980764220),(1544,1360031),(1545,1302567),(1546,4686035992510107918365),(1547,16711950551),(1549,136349642825769),(1550,1080973869852729385),(1551,1130537662727880868),(1553,11274723353),(1555,109413353537668),(1556,314471832406347153318309511188),(1558,65289669037080275546341511),(1559,999917878961578119),(1563,10536337424),(1564,1585335794821406800),(1565,8264952076524132671509),(1566,810733705034899477),(1567,15089828501747556081668),(1568,12617949353),(1569,14020088509750529458235),(1570,14093884496544902029359),(1573,122060220833993),(1575,16980025492),(1576,74961259836229473207877752),(1577,12027736547755672788998),(1582,108312969494662),(1583,140750106263724),(1584,127008023158985),(1585,38388007003775639711367199),(1586,1360019),(1587,115465033918161135172050969),(1588,8486403077402872586264),(1590,68623971425745345577507974570825662468),(1592,1008889887535661109),(1595,140750106263727),(1596,140750106263711),(1597,31435650401713008532815880),(1598,8117540287063193264261),(1599,972895731106521223),(1600,118761685950662),(1603,34155991763780352061521928),(1604,38387896309796550080167998),(1606,193520556818509),(1607,8523368657784785150088),(1608,9150670547930928717944),(1609,977398225181523992),(1610,38388006990260992337477694),(1611,1134993975838253151),(1612,77380587633871627650302125),(1614,38388006981253792948256799),(1615,96768365756551),(1616,122408425186410819356295234),(1617,119688342092277903713206338),(1621,1121515609998917656),(1625,1040450275608510599),(1626,1873550777609060432),(1627,1008928926910234782),(1629,972891882211819653),(1631,136349710483552),(1632,262463237744553761983627837444),(1633,38387896309803697107091548),(1634,38387896287281850679541852),(1635,5132004294267241344913696802619550),(1636,14093884498194169970782),(1637,15973802153),(1640,1585336894333091871),(1641,1085487370991116421),(1642,1896081971496255592),(1644,38387896287281850679427103),(1645,12987016787982040137801),(1646,207264452165724),(1648,16712081624),(1649,140754200207561),(1650,1585320401457192977),(1652,1085498366040055973),(1653,1787954343518199814),(1656,314471832406347149468475039764),(1657,8892344072204908527752),(1658,1153054009718317232),(1660,954846692007116853),(1661,1715924790651093072),(1662,16980582616),(1663,118761685328007),(1664,35666890770370808653692950),(1665,314471832406347149468475236381),(1666,32038674249289998237229062),(1669,4612122919273994035229),(1672,1728702),(1674,4686035998008270037021),(1675,4686035998005518393373),(1678,36574359997423613681320009),(1679,1153060609606951132),(1680,1433769),(1681,12618144968447303016470),(1683,118761685827750),(1684,15089778950056423038980),(1687,69521204589670402100879494),(1688,8486475169637500256390),(1689,8265100695865148883040),(1690,14093884491596093440062),(1691,34156213156237184021954608),(1692,136349710483484),(1695,1139531116745236676),(1700,9445872513900345131181),(1701,118761685926095),(1704,1080947481573720117),(1706,118757524570133),(1708,136350717378613),(1709,9150485859658302169097),(1710,1008926177124515936),(1712,1139528917520589001),(1713,8892303534860459868296),(1715,1585320400316342301),(1716,8523368650087397916807),(1717,9445872510600199495868),(1719,262470492037476332790507159556),(1720,972894630990479507),(1723,9335047910074916995096),(1728,118211795820692),(1729,136905372737752),(1730,122060287959187),(1731,4685968444013859700798),(1732,1153054011597381808),(1733,77380144857966263972503728),(1735,122060220833945),(1736,130857387614409),(1737,1585320401323089951),(1739,2105510),(1744,11879653542),(1745,77380144848951916751347888),(1746,102763306875732796166021140),(1748,959382182840967316),(1749,2040049),(1751,1892524),(1754,15436030071),(1755,954848886466486293),(1756,129755526832261),(1761,12618144951404268347417),(1765,12987079838376689066064),(1766,106390158108042179981795401),(1773,9445818464106471563440),(1775,134705074331846),(1776,299617157098894247125865693201),(1779,4868332967303595988703676942385288),(1780,1153060605579886766),(1782,14093884498193834369118),(1783,15503532179),(1784,1585335794821480477),(1788,933444573054567718107344601165),(1795,42540184495352216104079571086688682153),(1805,102265924141192),(1808,15503532168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514247 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41600481491275 0x179a0a0c029125a 0x1b9437082c90be2 0x98c0c388af0a26) (w 0x2449786ad1046 0x1c7c03e89370d16 0x24b42bf89390d92 0x24ac03c89290052)) (q (w 0x27d441a89e30282 0x24bc35686bb1066 0x15fc49c868b0012 0x24b4063807d126e) (w 0x16ea063c93b0052 0x319c44888cf1826 0x277c03c88ef1256 0x1aec41989f51002))) (q (q (w 0x24bc35680c71606 0x15fc49c868b0012 0x1f449b8029125a 0x506087849080f3) (w 0x2a4203cc0791275 0x1e444681498052 0x10bc05f839680f3 0x24b40c6886b00c6)) (q (w 0x31c58189350052 0x24a40e1883d165e 0x24497892700f2 0x524446807d126e) (w 0x23bc11787d480f3 0x15fc49c892f0d5a 0x240638b03126a 0x24b4257807d126e)))) (q (q (q (w 0x27d440080790052 0x20cc156853f1066 0x11ac1ca893b0d76 0x24e4345892f0d5a) (w 0x24d4014892d0afe 0x24dc00480c71606 0x264494400980fa 0x41449540098012)) (q (w 0x26014892d0012 0xf7c10c831519e9 0x68c5f685ed0066 0x153a014c2630c02) (w 0x85c5f24079840a 0x18fc10280e680fb 0x104c02740998c72 0x230c06688a0809f))) (q (q (w 0x31e2238e06817f 0x32d2066c5071311 0x11d459187cb0c6a 0x1444b440e78a0a) (w 0x1abc35d410592ea 0x5ae16080088293 0x2bda0e4c98110d1 0x1a4416a8b150cd2)) (q (w 0x14142be87ef0f96 0x13346d58972840b 0x82467089728413 0x85e48789948413) (w 0x2fa104cb6d0411 0x141427880c308de 0x26144e58055000a 0x238205fc9a3132a))))) (q (q (q (q (w 0x265405f810f1686 0x26640028988817f 0x9962828474845f 0x99e07d80e90171) (w 0x9d64b98ad11309 0xa0632b82db0c9d 0x2812156c5511851 0x57432742db8a92)) (q (w 0x11c660415d8cae 0x322416982cd0452 0x250468080c901b6 0x1acc39a86c9149e) (w 0x115434a854905b6 0x130405f43158a0a 0x9cc3bd84c7096a 0x36ac45089730d3a))) (q (q (w 0xb6c4e540bf8412 0x9d406980551392 0x241048dab1142 0x20bc4d140bf817e) (w 0x2fe6d58973017e 0x85a104c4570c3d 0x2fe6d58973017e 0x85e02880551309)) (q (w 0x246a13ac3710751 0x9ec05c41af835e 0x2fc55289c685b7 0x9146f3432d82d6) (w 0x1fbc3e584730672 0x2d3c6a5853f0e66 0x141c06c80850312 0x12dc0c088c31346)))) (q (q (q (w 0xbfc15689ca868f 0x1a3c0ad83471a22 0x268c28380d9138e 0xda156c1811186) (w 0x265410b854b140a 0x268c4e380d9055a 0x2e201bc1811186 0x117c2f782dd18fe)) (q (w 0xdc4c284c30ad2 0x5ac1968d51010a 0xde4b980bf138e 0x6ba10bc2db052d) (w 0x16f462041af82ee 0xab64e382a30012 0xab2196c2a30011 0x5dc45081af1a42))) (q (q (w 0xde05f803711c2 0xa8c0d7c5e50011 0x62c4508823055b 0xde05f89c7006e) (w 0xa4414d80f31359 0x46c14b40f39082 0xd1e1b98cba8237 0xda635786ad131d)) (q (w 0x225a1c8c25d09bd 0x262a1cac895090a 0x31a1d3c99b090a 0x12ec38f82f70692) (w 0x190c1b78b1e85ef 0x12ec1a483ff0752 0x111c17b80090546 0x208c1318ddb0316)))))) (q (q (q (q (q (w 0xab41ca42f78e3e 0xdc411818b05ee 0xc9417e862e855b 0x17940cb82591082) (w 0x98c6ed81870afe 0x65e41189fd0e3e 0x12bc5d281f711f5 0xdc0cb82ac84b3)) (q (w 0x208c1318cf4832f 0xdc0cb84470e3e 0xab61518892832f 0x1aa40cf884103ad) (w 0x1c7c411832d04e6 0x65c01b818b1126 0x75e374832c833f 0x75c19281931081))) (q (q (w 0x224c38f882304c6 0x62c0cb819f006e 0x1b2462780e28327 0x30a464480c3148a) (w 0xbfc4bc86ab0aa2 0x1a340bb832511aa 0x17b2071c8b50a0e 0x2a9432b8bed07be)) (q (w 0x38c17482150012 0x25e2071c46b04ba 0x1a340bb88d5193a 0x65e16488b50a0e) (w 0x1ef40048d211549 0x46c0cb897705da 0x192208dc0e31082 0x1ec1994197954a)))) (q (q (q (w 0x37bc71088d10306 0x38e6d780e3032e 0x26b42358029052d 0xb5421d40299a42) (w 0x348421a80288307 0x23542a889d68053 0xa445b489f505fe 0x2a9435d80091066)) (q (w 0x1ab4346802911fe 0x25dc4bc80e312da 0x3342014c11b0e2a 0x1a3435d883d1472) (w 0xa2071c5050d56 0x64c4b580370302 0x23c464c89768053 0x19fc33c82ff0626))) (q (q (w 0x36bc0e58beb0536 0x15440c088b50f86 0x49a08dc17711aa 0x414256845f0a42) (w 0x25da0cbc0f50d42 0x365a0cbc1971a2e 0x65c3e1811b0396 0x22d40bb88d50d56)) (q (w 0x2ee208dc9790302 0x9cc07b85bd0626 0x2afc478897681ef 0x25e417f8105049e) (w 0x37bc04582970bde 0x46c007801304f6 0x62445a80f70012 0xdc05f81770302))))) (q (q (q (q (w 0xa44b3819312d6 0x117c6638d8e801f 0x1a840828269095a 0x25e42a888f112ee) (w 0x23544b582ff0616 0x22e0c088b502ee 0x9ec3e18a711549 0x5dc46a8197052e)) (q (w 0x22c4bc8181116a 0x22e4b686ad12d6 0x259c04585290011 0x3de23b8a628117) (w 0x2fc014800f0115 0x22007c193006e 0x3c156402990a6 0xa942f2890c8117))) (q (q (w 0x3c449808b0012 0xc041818a62801f 0x141428688b68117 0x3c185844c817f) (w 0xac1e04105806e 0x65e343898e8237 0x3a0cfc7e71319 0x14ea007c0370612)) (q (w 0x9fc34f85fd14ca 0x3c178810502d6 0x3e0078a8b006e 0x4163a5879d0609) (w 0x183a0ebc71b0c59 0x1a6414785a3069e 0x8ba10ac1b10b2e 0x93e3618acf0972)))) (q (q (q (w 0x2292139c1231129 0xa2c5b5424f849e 0x7d40f985970d32 0x14ea0fac2c1042a) (w 0x16fc39842158c1e 0x1a4c0698da48517 0xb0461180088523 0x1d440fa83c0855b)) (q (w 0x75c5c983b91746 0x7d658e87110b2e 0x8dc5cd83fd06fd 0x2b440fa81c70c52) (w 0x41a0e3cac90956 0x2a7c58e41f593ea 0x13e41ab82ea846f 0x225c3fe82c5069a))) (q (q (w 0x16b45b68355114e 0x93c16080090b2e 0x3419742e98d32 0x1e6c10981b10772) (w 0x165c34c84cf051e 0x1cdc68588c8851f 0xa4c0a18181157e 0xf0c20a84170b8a)) (q (w 0x7cc2f881d71726 0xd4401c82150b46 0xaac16080090d32 0x65458e87110b2e) (w 0x18b201cc27904f6 0xe457483b90e9e 0xb0417484d1051e 0x6540e38ac90ade))))))) (q (q (q (q (q (q (w 0x1c4412785970556 0x8dc13d8699163a 0x170420a83a48073 0x8dc13980390516) (w 0x36ac0ca81c7055a 0x270201cc5970556 0x12e4091898d0fba 0xb040048899159e)) (q (w 0x1c744d486c91592 0x246118b1d140e 0x19c4d341438582 0xe601c814280cf) (w 0xe601c80430329 0x7d2021cb290921 0xa4406987c901ce 0x1b242a484550d2a))) (q (q (w 0x50e34881fa81cf 0x15400286911b49 0x3de3ec80f6832b 0x2fc20e3c46108d1) (w 0x12c2e341d797aa 0x10dc4aa85d88097 0x1bc22841f3887e 0x1be1d483af07c2)) (q (w 0x7d600b80150c81 0x17620fdc74d10f9 0x12d44bb4215802a 0x18643604237845e) (w 0x8dc2608976849f 0x147429581f4846f 0xa3e21f81f48517 0x8cc1d9846303e5)))) (q (q (q (w 0x16ba149c34907fe 0xaae35889df13ea 0xab622a850508e1 0x37b2106c20d1b71) (w 0x257c09d42c19596 0x19a466142e98cda 0xbb61a9878c85d7 0x36a217bc0fb0139)) (q (w 0x3f4004430581e2 0x4b609682b681fb 0x223a15bc4fb0a81 0x307a196cded13ee) (w 0x1a94362432f8ce6 0x186c622863e86a3 0x4f638a813c86ff 0x1a443e988511671))) (q (q (w 0xf4c3b1815087a7 0xa3400443d98a26 0x40613f8100851b 0x221efc6a70011) (w 0x9fc0d841a7834e 0xa1e14380088363 0xbf21f3cbd90011 0x27fc00442fd84fe)) (q (w 0xfee13f895887e3 0x221cec39d0011 0x9fc51f43fd9482 0x40e13f81028827) (w 0x30f220bc27f1875 0x9fc5aa442584fe 0xafe13f82be886b 0x245221dc6250011))))) (q (q (q (q (w 0x9fc09f443f84fe 0x113613f89ec827f 0x22227c5950011 0xae400444538f82) (w 0x2f605e80088573 0x2da234c27f090d 0x9fc0f140b784fe 0x119e13f846683c7)) (q (w 0x1efa004c5670011 0xe44bf427f84fe 0x18c40c9446f930e 0x208c26a81ae88e3) (w 0x60a0d7c6b70316 0x155404541838a26 0x14b40fa408b8aba 0x19b42db44878a3e))) (q (q (w 0x123e59089968913 0x11be2378055131d 0x21b2147c437051d 0x10de253845f0d4a) (w 0xff405e86811575 0x114c1d483b3009a 0xff63308720817b 0x124627383e11085)) (q (w 0x12562868cfb111d 0xb6225acc7d18a1 0x12a41d7836d0922 0x131e07a8a6a8923) (w 0xea405b802b0665 0xa4c466846303e6 0x7ce1ff82330692 0x148c28c89fd002d)))) (q (q (q (w 0x30bc08d423385b2 0x117c1a48abb0756 0x7d414788fb0aca 0xb642918519095e) (w 0xa4e424811b8466 0x4419983310751 0x46c2238293002a 0xb6428c85230466)) (q (w 0xa8c452411b895e 0x1602a80048467 0xa4e34882d5176d 0x23121d5c7151399) (w 0x26942a881811a06 0xa5c4e782ff0316 0x133634a895d04f6 0x45c18082cb0259))) (q (q (w 0xcfc05087290162 0x4ec337866908b2 0x1d243e58b1508e6 0x15d43fc87ef0fda) (w 0x36421686950aa2 0x273c050c0650a0e 0x21fc01e895b123a 0x26940c088c50312)) (q (w 0x1be44e640b18316 0xc4c0ef8d170426 0x26b46d089cf0636 0x249453881fd0cfe) (w 0x2c45338d21037e 0x62c0c089a5118a 0x2992058c4cd0026 0xcbc37c85a90636)))))) (q (q (q (q (q (w 0xce434f81ad0c12 0x27343f787cb08e6 0x3642a88d170aea 0x8144e641178a0e) (w 0x231408b89ce825b 0x62443f842d0302 0x4b208bc18b134a 0x21fc216811705e2)) (q (w 0x26940c088c50312 0xd8457041178316 0x273c2a880a10aea 0x348448e85d500ca) (w 0x45c6d789ad1362 0x21fc462842d0a0e 0x62c0c48181134a 0x2864dd895b0162))) (q (q (w 0x2c61a285ff0b41 0x45e28281af1319 0x361a096ccd30765 0x1fda0fec29b05fe) (w 0x95413d86ed0f0e 0x68c2d142cb837e 0xa5c17f870b0b26 0x207c31c85f10596)) (q (w 0x184c0fe81b30a02 0x34844d6899b157e 0x123c4c6842b02ee 0x25a405789950b9a) (w 0x265c01c898f16f6 0x1d92057c9970d32 0x173c3098431048e 0x10b4123816c83fb)))) (q (q (q (w 0x62467e8875150a 0x2d844ca85cf0c26 0x265c01c898f0aa2 0x2bc488848f131a) (w 0x2652057c9991336 0x21d424a84311b56 0x265c0c081891172 0x56c55f899b015e)) (q (w 0x2e140b5848f131a 0x56e0c088b8815f 0xf2c11a84c31565 0xf8c20482148597) (w 0xd2435285a1075e 0x8d423086810986 0x7d2165c2cb0796 0xffc2918955185a))) (q (q (w 0x2e403983990692 0x130c165834b0796 0x62422843458d4a 0xe641f083450812) (w 0x2e403983af0596 0x1a94261834b0796 0x273a1a2c3490596 0x62443f448f892a)) (q (w 0xd141d944cd8862 0xd241e580b900e6 0xb2c26186a50696 0xea40398332868b) (w 0x21422644cf8766 0xccc4ae8337075e 0xd2c1a483e70796 0x113635284c30596))))) (q (q (q (q (w 0x123a26ac4c31571 0x23144d288e30a96 0x13544e680af02ee 0x541d7851d06ea) (w 0xc141f3844d00e6 0x111c1cc83e10832 0xb2c1a584cf0872 0xd241e584c30d4a)) (q (w 0xdd42b4444d868a 0xd242618073075e 0xb2c1f3844d154a 0xafa039c3490986) (w 0xcdc1d78539010a 0x111c0398333078e 0xd2c1a284cf07c2 0xb2c1f383050732))) (q (q (w 0xd2435283cb0986 0x2af42fe838e80e7 0xb5417242bf8a72 0xa8c44242cb8d1e) (w 0xc141658232860b 0x23142a48d148467 0x191c67189cf139a 0x167c0ec82988597)) (q (w 0x265a165c2cb060b 0x26921a2c6a50d86 0x1a941a282cb0d86 0x17c418242cb888e) (w 0xb2c63880730466 0x40404380bb0946 0x139c28e8abb0056 0x112c21c82bf08c2)))) (q (q (q (w 0xea420c83e1088e 0x13dc0398349075e 0x2aec4a985328177 0x2a2119c46109d6) (w 0xd246ac80a997da 0x2a2165c6b700e6 0x34fc15f40a98692 0xc1642483491ac2)) (q (w 0x21a063c71f018d 0x119c0c68abb0056 0xfbc0398349018e 0xac2338aba810f) (w 0x6c2063c34900fe 0x227c2cd41b183ba 0x1a94058868315de 0x46c18284e70a72))) (q (q (w 0xc1605d83731896 0xd161dc862b0705 0x21e1c180871379 0xafa1ccc3050176) (w 0xe641b7811d0466 0xb2c35280bb068a 0x6c4328411d860a 0xd42088bdb19d2)) (q (w 0x17f45de843f1922 0xd2408e8d3f103a 0xb2c4cb80730176 0x4c40434035860a) (w 0x2ec1a48035172e 0x1c646714035860a 0x17f4386864c810f 0xe842088087137a)))))))) (q (q (q (q (q (q (q (w 0xd401c8bdb0706 0xd61a480bb060a 0x1d405883ef0a71 0x2aec40e827f0d02) (w 0xd400680b708d2 0xd603983490d4a 0x1a042318b5f0201 0x1a9401a84810906)) (q (w 0x5201ac0730692 0xcd405880751ac6 0x1974340846107f6 0xd243528481063e) (w 0x10e420f4087806a 0x118c10a83fb066a 0x10e413a40b18692 0x338c5a240bb802a))) (q (q (w 0xcdc1d485a10c8e 0x2aec07483330ffa 0x2ec03986a50162 0xd4043852d0a3e) (w 0x31c09640b18692 0xd4043851f0162 0x10ec1e040358692 0x71c34082150176)) (q (w 0x1a9407e83431576 0x21e1a4803508a6 0xea42278447057d 0xccc1dd83c1066a) (w 0x21c1a4803508a6 0x2ec2208982810f 0x10ec34083f08163 0xd2405880868177)))) (q (q (q (w 0x28da043c0350176 0x2264452888b0d16 0x2ec3418c268163 0x31e1a4803508a6) (w 0x2c61e483690161 0x1a0c0638bef075d 0x114c05d8087078e 0x238a063c349006a)) (q (w 0x1d6c08f810f18f2 0x228c030857d0ff2 0xdd461783ae80c3 0x2474030899681fb) (w 0x35a2030c9a510fe 0x18405883770096 0x19143238ce301fa 0x16840d382870c96))) (q (q (w 0x106422580c7159a 0x30c27b84e71306 0x34fc1e38abb089e 0x2ec04383ff08c2) (w 0xd24352803508a6 0x23d464f403580e6 0xdac025c1cf12ba 0x5ac0398d5880c3)) (q (w 0x2a401a84c1010f 0x2a60748d70806b 0x2c64ef89f511d5 0x1bcc16482830519) (w 0x165c482894f0cbe 0x1e6c087854b0d06 0x364c3fc875b023e 0x1a946c08997021e))))) (q (q (q (q (w 0x13dc03988a30692 0x269401a852f139a 0x306c47a40bb8a4e 0x2ea063c0e901f6) (w 0x1fc4ae836b0a5a 0x14c0398d5900ea 0x31c0b9802911c6 0x273a014c0730052)) (q (w 0x299417f830d13f6 0x27343cd869305aa 0x7cc27b85230a4a 0x46c1478997017a) (w 0xd41a486a507fe 0x2ee01488c500e6 0x20c1c184510751 0x4c2298d591896))) (q (q (w 0x2574026806e817b 0x2d2037c02b017a 0x139c03740b58572 0x2aec2408539137a) (w 0xd2435286810b2e 0x2ec0148073006a 0xd41a486a50f36 0x257460d80b480df)) (q (w 0x317a05ac07311ea 0x356437a86ef03ba 0x2d423184530902 0x2b342d0802d0426) (w 0x2ee03983490d4a 0x1ef40ec81db09e9 0x26c69082990b36 0x2d42298d590106)))) (q (q (q (w 0x1a0c3408abb0056 0x1cc1a4806f0176 0x68c4d6406f8052 0xfac2d2809b9a42) (w 0x118c22984811ab2 0x2ee03983490d4a 0xac6ac80091575 0x2ec05a807f005a)) (q (w 0x2b32004c07300de 0x304418681d914ca 0x47c3ab8b3080df 0x1bc471810f0a96) (w 0x32c6ac829f11e6 0x231402980731146 0x269425489970052 0xd44e380090976))) (q (q (w 0x165c0a3400982d6 0x184c48440299362 0xa3c1d9406f8a92 0xd244d284bb07fe) (w 0x312a05ac009006a 0xd2425483b30922 0x1ac403740bb8012 0x2f61b683ae80df)) (q (w 0x26c403789970952 0xd24352879b0b2e 0x273405a8009138e 0xd424389cf09ee) (w 0x14fc62540c78a5a 0xa40378ded132e 0x2314447884513ea 0x1a9427b89cf018e)))))) (q (q (q (q (q (w 0x5ac01a89c70692 0x27a2014c9cd016a 0x1a4c4e786c90a92 0x19d46ac40c7939a) (w 0x23141b580b901f6 0x17c41bb80c70a1a 0x165c3cd85a10746 0xd400483490d4a)) (q (w 0xb644cb816b139a 0x31e03980b50052 0xee41f183831195 0x1ae407ec03515da) (w 0xd24352830d14e6 0x31c01482d90012 0x1ebc4a74087810e 0x1a2080c5090be6))) (q (q (w 0x1eec08f8b310e7e 0x277c284875b0fda 0x3144f78d010fbe 0x152c001800708ba) (w 0x402003c10f05ea 0x1a62a58c8d13ca 0x1fb44fa8ded139d 0x26c401a89c7139a)) (q (w 0x21c471854b018e 0xa416c8997016a 0x23141308060818b 0x3145988df110fe) (w 0xd44e389cd0036 0x2d404388e30a96 0x356401482d9132e 0x2e2030c07302d6)))) (q (q (q (w 0x3f44628bdf06d6 0x1ca4021803d0a1a 0x35642a58009071a 0x1eec1c2829f000e) (w 0x256c0b5869300d2 0xbd44d882891376 0x273404388e3021e 0x228c05a8035138e)) (q (w 0x265c063890500e6 0x1e030802905b2 0x10c443f82610095 0x273a014c01b0e7a) (w 0x277c249866917c2 0x232c20c857b0fda 0x2d4004802906ae 0x24144d88035138e))) (q (q (w 0xdac039816b087e 0x238a014c0070a5e 0x228c014810f14e6 0x14bc1b5895d00e6) (w 0x5ac6ac801b000e 0xb84456402980e6 0x6e40d181fe8097 0x1862b88e1b03d2)) (q (w 0x21e2bb8761029d 0x8c335865b0509 0x1d8c4fa814b10d2 0x3163fc87ed0e76) (w 0x79c05981bf014d 0x9840bd88cb014f 0x2cc42bd887f0832 0x1bfc4e7807d018a))))) (q (q (q (q (w 0x6c352808709ee 0x90409481f9019e 0x356402580610daa 0x10fc4d88029118a) (w 0x1c01a89c7016a 0x1cc451816b0012 0x232c03e80a6810f 0x106437f817b04c2)) (q (w 0x2cc42bd84f710fe 0x271c05a86a50aee 0x1b540fc804b006a 0x1f6003800900c2) (w 0xc1c53881390171 0x28c16840a784f2 0xa2408f822700b6 0x238c087816502ce))) (q (q (w 0x1fe43ad8767014e 0x904094808700fa 0x356402580610daa 0x244dd8029118a) (w 0x2d406780010036 0x10fc4d88035138e 0x1cc451800702d6 0x2ef2014c0b50f9e)) (q (w 0x265c16c84a9017a 0x1c00483490052 0x356404d81788013 0x273c2a48b3110fe) (w 0x2ec4cb807302d6 0x1fb401a89c7016a 0x184c6338a208053 0x27d44ef89c7139e)))) (q (q (q (w 0x142c1ee814c8097 0x1d8c41287bb0c7a 0x1fe43f9821f13aa 0xacc12d8669056a) (w 0x184c2f48869011e 0x1e7c3ae89cf0a92 0x30fc397800b0e52 0x256c088810b021e)) (q (w 0x184c058400b9376 0x32c00589cf0a92 0x2d4004804b118a 0x24144d88035138e) (w 0x228c003816b087e 0x277c05d899700e6 0x2542004c02913ea 0x124682400b8aa2))) (q (q (w 0x12e215849c8053 0xff202dc42b0e89 0x1ac41bf8061967e 0x20cc4fa88010c26) (w 0xff203ec83b104a 0x21e3588c45043a 0x20f44008a390485 0x23e35886131066)) (q (w 0x225204dc5631085 0x1002051cdb7084a 0x277c1fc861d0aae 0x82c1db40a793ea) (w 0x1df45ff8d671942 0x74c44940b19546 0x19f4451824b0d1e 0x125c37f88a10e22))))))) (q (q (q (q (q (q (w 0x2ce34f87bd04d2 0x74c44b8d811125 0x282a05ac68f00a2 0x33f444d8cab0ab2) (w 0x154405a88a30072 0x2d6235857f1132 0x1b1c05dc6ab1911 0x1c546d58bcd1146)) (q (w 0x2cc27b80b51142 0x15fc44c85510f7a 0xc3444388a705fe 0x210430482b90616) (w 0x182418d84968167 0x7f432988a0816b 0x129444d840b082a 0x1ac1e08c2717d6))) (q (q (w 0x218410c81a3035a 0x3040ab8185062e 0x15fc44c855105fe 0x2d46bb8887114e) (w 0x19fc33e830d06fa 0x2104304831b0df2 0x54c18587bd0d3e 0x210418587bd016a)) (q (w 0x22142128cf0816b 0xbfc44a8695016a 0x229c2bf88990aa2 0x2cc15c830d110e) (w 0x1aec3c789ea8167 0x1b1c3838859152e 0x356205ac6ab0cf6 0x1bfc0ac82190346)))) (q (q (q (w 0x1c54451868f016a 0x1ef417f87110632 0x15fc44c85510616 0xae41868887114e) (w 0x2cc42086090d3e 0x2d40aa82ee816b 0x225a05ac0b30616 0x33f4451813f1a96)) (q (w 0x1b4c295847f163e 0x1a7c37c84970cfa 0xa2a05ec1030c12 0x117c25482d91a96) (w 0x1440e988971126 0x1c5445188a10d1e 0x2d408180bd0e22 0x229c42082b90166))) (q (q (w 0xc2c3de830d110e 0x2282059c57f1132 0x226c5058899180a 0xe435b871d0e36) (w 0x1ac2ee8c62816b 0x1a9401a8b0f1126 0x2f601c88a30b2e 0xe405e84031ab1)) (q (w 0x100c41140bd914e 0x3145878822818b 0x1a942cb80bd1132 0x237c3008280817b) (w 0x300c59b40c58e3e 0x2e6445180c51142 0x2f444d86b10d26 0x221c05988a50572))))) (q (q (q (q (w 0xc2c1838841061a 0x318a062c8a705fe 0x229c45288991806 0x2b2405a8caa818f) (w 0x229c06388a3163a 0x174463140b588d6 0x36ac01a88a31126 0x226c0628899016a)) (q (w 0xc2c17f82b9017a 0xc3444388a71082 0x228a05ac0b3114a 0x15443648dab0176) (w 0x300a05dc8950a0a 0x22540718aa515fe 0x229405a82b90176 0x229c18688870166))) (q (q (w 0x12c44940bd85fe 0xd94194404b912a 0x1e9415680c901b6 0xe144878897032a) (w 0x28e437085f30096 0x21743e589e315ae 0x226c69a885710b2 0x228405e88a30072)) (q (w 0xbfc2a885050176 0x229c364830d110e 0x229405a88950d22 0x2c7a025c2b90166) (w 0x16941f480bb83ee 0x15c40d1821913fa 0x182c05d40bd895e 0xb7c41180bd13fa)))) (q (q (q (w 0x228c35589f9110a 0x2ee45284af105e 0x29243fe858b1045 0x12bc05d853f1b0a) (w 0x20bc451839508e2 0x221205dc895070a 0x215c4f181870526 0x2f635586c90e0a)) (q (w 0x180405e86110c9d 0xae4452871f11be 0xc1c42088a70166 0x226405a889505fe) (w 0x11b437240bd8096 0x9b416680411056 0x298c31a80e10f46 0x1c1407b87830f76))) (q (q (w 0x2cbc4ed87d5055e 0x15543e589e313ea 0x20d4419883d0aba 0x22842eb8723178a) (w 0x37c3558485017a 0x8041868887113a 0x229444a86910d92 0x12c44c80bb1126)) (q (w 0x229c05980b50572 0xbfc18583071082 0x225c2ad8558817b 0x1a645cf889b1142) (w 0x2f445180391b56 0x12c44c80bb1126 0xc1c18582ff0572 0xc3444388a71082)))))) (q (q (q (q (q (w 0x1aa025c0b50166 0xa9c17c40b39996 0x33446340b58a8a 0x1544cd40bb817e) (w 0x15443a40bd9316 0x69c035405590e6 0xee41e18534818b 0x3361758a2c818f)) (q (w 0x2322070c1e900d5 0x3de4bc88830e4a 0x235207ecb5b03f5 0x141c45a410199a2) (w 0x1014250410b92ce 0x21e2088c975150a 0x244c3411d8916 0x20cc40086e2825b))) (q (q (w 0x4c6309814906ba 0x7209cc5cb0039 0x1aa09fc9cf0f72 0x36ac461407180e2) (w 0x22f445a88c9180a 0x2df44e081810072 0x232403788c2828f 0x6044e088bd0176)) (q (w 0x51c38d86db08d6 0x5ac60a81478072 0x52c59089a88297 0x223c6d589ca8297) (w 0x51c58a8a8d109e 0x5360a5845502d6 0x2db44bc85cd0cb1 0x26d40a682d7059e)))) (q (q (q (w 0x2a34400884f111e 0x144c0a58b150f92 0x46406f814705aa 0x11540b586950072) (w 0x52e3648292828f 0x26a20a6c5510929 0x211c05741598e3a 0x3320a3c6b7028e)) (q (w 0x231c05d8c9701b2 0x1ac4309818102ee 0x26cc0b5869508d6 0x2bc5bc80670072) (w 0x27440a386b7000a 0x1adc00280af16f2 0x33844e44165828e 0x2bc25c8b7902ca))) (q (q (w 0x48c35b8147000a 0x363c0574123959e 0x16420a3c53f0a92 0x27420b2c2d50a1a) (w 0x1c9442089cb027a 0x1ee414d8cb71a3a 0x2c646a5853f12f2 0x15843478d8f18fe)) (q (w 0x273c46488831352 0x6240c0812302d6 0xc5c1cf8aa482cf 0x5e60b5829b1082) (w 0x125418589471399 0x26942168d970536 0x5e4462811110fe 0x14fc2b68cb709de))))) (q (q (q (q (w 0x5ac24f8b191a96 0x6240b3848d0246 0x17bc5d3818b0302 0x309c640411182ee) (w 0x2e9c65981110cf2 0x339443141118bde 0x5e60f2806a82cf 0x11e20d3c25d0431)) (q (w 0x23409789dd0476 0x2f9c557814f0606 0x10843b189f5147a 0x2144422884b0852) (w 0x231444782d5092a 0x2840c4887f0302 0x26ec08c80df0a0a 0x1a5406185510246))) (q (q (w 0x180c6a4408d82d6 0x6c62868af6835b 0x71e2f985091041 0x74e2e685d71361) (w 0x76e2b68cb71ad5 0x2e20eec32f0dfd 0x1f841988337145e 0x7a6223828e83cb)) (q (w 0x11ba0fcc0391369 0x20e400241fb832e 0x82e148800483fb 0xd2a109c3b906a1) (w 0xb1400242158986 0x87e6008004843b 0x14c2113c11b07e9 0x1acc06842338d3e)))) (q (q (q (w 0x906224800481a3 0x992073c0e70009 0x345c00242438d22 0x9762f18ad48497) (w 0x21a132c5e11681 0x186c12740878442 0x93e34889da8443 0x1213ac50506f5)) (q (w 0x1ac40e4427f862a 0x29e1b180a68393 0x112140c5cb1411 0x12ec0f940458d6a) (w 0x95612a806a83e7 0x1aa12bc25700d5 0x93403541a18342 0x986130806a849b))) (q (q (w 0x1aa131c26300d5 0x20c03540818102 0x216042806a8107 0x1aa03dc07b00d5) (w 0x1d4035406d80da 0x6e60dc806a80eb 0x1aa0e0c1c100d5 0x6a403541a38346)) (q (w 0x1fe03f806a8353 0x1aa0ecc1d900d5 0x78403541bf837e 0x77e0ef806a83c3) (w 0x732035c1e700d5 0xa840b541cd839e 0xf7c06285a6839f 0xa1e131806a83cf))))))))) (q (q (q (q (q (q (q (q (w 0x2572144c6a30ff9 0x1712146c0b91b56 0x33740e1428f8382 0x14fc282828f0ff6) (w 0x12943e187c51aba 0x2e9c25b84ad0966 0xcd419981e5066e 0xa241e083c70776)) (q (w 0x70e14681cf051a 0x62144c6a50b4d 0x1ffc10282918302 0x2141d689710832) (w 0x7942e887c303ce 0x2e419983370662 0x130c1d742a78f8a 0x278c05281a4855b))) (q (q (w 0x6416a8149106a 0xe3c0f385f10302 0x1fec2af85d10fee 0xcdc0f2868b0382) (w 0x1f0c23583c1078e 0xcc419981d9055a 0x9442628d828033 0xcc405c801912ba)) (q (w 0xeec19a81e50db6 0x14341724019878e 0x1ffc216829105aa 0x1ac04088270316) (w 0x168400c85f104c6 0xd435282890f86 0x1a2c19b83310172 0x660b582a103ca)))) (q (q (q (w 0x74153828f0ff5 0x1f1419b81c30fee 0x660e783330032 0x6600c812312b9) (w 0x24ca0e1c1c10535 0x79a0ecc28d0032 0x643fe828d054a 0x796198833703b2)) (q (w 0x792022c35d0089 0x94601681e798ca 0x226a0f3c07b03cd 0x2962144c0390246) (w 0x20240e442918e2a 0xd3401d42a590ba 0x2141d842a78352 0x265c1ae8140855b))) (q (q (w 0x159404d414192ea 0x29f463f84b48137 0xabe22f852f0952 0x17fc131871f0cad) (w 0xac30a42b38886 0xa62015c6a5005a 0x88c01442b5837e 0x184c3ea85b70b6a)) (q (w 0xb3416989f51002 0x14444a42238bc2 0x1a0c5c842b9914a 0x70414d829905fe) (w 0x78215fc9f513be 0x2c6469842c58352 0x2a4a165c29b1a22 0xb3e03d812701ea))))) (q (q (q (q (w 0x4420e1c04b0385 0x6fc14d42d180e2 0xb7e549889485af 0x165c170c74f01ad) (w 0x307437885d70f9a 0x32ec0f242eb8c62 0x165c075840d03ae 0xf6c25b83731b22)) (q (w 0x75e6978c8081d7 0xbe62cb81a916dd 0x117c23582cf0221 0xc160128150859f) (w 0x442183c6130f15 0x44622f800d19fe 0x36006845f05a1 0xa1c0df8d33024d))) (q (q (w 0x70454d42d19346 0x103c59d43158322 0x75e22f81d6862f 0x73218cc1c103cd) (w 0x9ec63282970462 0xa6428a806a839b 0xd0402242318536 0x132c01383b70ede)) (q (w 0x277c4cf894906ba 0x1abc35d8833014e 0x12340cf89a70d16 0xb4218fc123134a) (w 0x5dc46d855b1bda 0xc7c4b58a25010a 0x20cc4fa801d12fa 0x269c34586af0d76)))) (q (q (q (w 0x48c4d2848d033e 0x48c4d2816b0542 0x213c149816a85a3 0x269c36481fd151a) (w 0x123409189a5033e 0x364062839c833f 0x1cc4be819f0186 0xb442e985d112d6)) (q (w 0xa1a061c123134a 0x30c4a540c5837e 0x36bc12a806a8187 0x67e061899d0382) (w 0x7040cf807103cd 0x26940e780c3133a 0x70403540c38246 0x30e06189a8833f))) (q (q (w 0x1d40e7c23102f1 0x164c2d141fd837e 0xa4e204851a8463 0xa4c21e8da30949) (w 0x2ebc1c08dde8527 0x7042af80c71202 0x296c1f68299037e 0x210409e8603034e)) (q (w 0x312168c263064a 0xd42dc40c580ea 0x29641848232863f 0x98c23585fd0376) (w 0x6ec0d283b48377 0x2e9418b8d848377 0x4940f381e50467 0xb42092c07100f6)))))) (q (q (q (q (q (w 0x6e43de89ad03d6 0xc4c50c42d18302 0x77c33f86791082 0x49416882990536) (w 0x496131800f070a 0x5c0f241bb8376 0x250a008c011002a 0x95c10c40158aca)) (q (w 0x76200bc1a3012a 0x9ec038c07100f6 0x256116896e80f7 0x2ada061c0c31319) (w 0x2c4c2db42038406 0x4864af812084af 0x22a20c1c0d90305 0x5cc47242d182ee))) (q (q (w 0xca62bf88a4862f 0x652197c5d112d5 0x182400b41958506 0xcc602980e0802f) (w 0x1f2c4f18b470485 0x60c45242438a0a 0x30c44c4333910a 0x70418c81ce866b)) (q (w 0x224a18cc5970356 0x16219bc8a10bae 0x1ed405a405986c2 0xd061668c42816b) (w 0xb7425085ef0809 0xd0e254845f010a 0x38205cc2f70171 0xbb21a2c07f0352)))) (q (q (q (w 0x62176c0f50d4a 0x29d40ec401981ea 0x76601a889281eb 0x262c2a8817311ad) (w 0x10ac68e857d0a0a 0x36d435d883d1472 0xd462f5898a8697 0x5a428382711179)) (q (w 0x20ec412883d1472 0x142c45541698856 0x2f3c45b805b0f42 0x28dc1a8854d02d2) (w 0x20ec412842b1a3a 0x16e3478db50d76 0x4ec29f803d14f5 0x141c06c873306ce))) (q (q (w 0xf0c4c289cb1186 0x28e441a87cb08ca 0x20ec412822d107a 0xf63478db50d76) (w 0x10ac02d80bf146d 0x136c3478db5007a 0x5a60e08c10807b 0xf60c083190079)) (q (w 0x221c45281371109 0x28dc2a885050a0e 0x2284355842b1a3a 0x1a3c01e8895114e) (w 0x9c446e403d81be 0x154441d882509ba 0x28dc68e85030a0a 0x1a3c6da86bb0856))))) (q (q (q (q (w 0xd5e2a885b2845b 0x1a0c25284150b91 0xde40e082991536 0x37c138889a86df) (w 0x126441d88250856 0x1602138c8a7112a 0xc9c02083390352 0x1e8c13885ad06f2)) (q (w 0x141428188a51946 0x28dc597853f09ba 0x1264355883d1a3a 0x225444e88a709b2) (w 0x123435b842b0302 0xfcc06f868f0ade 0x15440b888e08083 0x5fc07e42719396))) (q (q (w 0x9c41bac57b064f 0x272c24c883d1472 0x104138c9851142 0x28dc18c8db48083) (w 0x272c45383510856 0xdbc02d43778d1e 0x347451b84dd017e 0x1a3c35580df0856)) (q (w 0x3f40ba88e086f7 0x230c2838a3719a2 0xdec1bec9851142 0x1aac35d883d1472) (w 0xf4008804106ee 0x4dc46a403d8d1e 0x15ec282855112ee 0x1aec41e8a39146e)))) (q (q (q (w 0x7d419389790d56 0x5dc46a40418d1e 0x20f451c857b0aa2 0x1a3c4bc86ab0d76) (w 0x7d60ba88d4826f 0x23a193c9790aa2 0x23e41989f51226 0xc9c047836f12d9)) (q (w 0x1234020813701fa 0x1aac35d897312de 0x21c2020c9790d1e 0x42c245810102ea) (w 0x1aec41e8a390082 0x25e44b988930d56 0x1a3c06f803d12ce 0x604453403d8546))) (q (q (w 0x153418c822c8083 0x23e34786ab1a3a 0x23a080c30d05ad 0x221a047c0df02ee) (w 0x1544047813782e6 0x10434786ab1a3a 0x145c0b4834a811f 0x1dcc3f2808f11ae)) (q (w 0x150c2a88825012a 0x347451b883b0a9a 0x10ac02086ab0d76 0x51401e83cd0d1e) (w 0xf6151827101be 0x28e41ba835712f1 0x1aac44986bb107a 0x1a3c01e89790546))))))) (q (q (q (q (q (q (w 0x141c0b488a8807b 0x34742158551146e 0x235a047c68f0d56 0x2fc02d808f02d2) (w 0x347451b85430aa2 0x1a3c35580df0856 0x1aec41e8a3906fa 0xf434783770d56)) (q (w 0x7d407e405b8546 0x224c1128a370aa2 0xa8c45a810b0d56 0xf402d896712f2) (w 0x3194038403d8d1e 0x23e0e0828700b7 0x1042a88357026d 0x6040ea88a4812b))) (q (q (w 0x10b420d84f704ea 0x254554857b0aee 0x27d406f803d0c62 0x1aec41e8a391066) (w 0x25634780410d56 0x22542a8817111ad 0x10b40bf88728217 0x25444a810b0af6)) (q (w 0x1aac35d883d1472 0x106151868f0082 0x10415181811125 0x274438a81ba8083) (w 0x15bc45388c90306 0xb4444240958c62 0x28e42a8857d0a0e 0x2192085c499107a)))) (q (q (q (w 0x5162a881770312 0x514443817b10c1 0x2542a8810b085a 0x2212085c03d0082) (w 0x15ec399842d0ef2 0x126441e8a390216 0xa8c020803d012a 0x262c2a88784812b)) (q (w 0x10b40c488728217 0x20f451c810b0af6 0x262c34786ab0d76 0x25da04ac09519f2) (w 0x259c45a8183001e 0xf43188041012a 0x1060d180e0807b 0x229a04ac1b90f79))) (q (q (w 0x2372085c7b90632 0x51646a85d10632 0x68c0d380330b49 0x9440f040338c02) (w 0x98c0e0819f02d3 0x12c19b8c6905ae 0x5d601e818102e3 0x98c14381ab02d1)) (q (w 0xa8c0ba41698b2e 0x5fe18c86f082eb 0x3820d3c7150249 0x5140cc8b4300f6) (w 0x16e468b82d50e56 0x18cc28380d9034e 0x5fc13182eb0ade 0x70402d819e80f7))))) (q (q (q (q (w 0x5c40bf826300f6 0xa8c01e81750216 0x25fc18c8cf880b7 0xf402d89670ba2) (w 0x16e1148104807b 0x29ba03dc2a10079 0x298a082c61b047a 0x42e2a8800b0bf6)) (q (w 0xa720a2c8891299 0x2b1400841718cfe 0x195c327867b0c4e 0x5fe109884282eb) (w 0x74c0ddc00912e9 0x2dc16c81d683ab 0x3c435282a8816f 0x276133809c81e3))) (q (q (w 0x5a0bfc62302fd 0x1074360401785f6 0x184c35882e3166a 0x6a45ee81de83eb) (w 0x6ac06b828d0422 0x77e0e0869f0b2e 0x5d668f85fd02e9 0x5b4368830300f1)) (q (w 0x184c66c8d8716a2 0x2bf451d40798aa2 0x1a5c177830b0df6 0x22620b6c71105e6) (w 0x14144c24211853e 0x141446b42139392 0x25fa114c551192e 0x2252116c9b30a0a)))) (q (q (q (w 0x1e418b423d951e 0x2b2411b842b0b9a 0x9d601482a484e3 0x2ec4c4850304e1) (w 0x21ca138c039045a 0x217451c8b31030a 0x9c42828ded053b 0x84c01c822d0176)) (q (w 0x9c40b9822884e3 0x2ac1cb40bb8176 0x10741ad84070492 0x7d43968a630efe) (w 0x216456e885b0c26 0x2cd2055c5cd1bda 0x61443b842f047e 0x33aa0fac96b1346))) (q (q (w 0x16d42db80dd06c2 0x17c40cc823112be 0x9b41668477050a 0x25ac2e681f50156) (w 0x25244cf8699121e 0x13fc34a86130d62 0x1cec28988bb0a1e 0x1f6442c880510be)) (q (w 0x26746f6885713c6 0x2ae4d186c90072 0x1f2c40281b704ad 0x215c42c8001067e) (w 0xc041428705033a 0x1da43b6826d059a 0x1ac406e83d714c6 0x143c27f86c90d2a)))))) (q (q (q (q (q (w 0x6762ae83c48003 0x298c00083010dd5 0x13fc1eb86c90d62 0xcc408f40018a1e) (w 0x6a431d81090472 0x3d43ad88250036 0x2104428884d05ae 0x1b2410085f50fb2)) (q (w 0x10bc11f863e8213 0x61442d8877104a 0x42400083030e0a 0x17340ce80dd07ae) (w 0x267c246890f12d6 0x267430986b11292 0x13fc36489a30072 0x2ac28988bb0a1e))) (q (q (w 0x25f40338417053e 0x2d643f480bb1132 0x28a43ca40019b56 0x13f44c540ab8db6) (w 0x405587e90177 0x2ac0ac8b1c8157 0x318405b40018002 0x306a055c4a90f8e)) (q (w 0x93463b40b78002 0xbcc27b82ef01bb 0x40404e80f48213 0x704632409d861a) (w 0xbfc50d415983be 0x271c00982d703be 0x7040ea8c7a8027 0x2e40de8c650672)))) (q (q (q (w 0x1fb44fa801304ce 0x356c47185510062 0x25d42158185013a 0x1c544e384f70012) (w 0x5d2009c9a50212 0x9a41318d1f0da6 0x1ef4077409d8e2a 0x19fc13c81b903fe)) (q (w 0x3be1868b430536 0x75403c410989ee 0x42447181591362 0x25d404e89c70856) (w 0x1a8436d84f70012 0x4c46289a50a16 0x273c00088a3016e 0x20941f240138002))) (q (q (w 0x6a43f9823903ba 0x10c44068345069a 0x61416b887f01ea 0x3bc471869f05e6) (w 0x271c0ac89b10c26 0x361c00b8a88816f 0x25d405b82ff1082 0x10ac0e98078802f)) (q (w 0x26c42a88613002e 0x13dc077815911c6 0x141c46285030db6 0x26944e38013130e) (w 0xa440008c1b0002 0x141c46282f309ee 0x44d28013130e 0x2e2009c001139e))))) (q (q (q (q (w 0x70463285970356 0x15442188be11362 0x5cc0c288e310fe 0x2314282898709ee) (w 0x27344e386c90a1a 0x44d280131836 0x106c50f8806802f 0x6fc026828680f3)) (q (w 0x2a9c2c28650809b 0x166407681c1069e 0x3040de82c30372 0xa34074827b18ca) (w 0x1a94131845f009a 0x68c420404d85ee 0x2de0df82d703c2 0x166420a840b0ca1))) (q (q (w 0x3b40de82c31086 0xa34074827b0182 0x1342528245016e 0x117c352800905ee) (w 0x13dc4c3826302e6 0x2734282850d118a 0x4c00b8c1b134a 0x600089cf0002)) (q (w 0x23142898bc9130d 0x4e000857f139a 0x13dc2b18565086d 0x15fc4e68513130e) (w 0x4e00088c50026 0xde40f2839b0589 0xa3c0d58c650b86 0x4a00bc5970382)))) (q (q (q (w 0x460b8001030e 0x394088828c8003 0x117c64982a9165a 0x13dc246898714ba) (w 0x4e4e680010232 0x141c46281810001 0x3c2009c9a50026 0x14344c388c508be)) (q (w 0x12344d280130a0a 0x62c000811909ee 0xc1c40f40138002 0x48c009404d8c7e) (w 0xa40e440018002 0x33642a8800b07fa 0x21c3d080ef11c6 0x1fcc40089f5104a))) (q (q (w 0x1ac43098d370fda 0x25d44e7842b164a 0x26ec00080ab03aa 0x382009c9b1138e) (w 0x9540d0802980fe 0x6e424f81ff09b2 0xa6c07a868504f2 0x238c080830d1686)) (q (w 0x184c066853f0aa2 0x32c4e380010d62 0x261c34a88a3134a 0x269400980ab939e) (w 0x4e00b89b1118a 0x257c2c7806114c5 0x1b342fa8801104a 0x1fcc33086670d96)))))))) (q (q (q (q (q (q (w 0x28ac57b82e50fda 0x26ec4ba842b164a 0x75416c806192b6 0x1a4c4d88001130e) (w 0x71205bc9c705aa 0x8c0a7809309c2 0x1d8c2138431040e 0x8141ec8d0b0e56)) (q (w 0x273416a80b707a6 0x26ec00080170026 0x32c4d289c712b6 0xff2009c8a3118a) (w 0x33642a8800b04ea 0x5ba05bc6130d62 0x15ac2528a01009e 0x2dc471830d1686))) (q (q (w 0x27d441280870f42 0x1fb43f98a391002 0x25d42158b251a6e 0x13e4d886131376) (w 0x273c02784a91a95 0x117c0ea851d0516 0x26c405589c70002 0x56400988c5134a)) (q (w 0x7540048060809f 0xb5434980011362 0x13c29b89cd002e 0x271c4d288c50026) (w 0xd8459f8d048027 0xa94280800b0f42 0x26c40ea86b10c26 0x27d42a8842b1376)))) (q (q (q (w 0x1fcc51c882502b2 0x3bc4718cd10fda 0x14bc4e782af12ea 0x13e4e389a50002) (w 0x19a44fa88691361 0x334451687ed002e 0x1a544e380010aa2 0x273c0b988e301a6)) (q (w 0x2694451804f130e 0x1544662404f8026 0x271c00089cf0d92 0x5c4d8817311c6) (w 0x2694009804f139a 0x17f46c48bbc8027 0x1a8438a8263013a 0xa6c04a8324809f))) (q (q (w 0x2ef204ac30d00c3 0x210409e86030526 0x117c38a826300c2 0x194c2228900813b) (w 0x31c3178cb7061e 0xc2c189813d0c06 0x27426c80611082 0x98c38a8095031e)) (q (w 0x6e44208de8813b 0x112c041828704be 0x63c04e808384c6 0x2761318715012a) (w 0x10b43b9874102a1 0x150c2a687630846 0x1b2468a885115ee 0x2ae16a8693111e))))) (q (q (q (q (w 0x26ec0008975139e 0x684100802912b6 0x6e414681ff0036 0x2d0c14d827b04f2) (w 0xa61318101061a 0xa44718d17139d 0x32c4d2809d139a 0xa600988a3118a)) (q (w 0x4bc1ea80910865 0xc0c0a78151100e 0x1254478876313ea 0x1ac42a88851108a) (w 0x24616a888f0d92 0x4c13187150129 0x63c0368250813b 0x98c0e0819f03c2))) (q (q (w 0x1b60098029013a 0x944142826b17d5 0x7040cf81e10332 0xb5444788510e76) (w 0x273c03689cd0d26 0x228c46280cb0052 0xa60098263134a 0x3040d082b503c9)) (q (w 0x55c0a98a5b0432 0x210409e860302aa 0x98c1798715064a 0x862036c0290026) (w 0x26b40f280970342 0xa6c14b81b904f6 0x2cc4d8409785ae 0x32546c386b10c22)))) (q (q (q (w 0xb242f8809705fe 0x15443648c9d13ce 0x10b40b988e304c6 0x2764ba89cf10fe) (w 0x261c61482ff012d 0x614131809d006a 0x154436489e90be2 0x1a4c4e78c9d0592)) (q (w 0xa0c000817311c6 0x238c3498001193a 0x1b44e689cf02e6 0x4e4d280130052) (w 0x992014c7cb0dbd 0x11cc37084570676 0x1b63e589e308ea 0x21a2009cc1b0025))) (q (q (w 0x238c4d887d502be 0x1d8c4fa8387002e 0x1b243728851108a 0x271c3498001139e) (w 0x273416a88a30196 0x27646280130afe 0x16d44af83610275 0x184c059c801147a)) (q (w 0x198c33688451096 0x2dc40a589b103a6 0x26ec00089cf002e 0x32c16a89c70d26) (w 0x4c2bf89cd118a 0x25d4451809d130e 0x1b843368222813b 0x1d4c3e589e308ea)))))) (q (q (w 0x1ac436486930eaa 0x16d205bc75b07a6 0x116419d811f0712 0x11d423981630cda) (w 0x27d451e870510d2 0x184c422884b1002 0x61c04e40b98d62 0xba423a409d8026)) (q (w 0x215c42c87cb100a 0x272063c6b11bda 0x7dc008409d9836 0x183a074c4af13fa) (w 0x3b61a285a5041a 0x77c1a90075 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118205553811509),(2,8322211925),(3,1135043459835043960),(4,136353737678968),(5,14093884494344469569567),(6,7969961830870668075048),(7,139096342003784),(8,14631420108),(9,9150593985084170108981),(10,77380144799410672119767247),(11,131956899242024),(12,959350843269857414),(14,66527433515093),(16,37783433354946641343717405),(19,38388007003775638369280070),(20,567611759361705387738036258646578765545476),(21,990909029164327045),(24,1585336894332993567),(25,8892285516612787085352),(26,16174981321),(27,16107044936),(28,2040039),(29,76171181955672715442585733),(30,64987585124560023427915816),(32,96768634191912),(33,3579091739247999762454),(34,1022627332334852472087108984872),(37,12819038232),(38,35893516918729951137168774470514114608),(39,9335169526510067318824),(40,139102516093015),(42,1139528367697166352),(44,99136086636484343516962823),(45,4095654600562530680862),(48,1153060605579886632),(51,138555176222816),(52,2535593389368748322620184807596057),(53,96768164429864),(54,4649875535350175366802296832777266295111778324),(55,38388006967746292936835159),(56,689131016530862120),(57,14295834777),(58,110510113611816),(59,1585335794821365789),(60,38387896242242555669504073),(61,7933054824775393484853),(62,113945944480637461352546351),(63,110510113595432),(64,84122371432488),(65,9445872508949656379432),(66,110511187370024),(67,115465624213968196416708655),(69,314468810017930061362114166815),(70,378854689194143019708745162783),(71,1085494514057388072),(72,11602063195353064818041053460679233553791013068820),(74,1153060604640223272),(75,8707718990086014214184),(76,61146779990770191806619566153929130000),(77,9150598493086072537208),(78,74962256221646270665523253),(79,2150128559605231334346751075393563),(80,74959046060272253382598687),(81,954848893110493205),(82,14020097521899533074492),(83,124826276911221665302241359),(84,972894630990553235),(85,1416267478904393604403971885550323536815620100),(86,539068416266718458408634578121970246172713),(87,117658012811350),(88,58488607943028569643059529215275008029),(89,315067327256866266265351654467121699206612201712984084),(90,58488567378209362339718681320772435999),(91,382498484449148924813524459263364262330388),(92,285123625092330582038747868319045734945801669225685012),(93,1135023662786420829),(94,139102583947390),(95,954848891298914397),(96,118207835963539),(97,123159664861280),(98,132504641134632),(99,1416267480566253152360164230237953990315900934),(102,2576158208575940983007486350630932),(104,14093884498192559169583),(107,1080990919329956006),(110,140750106255400),(111,548888),(112,96768030212136),(113,38388007003775639711555615),(115,38387564173822132971020313),(116,123709488201929),(117,1080990918591979673),(118,623994322876185449661385973800),(119,76171181955663918544232488),(121,140754401198236),(122,104462598307893),(123,4056868201548569772084925674881121),(124,1720513054888607838),(126,1080973871396167761),(127,14093884489946221633567),(128,10671415336),(129,954848893111279669),(130,111225861386500695405223977),(131,14093884498193632993367),(133,34894767858756205732264279960763345557466126843935),(136,972895731307454599),(139,7895769480027804713045),(141,123709488275657),(142,106393958276941749362106460),(144,3991994022591663856214842161615652056113233926),(145,2039961),(146,42540427911503652240829921324994265128),(150,136352931709012),(152,21104030033903153040045177614629527625),(154,117108659953811),(155,86321863573528),(156,544997684231725141),(159,9150620998433852022869),(160,6937198167393267421107041014636569),(161,38388006967742993730805780),(162,8486403063658440163395),(163,7859002095970298896479),(164,1693419988130267223),(165,14020097521897116704797),(166,38388006895676051561898013),(173,117658012532764),(174,77380144848955764572029102),(176,115465624213973144286584926),(178,14020088505352818434077),(179,106391228158810043718377500),(180,1085494518219063336),(181,52),(182,139104932823197),(184,1139540462862303411),(188,91270472073256),(191,74962293187201911955824760),(193,4612231011162609066013),(200,1040449725517078681),(201,123703179214920),(202,12544222867120810598453),(203,1139537163924217958),(207,127005405282344),(210,11073994836),(211,5132046386344307908095396023238696),(212,11074052136),(214,9445872513900345172141),(215,123709420413014),(216,37783433390982035298287645),(219,1324083581899038726),(220,11745419304),(221,136353737015368),(224,15503515688),(225,127003793883160),(227,2576175539736601690325922725101645),(228,945894393560867997995703713862),(230,126453703295017),(231,11141185576),(235,8486475169637701582982),(236,1085484618385784856),(237,633901773675225362939816411294),(240,96768164659240),(241,72846267147477943760134197),(242,9798992004),(243,747681659978039336),(244,123709689569481),(245,1153054011194450085),(246,1693423287000694837),(247,115465033918169381509677135),(248,37480611392548597035008028),(249,68010194880092555298668597),(252,16711139430),(253,1139537163924963430),(254,13489987624),(257,13577312602188096708653),(258,4612122914325856165917),(260,2576140873485459673672115334627372),(261,12544222867120810532889),(264,1008889885857587241),(265,9298239993615932465245),(266,9002970490153102155909),(267,131954147115140),(270,38387158345452511361024053),(271,4685864854623078293529),(272,314474553079813667132507963450),(274,36574359943371621858451485),(275,8486515704233505497222),(277,1153054011597119655),(278,9298194957618987671645),(279,138552828133500),(281,8486475169636828897427),(282,950370032562618505),(283,1135044009858662472),(285,32039854985043498058162180),(286,9298113859840010592280),(288,4353868498393769435161),(289,126035128903314407644692500),(293,38386973832974676332371997),(294,11879702568),(295,114860497212371975625351241),(297,16980517041),(298,11879686184),(300,1013428127350202515),(301,123314603042287727034376258),(302,277332120254960645426268094510),(304,11879456808),(305,16174686248),(313,136903425425432),(315,9187469457737461080260),(318,7748786679091591310113873104453710),(319,38387305919405101037404213),(320,38387859407310000103342167),(323,132502292332584),(324,16710942744),(325,1139542661952872654),(326,80273342496888),(327,127008761233448),(334,115762469354715266742468692),(339,76171181978181916681084968),(341,1022576860456655824562393112658),(342,7969930299079226761256),(345,132506252320808),(347,4612217496515839189062),(348,5608368711287790272536),(349,1085494518957596873),(350,12618144967897949855766),(351,124830113842994546272297000),(352,314474553079777631738687881296),(355,9298258023415256064196),(357,1035946675981058238),(359,65289927318492512938360872),(363,12751790120),(365,131953408917636),(366,117111478493317),(367,116554675683352),(368,131956899332262),(371,77380587606848379209236637),(374,972895731307454597),(378,4612217496515839189014),(380,127007888285736),(382,1135011021691519029),(386,85837127704329595545354245),(387,1022603762376655270768664182887),(388,139104395796668),(392,940940819941250617650820399181),(394,1040449724912705576),(396,127008022667304),(399,76171219002310186616430697),(400,7895909108658213396501),(404,123705259687960),(405,983027758704023976658424029188),(406,314474553079777631738687561757),(407,8265042131474853978208),(409,623968933515151820229897003032),(410,123159664394264),(411,8855337958877063618584),(416,14020088509750529450037),(417,968391031363149864),(418,110512730841128),(419,8523368657784785150085),(424,954848891366023261),(426,127008761258119),(428,436896997912944662),(431,1076477972109123721),(435,12987079838376689000521),(436,126458199482487),(437,990909029500035219),(449,1035945575865442438),(456,1153054009516957869),(458,8301998720047989596184),(466,122060220711091),(467,1013427578130645113),(469,1157561459850313848),(475,15053020595190753755202),(478,1139547059529613432),(479,1657456611449176144),(487,572009935610241048),(488,707134966928760919),(492,4612068857383009550348),(493,1040449724912705683),(511,123709756711113),(521,954848892909838389),(530,702645110458195989),(538,8855121764102300934165),(543,1139537709519003701),(573,35062427851552446051024916),(579,1080985420899664029),(580,108203214782563847118676006),(581,1585329197751697425),(587,1153060608667254972),(589,1409171),(606,124826276816636177120157769),(607,8892371098750474723463),(611,990910679572750469),(612,124826276857169123925016663),(613,12618144960200965808201),(614,9150274177281207050321),(617,11678351519),(625,1040450275608510665),(626,129661795582611912733114394),(630,8265114240752717185182),(640,124826276857169123925016614),(670,108205022599515166275854406),(675,983027758704023976658423955460),(681,99438502590357785601949734),(684,4685981958111276752969),(687,8486470664937689784454),(703,2072801),(707,15238051027666000945239),(710,124830114018639879542071318),(718,124825428261900238379884582),(722,15839297700),(725,130857387319462),(729,10537345054),(759,968391028141875336),(763,9298240003512342618217),(774,99136086636478846428848196),(784,13503521126143398363182),(791,131407076245678),(793,8486403079601895841820),(818,15385147571205036466236),(824,111225861422538290866479152),(862,299616552525263439123412410385),(864,309519165997544756919495245870),(878,462804790492092631454458246583918480490502),(889,2535593389368158013301776670228502),(903,127004734201991),(915,1769950938648330244),(917,37782326446705681499455508),(919,1823994134176776196),(923,4686036004055785652309),(925,3547445),(926,3579091736498750930966),(929,3350797),(931,134153573482605),(933,1769972931565568044),(940,257515709381291290243394338824),(941,3547417),(943,3350811),(945,3547421),(951,3350823),(952,136903425753172),(954,14499618272979467206722),(955,1783483730447679532),(961,14942340130748496445506),(968,38388007003775089955758153),(971,15237582624165011775561),(973,9298258023415256023236),(976,13577312605488242360365),(981,2535593389368158013299027756630036),(985,3481929),(988,1035937873914699881),(989,14610298737421724516418),(990,16980091054),(997,3416405),(1000,314471832406338143370275766292),(1002,14093884498193834369086),(1004,14020088513050473570349),(1019,963850593599782998),(1024,3383655),(1027,14093884496543895789647),(1030,12987079847173117173777),(1032,14093884498192559169598),(1035,3006791),(1040,2576175539736601708340871393149008),(1042,3481969),(1055,77380587606836832189685934),(1056,1564844),(1066,108206203191135883687157798),(1076,14093884496544566927454),(1078,73752592545788292178264270),(1079,120411020517535),(1085,14647097636781151133702),(1095,14020097521897922011165),(1120,702630816807034901),(1146,74960817064825511073480744),(1154,136354877857879),(1157,4280081524298089144340),(1159,16711868617),(1182,954875284611965065),(1192,14093884494344268242975),(1193,896314743211597958),(1198,1116972980930379896),(1202,12544276913065118244884),(1217,972891882211803271),(1232,14093884494344268259387),(1238,1425580),(1244,109961431023644),(1248,10268442652),(1257,12618036868861838114889),(1260,12618104422856248696854),(1263,3383639),(1264,60450460408816211336028227),(1265,3416445),(1266,3121505),(1272,1540282755446104086),(1273,38388006841633956014825497),(1274,3383679),(1285,977347095474798616),(1286,34155954870289455863029782),(1287,124826276812127629019258942),(1289,136347495694366),(1290,103367843513964111937658905),(1294,3137889),(1297,1080990367828746281),(1299,122060287959206),(1302,35062427860563493932122132),(1304,279805582297442758076450619465),(1308,3514721),(1310,3449173),(1313,34155954870293305093595158),(1317,10267901980),(1319,38388006981253792948478012),(1320,29319845686868234897358860),(1326,139104663568468),(1329,262470492037476332793191841836),(1330,1859774),(1332,1585329197751574557),(1339,16643973207),(1347,3579060210201847570461),(1354,117658012614742),(1359,2105522),(1361,1819512527466643500),(1366,115465033918152339079282710),(1367,85838345315539249942134796),(1370,4686036011203080978492),(1375,117658348167263),(1380,2040024),(1384,16711852233),(1388,3137879),(1389,314473646385412919117069566022),(1390,3449161),(1391,257520848090887012944982867976),(1393,31435650401713008532832264),(1394,2040033),(1397,70617752574672206731010799249809571906),(1402,37783433390982036238073916),(1403,37783433390982036103757884),(1405,614064505584184886568753209375),(1419,8523382169133892935827),(1426,1585329197751697481),(1427,9445818463006959935664),(1432,1585329197751713809),(1441,1458335),(1452,2072825),(1458,87421375184920),(1464,38388006841633956014825492),(1471,61147003104704681136571173945312116802),(1474,117658012532766),(1476,13024261573393068515350),(1478,12544222866020157857817),(1482,972894623742074901),(1484,16711950549),(1500,127006345150639),(1503,8302007723402242588808),(1511,8855473099851636269140),(1512,1035945576267300947),(1513,8855401035659521876039),(1515,15235268774),(1517,69521204585161854402232454),(1520,38387896287281850679541840),(1534,8855121781692070961176),(1537,8855473066865884733464),(1538,4685981958111478079561),(1541,37783322710517593980764220),(1549,136349642825769),(1563,10536337424),(1564,1585335794821406800),(1567,15089828501747556081668),(1577,12027736547755672788998),(1582,108312969494662),(1585,38388007003775639711367199),(1586,1360019),(1590,68623971425745345577507974570825662468),(1603,34155991763780352061521928),(1604,38387896309796550080167998),(1607,8523368657784785150088),(1608,9150670547930928717944),(1609,977398225181523992),(1614,38388006981253792948256799),(1617,119688342092277903713206338),(1625,1040450275608510599),(1631,136349710483552),(1633,38387896309803697107091548),(1636,14093884498194169970782),(1642,1896081971496255592),(1644,38387896287281850679427103),(1645,12987016787982040137801),(1650,1585320401457192977),(1657,8892344072204908527752),(1662,16980582616),(1663,118761685328007),(1672,1728702),(1674,4686035998008270037021),(1675,4686035998005518393373),(1681,12618144968447303016470),(1683,118761685827750),(1684,15089778950056423038980),(1690,14093884491596093440062),(1691,34156213156237184021954608),(1692,136349710483484),(1701,118761685926095),(1706,118757524570133),(1709,9150485859658302169097),(1719,262470492037476332790507159556),(1733,77380144857966263972503728),(1739,2105510),(1749,2040049),(1751,1892524),(1754,15436030071),(1761,12618144951404268347417),(1765,12987079838376689066064),(1766,106390158108042179981795401),(1776,299617157098894247125865693201),(1782,14093884498193834369118),(1788,933444573054567718107344601165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2514247 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x792078c07f054d 0x4a406080f103fa 0x52c4288763029e 0x4462810305aa) (w 0x261c069857f139a 0x4c4e788a30236 0x306c009809d030e 0x160c3028656813b)) (q (w 0x129c24f80f30136 0x15fc131871f08be 0x26e009809d030e 0x83c2d2893d01c1) (w 0xacc07980330c02 0x26c0c382630e3e 0xce009809d0afe 0x1fc0708c5d19e5))) (q (q (w 0xe44079409b83ca 0x61c062809b04b2 0x15fc1318033095e 0x306c009809d0e3e) (w 0xce0bb88e28027 0x276009809b8142 0x352c437828b10d9 0x2c5c14640a188be)) (q (w 0xa2c2b684c70183 0x117c6598d4b093e 0x157c24681191926 0x324c52e81110142) (w 0x12340098119130e 0x28404e89748143 0x46464981d6813b 0x5dc00940a1891a)))) (q (q (q (w 0x10ac4e6814d11c6 0x3c646289a512ea 0x46464981110141 0x3c44e740a1891a) (w 0x79204ec9c7013a 0x117c00685ef042a 0x21425b898714ba 0x29944a985a681e3)) (q (w 0xa5c19c84a1024e 0x19a468882d708f2 0x26c469a886905fe 0x1544078869f062a) (w 0x12dc042817711c6 0x1fb44fa87ef0f96 0x3c434a80010af2 0x4c0bb88e30aa2))) (q (q (w 0x3c406c84cd139e 0x2744d289c7118a 0x91c02640f18026 0x4c25b818910fe) (w 0x133435886130b9e 0x271c4d889cf0026 0x3ac4d2809d01e2 0x273a026c013013a)) (q (w 0x13340bb88e3029a 0x273446289c70026 0x4a026c9a5009a 0x302026c04d0316) (w 0x324c659817f05da 0x27622f848d0232 0x28404dc09b130d 0x132050c01312ea))))) (q (q (q (q (w 0x26c00980a1013a 0x2aa04dc9750026 0xf6439582070046 0x2341d581ea813b) (w 0x6e40938987135a 0x1ac07089cf0686 0x5dc471804d04c6 0x4c04d84b7010a)) (q (w 0xb740e6895c80d7 0xa6a046c4b70222 0xc240ae83130456 0x28638a82530bfa) (w 0xdb4189867903b5 0x349c14d8299144e 0x28402640ab896e 0x24401940a18136))) (q (q (w 0x261c06c80a1139a 0x256c00089cf011a 0x13431888c51376 0x26c4009809b070a) (w 0x323a035c9a500d6 0x21bc2718c91046a 0xaea046c3db096e 0x12dc0c884ed0d02)) (q (w 0x26c035808d06e6 0x3a2035c013009a 0x1ac026801303c6 0xd1c4ae408d8136) (w 0x111c04683db097e 0x13404d84b700d6 0x4e00981810026 0x1364038a1d06cd)))) (q (q (q (w 0x12dc21c836d0559 0xd041278a6280d7 0x23634a87cb13c6 0x1fcc2a6854315d5) (w 0x33204dc0cd0676 0x2d6400940a18aa2 0x1a4c16a81b08183 0x3a40b988b681d3)) (q (w 0x10ac3648cd911ae 0x25fc4c289671312 0x22f410289b281d7 0x1e840468b7e81e3) (w 0x27d44128087077e 0x15342a1833b1002 0x34dc3f787ed0fe6 0x1a5459280cd08f6))) (q (q (w 0x173435886130856 0xe421580f1010f 0xe4000842b028a 0x8ec5c6408d8026) (w 0x150c2138a3d0046 0x212c39583d907ee 0x223c16a8cc301d2 0x22d430986b10d92)) (q (w 0x224c4b7896d12ee 0x4c01c8001011a 0x272416a809c811b 0x255c4db80371186) (w 0x12ac07580a3011a 0x23600080130072 0x198c22b82210141 0x5cc23a86e111ba)))))) (q (q (q (q (q (w 0x1fbc16687cb13c6 0x10ac34a8b2515ee 0xe44d986c901a6 0x4da043c0d3010e) (w 0x226c45282c10aa2 0x3ac2158145010e 0x2352043c0390956 0x184c35880a102e6)) (q (w 0x21c449896d01a6 0xe425580eb0d2a 0x1fbc169806c810f 0x1b634a8c3915ee) (w 0x28b416682d30411 0x23842a88c9d0142 0x134036842302e6 0x10d44e486b10d92))) (q (q (w 0x21c4d78957006e 0x40758695011a 0x30400984ab0072 0x212c33680b2809b) (w 0xb540a589f3108a 0x1ac4309869501a6 0xc0c3ea406d8b9a 0x15543e486c113ea)) (q (w 0x1d62043c0c70dba 0x2361b0810d00ae 0x234063855d010d 0x236c05c83410dca) (w 0x252405b86c902e6 0x34c4cf806d1176 0x21e2e686951042 0x21da04ec17311b5)))) (q (q (q (w 0x22ec043842f030a 0x26744d189a700da 0x22644cf896b12fa 0x12ac01c8001009a) (w 0x13606080130962 0x115c22c808d0241 0x11d447386630cda 0x1fb43e5880102e6)) (q (w 0x270c592847b0fde 0x232434a85cd01a6 0x262c4e8842b040a 0x26d44d489cb12f2) (w 0x4060804d114e 0x4c25884ab0072 0x1b614f8894809b 0x10ac2be809b08f5))) (q (q (w 0x51403686951446 0x226c35886130856 0x2ff2043c6db0072 0x184c2158d37030a) (w 0x1b45118087084a 0xe414f889b0956 0x7444018488810f 0xb54395824316e2)) (q (w 0x2d9435886130d2a 0x10ac1608551110e 0x6d42a9408d9136 0x23443d836100b2) (w 0x229416081c71946 0x226c30986b1010e 0x10ac0a2829f113a 0x1b434a80391446))))) (q (q (q (q (w 0xa7c44940598956 0xa7c450405980b2 0x166258821100b2 0x13402c829f114d) (w 0x4a000c0130002 0x4c09180011592 0xc1a000c013121e 0x36ac000404d8d62)) (q (w 0x70417040018026 0x356c08f40138b2e 0x26c460289a480b3 0x44cb843f0afe) (w 0xd8c2ab8ada80db 0x2ee41a282da810f 0xd5406b830b049a 0x37b2046c1c10b2e))) (q (q (w 0x11542ad8dc315b2 0xef403681ba8137 0x273c4e38001139a 0x26c460d801280db) (w 0x30142ad8a128167 0x44cb89750ab2 0x39c04d8a12816f 0x1b6c4518007130e)) (q (w 0x265c03680b3016e 0x1e4e389cf0002 0xa3a036c17d1349 0x182059c1c117ae) (w 0x273a05bc2630e2a 0x231416a850d149e 0x2dc4e6869302e6 0x44cb830d000e)))) (q (q (q (w 0x261a036c06d1836 0x106c6b740b9806a 0x15d4097812b07aa 0xb54286814f02a2) (w 0x15c02e804f139a 0x26ec4ad80cb023e 0x152c451810f000e 0x44cb806d11c6)) (q (w 0x14bc06e82e680af 0x17652e871505e6 0x47c2ba8b950725 0x25d443f8d5b085a) (w 0x15c0c288c48183 0x261c0608c1b130e 0x1f2c3d987ed0416 0x1f6c4ef875b0ec6))) (q (q (w 0xd740a087df0fae 0x152c451810f1362 0x25d44cb806d11c6 0x15e000856f09ae) (w 0x206c2a38ad904f9 0x47c3c187bb019e 0x21143a987ed0622 0x1b242c3835905ea)) (q (w 0x67c4e78a7700a6 0x26ec4ad82630382 0x228c08780070c62 0x25d403688e30a96) (w 0x10fc4e686930b5a 0x306c000899700ae 0x174041818e80a7 0x273400283bd0e2a))))))) (q (q (q (q (q (q (w 0xd40294057932e 0x34c3d5405d800e 0x15c349805d130e 0x15bc0878007120a) (w 0x1b4471854b1146 0x15e0298001132e 0x67c03f8c6511e9 0x1c13180570382)) (q (w 0x273a029cc1b00a6 0x1643a989df142a 0x61c0c688c50196 0x1b4471810f1362) (w 0x26944518001132e 0x22202bc97500a6 0x6340f0802d0e1e 0x98c02b81c1033e))) (q (q (w 0x306c02989a5000e 0x2e422a8020805b 0x265c2bf89cd0d92 0xb459385f10002) (w 0x61c46282630e3e 0x273c02989a5000e 0xd41de40079836 0xafc3f640218002)) (q (w 0x30142a489b10af6 0x271c21589cf14ee 0xb64ba8001132e 0x85a029c147139d) (w 0x254405685470036 0x72c17f817711c6 0x29dc2c68d23155a 0x271c4dd895b139e)))) (q (q (q (w 0x20944fa89df12ea 0x15ec4d887ed0fe6 0xd6401680531486 0x265c4e683bd000e) (w 0x271c4ba842b0002 0xce2a5803280af 0xc8c126831d107d 0xef4004805680b3)) (q (w 0xef202bc001139a 0xa12027c001009e 0xaf44f8819b01aa 0xd7439d89df18da) (w 0x339439e87f90fda 0x60443f88c5085a 0x1c4ad89750312 0x44cb85490c62))) (q (q (w 0x15c02789cf0042 0x279466d4021939a 0x34e4027c50d111e 0x5dc00340578a92) (w 0x2314125812c80bb 0x1b60008997139e 0x273a041cc0b0de5 0x44cb800700ae)) (q (w 0x34e202bc9c712ea 0x143404140898a1a 0x1a4c0038181118a 0x265c02e88e30a96) (w 0x26c2010c0210002 0x1fb417f82bf141e 0x62443f8ce5016e 0xcc4e78a77005a))))) (q (q (q (q (w 0x265c4ba8007139a 0x19943f7402d8002 0xce21585731462 0x238c4e78afb000d) (w 0x1b2016c02d00ba 0x17602e88e30302 0x2a7a036c007005a 0x1824041c49702e2)) (q (w 0x30144d88daf05e2 0x271c0008997139e 0xc1456f40ad92ea 0x2a8c397805f01aa) (w 0x238c089811512a2 0x27d4412810502ee 0x1fe43f687f30ec6 0x13dc2978cdb118a))) (q (q (w 0x26c46d78201015a 0x256c4e78a77180a 0x176c21589971376 0xef40298975138e) (w 0x844e680070002 0x2b8a010c05700da 0x36ba029c35d0baa 0x3e402989b1035a)) (q (w 0x10b467287ed13ea 0x1c540c4887f00ca 0x29dc4e6800514ba 0x224029c9cf0a92) (w 0x1c03689750042 0x167202bc001132e 0xac43a540658baa 0x116c27288150402)))) (q (q (q (w 0x26c412e86211b5e 0x108c14d81b300ca 0x3446e5836705fe 0x27d451c88111992) (w 0x15c3728845109e 0x152402986930d92 0x26ec4ad89cf14ee 0x44cb8975000e)) (q (w 0x8603680210c62 0x86010805d000d 0x34e202bc7ed1019 0x13dc056405d85aa) (w 0x27c5284065939a 0x35456f833d004a 0x5dc471832b00be 0x414101877703e2))) (q (q (w 0x27d43cb88251342 0x37343f687f313be 0x1c4dd895b00ca 0x10ac2a48a770042) (w 0x265c4e3802d0bb6 0x1744ba89cf0002 0x25d2012c021000e 0xb4012805d00a6)) (q (w 0x44cb8021000e 0x44e683bd0012 0x26010800700ba 0x32fa00cc0e50031) (w 0x3b2003c0070012 0x261a681a9177e 0x8dc4d98c0513a1 0x8601c89991392)))))) (q (q (q (q (q (w 0x230c45e854917c1 0x8436480e91172 0x1c01c800101fa 0x232460288b4804b) (w 0x21c2016c8c3117a 0x21e44418877180a 0x1a029c87510fa 0x1434643405d96b2)) (q (w 0x2324031835d0b9a 0x26d44e589791336 0x1740108025114e 0x9600380390002) (w 0x1eb414d88010a79 0xd742e686b3072e 0x2634031842f0c26 0x268c4b589a9133a))) (q (q (w 0x63c1868025066a 0x4003803900a6 0x22e40278968804b 0x290a027c9951336) (w 0x236a029c8e7021e 0x17e2ac855b02f6 0x26d44e5803312f1 0xb416a850d1a2a)) (q (w 0x1c01c8001009e 0x5ec55f402d8d26 0x940008021005a 0x2632010c05d000e) (w 0x25ac4d4899d00be 0x401280211346 0x1a010c0070072 0x48c01080259592)))) (q (q (q (w 0x2afc0294021800e 0x24c1038284805b 0x1d0c099800304de 0x122c534825b0ebe) (w 0x143416a869300ee 0x1f5415884e10aa2 0x28e4557814f1bda 0x213c39d876313ea)) (q (w 0x266c4478851108a 0x263c4c88945132a 0x266428682d50072 0xc84003800116b2) (w 0x2272001c001015e 0x48c45340338246 0x14e5688770809f 0x58202ec007000a))) (q (q (w 0x8202fc80113ea 0x34a202ec00300ba 0x109c12d8023040e 0x242c1ec872b0862) (w 0xb5434980d9150e 0x2b444c540238a1a 0x293c4b189c30046 0xdc16a850d0d26)) (q (w 0xc0108007070a 0x130467e400380ba 0x1446388b70047 0x2fc03788c880bb) (w 0x17401c88bd15a2 0x22e401080071186 0x25f2001c0030002 0x8e00280670046))))) (q (q (q (q (w 0x2b444be821f1351 0x263445d802305aa 0x40108003066a 0x2b940034003800e) (w 0x15bc2bf80668043 0x1765cc80068047 0x225a001c0210005 0x48c4504021815e)) (q (w 0x1965ac899880c7 0x43c0188b890649 0x5cc2a488dd00b2 0xbcc2978711136a) (w 0x25b44d982890856 0x1a6c0328039133a 0x30141e8855880b3 0x3f45f0406780ca))) (q (q (w 0x1c4437d81850d8e 0x25dc2a482f30a5e 0x1a6c032806712d6 0x25e40b9802c80cf) (w 0x19403389a9009e 0x4003800300b2 0x1c032800500a6 0x14c4b3402d8002)) (q (w 0x5cc46b810f141a 0x26240fd897d04e6 0x140018039005a 0xb6000800700ca) (w 0x1c016829f0511 0x16614f802c80a7 0xcd44498c05009d 0x194091805300b2)))) (q (q (q (w 0x1c5688001000e 0x1fb4598805480a7 0x173c2a484c9030a 0x25f405e803903f6) (w 0xc01680531312 0x40038065000a 0x2614297816c805b 0x14001802d1392)) (q (w 0xb6000800700ca 0xecc13b8681058d 0x14e260869b0692 0x183422e801f0e4d) (w 0x11456e89d30ed6 0xfc3f687f113be 0x17341ae8ae30af6 0x8c016401f8856))) (q (q (w 0x29943cd4023800e 0x1b6c296847d005b 0xd4c015803a807f 0x1fda015c0fb0352) (w 0x4d401f802b05ae 0x336446c8ac9061a 0x8c36d80030d92 0x1c01c898f0d36)) (q (w 0x25a44cd842b0002 0x44c68ad10002 0x4040f2402b800e 0x344085403b826a) (w 0x1fb44f189f50fb2 0x1a401882f50fde 0x1b243598693021e 0x5cc46e40318a92)))))))) (q (q (q (q (q (q (q (w 0x26744b6842b0062 0x1c01c894d1356 0xc6011802b0006 0x28e4598818510e1) (w 0x1524602810710ba 0x156c04e403f8c26 0xc401f896b0ab2 0x2b44011802b0006)) (q (w 0x5cc0014031800e 0x290a01fc001157e 0x7e401f89e1003e 0x25e4003802b0062) (w 0x1d40f2401f8062 0xdc4243402b80fe 0xac02983af17b6 0x130401c83490152))) (q (q (w 0x1b6c000801f007f 0x26a400380030046 0x5cc470401f8062 0x61407e40318a96) (w 0x6c01d40538e7a 0x14c0878c3f11c2 0xadc3648079076e 0x255c4db89730d6a)) (q (w 0xb4c02d401b8a12 0x3224661810f059a 0x1b2400d804315ea 0x1ad44db86931396) (w 0x2f4c0188039135e 0xe44d780230006 0x268c0008995000e 0x1c000803f003e)))) (q (q (q (w 0xa7c01186db0006 0x226c60288a68037 0x1c2628a0b0072 0x6c19a802108d6) (w 0x48c449401f8002 0x18c00f80248063 0x6e02e801b000e 0x408c84d10049)) (q (w 0x16cc09b401f8036 0x141422a8a310a96 0x8401882730512 0x1c000801f066a) (w 0x7e00d80230006 0x184c050817311b1 0xc4cd85050d62 0xe44c780230d26))) (q (q (w 0x400d897b01a6 0x96000898d000e 0x1f2c0c287ef0239 0xe4116897f0416) (w 0x152414e88688063 0x1b6c018898b0d92 0x1fbc2458c36807f 0x82c28282410f96)) (q (w 0x1c01886b5007e 0x8c00d86db0006 0x26c04e4031804a 0x25f44d48039133a) (w 0xc00380250062 0xa2012c01b0046 0x2b6c42b842706ca 0x41c06480db0582))))) (q (q (q (q (w 0x184c0a18549010e 0x13c28284550d92 0x6c13980330512 0xe1406f80010042) (w 0x9419a80070046 0x272a00fc01f0002 0x18c1ae80d30fa2 0xe44d78693006e)) (q (w 0x26140008995000e 0x8c36d89a30426 0xa000c01f0036 0x1c6d58001030e) (w 0xea44c183828003 0x6cc42a83a48007 0x2d0c02f829b0a7e 0x1e3098801061a))) (q (q (w 0x70c00dc2a30001 0x26200fc01b1136 0x1c443880d0016 0x225c30989f5113a) (w 0x209400f8c0500fa 0x20cc41e883b1472 0x229c0f6842b0d56 0x6c19b88a11132)) (q (w 0x41508001070a 0x860cb89b2803f 0x2662011c57f1311 0x4c44d40258afe) (w 0x1f6404540298036 0x1b243ea8df9110e 0x184c19480071bda 0x37c00f8897114e)))) (q (q (q (w 0x20d44f1889d1142 0x1ab435d883313ea 0x6c19b868f0052 0x4c200fc001070a) (w 0xe1419b868f0d5a 0xa445081390572 0x229c00f80010036 0x7e00082a10036)) (q (w 0x44ce803d131d 0x25f401e897a8053 0x1ec4cd40318002 0x5a2019c0011352) (w 0x210403040398382 0x226c01c8896807f 0x16aa01cc01f0036 0x67c14a80b306be))) (q (q (w 0x123413181c10096 0xe1400f801b1136 0x86c05840398072 0xbcc3de800b110a) (w 0x12c04a8325110e 0x20cc41e89f51472 0xca438a81ed1132 0x174444e80df114a)) (q (w 0x445380390d5a 0x10e00f801b04c6 0x2c63183030169 0x223c4428173110e) (w 0x6c453889d01be 0x20cc4fa883513c6 0x1a3c35d883d1472 0x401c86ad0ba2)))))) (q (q (q (q (q (w 0x443178d8a809f 0x89c27b85f1002a 0xbf455a80a5094e 0xccc19282d5112a) (w 0x22640c3871f110a 0x1aec41a89e3009e 0x1ab42e885ad0d1e 0x98c00088a70072)) (q (w 0x12c16b86db003e 0x6c44b80430036 0x229438a803e8023 0x6c13180110402) (w 0x33544254015803e 0xbc2d285f1014a 0x126c0f281a901c2 0x54169804b05ae))) (q (q (w 0x174400f868f04c6 0x445380390d5a 0x4600882010036 0x1dac02284bd079d) (w 0x29c01384cb0eea 0xae41ae889d01be 0x52441989df003a 0xe42e8868f0022)) (q (w 0x6c453801b0002 0x3fa008c0010542 0x944c640158aa2 0x8e011897c803f) (w 0x9617c836b03c9 0x2013c31f0bed 0x762017c0110326 0xaa01cc0110036)))) (q (q (q (w 0x6645a180e104f6 0xe444a80a30e56 0x4444988850a1a 0x22840b982630036) (w 0xfe00d802f1132 0x6c450801103b1 0x10c11e8af48087 0x1a3c01f88870aa2)) (q (w 0x445386c90db6 0xfe00d802f1132 0xfc16a81371109 0x17c404b40438036) (w 0x10c2a8804b0e6e 0x22141318039112a 0x226401f82c905aa 0x6c45088a7005e))) (q (q (w 0x440078000805f 0xbe00d802f114a 0x134c01cc2550081 0x9ec14d802b0372) (w 0x444498b430096 0x15fc004402b8036 0x18c407a807f095e 0x225c02582d7005e)) (q (w 0x26008801b1126 0x6cc3388501103d 0x16940bc82390be2 0x300c1a681a9068a) (w 0x22642a880171136 0xb5c07a807f0012 0x18c401588870096 0x444b88a7005e))))) (q (q (q (q (w 0x26008801b1126 0x148c4c1802503e5 0xffc352879b03d2 0x14425d85970692) (w 0x4004848d072a 0x5e008801b1126 0xec03f80fb01dd 0x61443086bd110e)) (q (w 0xae00282b8804b 0x440c98631002d 0xee401640178002 0xffc35281e90006) (w 0x64c31880170692 0x224c44c83950976 0x12c36d848d0022 0x400d80090056))) (q (q (w 0x225413f88a68007 0xc44e80df006a 0x6c00480111126 0x224c0468c02802f) (w 0x5c000801b0022 0x22143a38164805b 0xd2441a89e30096 0xac35280111126)) (q (w 0xc357868f0d76 0x4016801d112a 0x92017c01b0012 0x1a3c01583490db6) (w 0x225400b88a10006 0x24000802d003a 0xbc008801b1126 0x62c001c0010542)))) (q (q (q (w 0x30c18c899c8013 0xa008c0030012 0x9840704017811e 0x152c0b3401b8102) (w 0xc52581810312 0xae0c08002804b 0x1b92009c0170025 0x21143e48017832a)) (q (w 0x1f2c4f18016805b 0x5e28280010d1e 0x3da00cc019024d 0x60400080030036) (w 0xda4061846b034a 0x4001818b0026 0x274400980010f72 0xc039800100a2))) (q (q (w 0x223c012401b9336 0x20d441e89e31472 0x25b4000868f0d76 0x5dc00140258026) (w 0x345c0c08632805f 0x4c012802f11ba 0x26e2012c0010006 0x1e4401788d51a2e)) (q (w 0x960008003004a 0xdc00cc0c50031 0x60468a88bd0502 0x941c284c3010a) (w 0x1a3c0c580c30a92 0x6c000801306d2 0x21400c40258006 0x272425e89770986))))))) (q (q (q (q (q (q (w 0x152435d82811066 0x84013818b0186 0x1a3c0018051004a 0x6c000801306d2) (w 0x278c447815a8033 0x25a42e886bb106a 0x6c00083690d1e 0xc54a8013131e)) (q (w 0x355404840258032 0x236455f832d0a1a 0x2140c081771172 0x2a5401283850986) (w 0x6c001811901be 0x4c00c898f1322 0x33940c488748037 0x20f451c802f157e))) (q (q (w 0x25a42e8801f0d76 0x4c4c783690d1e 0xc000801b0032 0x262a00cc00300e6) (w 0xaac016401b827e 0x9e16a872a804b 0x6040cc88c11192 0x272c05d826301c2)) (q (w 0x1409c80c3010a 0x2f41d389b50036 0x4c00c86b71316 0x12f200dc0030002) (w 0x205c13e402d8ba2 0x11c1c58c530c6e 0x27646e5810703de 0x5c3eb87ef10ae)))) (q (q (q (w 0x8b410e8549003a 0xda4008897f17a2 0x1b6c00c80010026 0x26b200bc01b0d92) (w 0x21414381b90082 0xdc131801912ce 0x1e4434785490502 0x5c00d80010006)) (q (w 0x742828024806b 0x1a3c2a4803508aa 0x5c00d86c90002 0x5c0c580c2802f) (w 0xb441940178006 0xa0400785d10292 0x8400280230a92 0x1a3c00d8017045e))) (q (q (w 0x1600080130032 0x174401581831171 0x4c4c7897b12d2 0x5e0008019000a) (w 0x30c4cd80e31709 0x9a00dc0010006 0x6640c088b901b2 0x172c4ca826301c2)) (q (w 0x45c00b80850036 0x25ec0008003035e 0x4c002898f0032 0x6246728054802f) (w 0x6e0008003001e 0x1240db876f04b5 0x140400a80990d9e 0x184c59888690392))))) (q (q (q (q (w 0x236455f800b0036 0x27d451c8825005e 0x20cc41e883b1002 0x46406f868f0d76) (w 0x26444cd83690006 0x7c1178013131e 0x400b8019000a 0x17442e5800e8017)) (q (w 0x263c00b822f0016 0x4c0008019000a 0x2e5258002800b 0x7aa007c18b134d) (w 0x254c4d682970636 0xa1c07084ed0372 0x49c0bb826300d6 0x13402b4015810a))) (q (q (w 0x2aa00bc8bd10c6 0x1ef404140199b2e 0x17c427b80190372 0x207c4c486390af2) (w 0x13419684310fda 0x8944bf8873179e 0x6246da8551002e 0x104c00a803702ee)) (q (w 0xac1a18085024e 0xc00980050002 0x141c6f04017870a 0x5c00588d710ca) (w 0x49c2098015006e 0x2141a1818902ee 0x4c6da868f070a 0x1401580030002)))) (q (q (q (w 0x36006855e8017 0x40058017807a 0x2e00280130006 0x3a00ac0c50029) (w 0xc6c16f81250306 0xac45d8119059e 0x44d180150596 0x3e00280030026)) (q (w 0x33fc038823303cd 0xc1c4d18015001e 0x2c00886bb1066 0x40098db50d1e) (w 0x272a005c0050006 0x541a888831bc2 0x36d434783430312 0x26a401580030026))) (q (q (w 0x400280090016 0x2400589a9002e 0x400280130006 0x4c0d380028017) (w 0x3e3188001000a 0x3c4d381831381 0x12cc25b8031007a 0x2c2468003095a)) (q (w 0x2592007c001000a 0x10bc31c8b7f0a22 0x3640c1818910ee 0x46406f802b1176) (w 0x20d43e5803112d6 0x1574309883b104a 0x1c46d805f0aaa 0xa4019800f1346)))))) (q (q (w 0x1a3c35d8833091a 0x12dc01e80131b6a 0x2c2598001095a 0x26b2003c003000a) (w 0x2140e781b90072 0x12b4006400b8006 0xa401e832e801b 0xc000800b001a)) (q (w 0x1c002848d0026 0x5ac00082a10012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h75 h80 h81 h91 h96 h114 h116 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u37 Z1971 37),(R u114 Z2792 114)⟩,⟨⟨Z184,Z3916,Z184,Z184⟩,Z1294,Z2164,(R u121 Z2942 121)⟩,⟨⟨Z506,Z4011,Z506,Z506⟩,Z1569,Z2336,Z3210⟩,⟨⟨(R u96 (R u80 Z815 80) 96),Z4118,(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,Z1814,(R u80 Z2468 80),Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1133 21),Z2020,Z2829⟩,⟨⟨Z309,Z3936,Z309,Z309⟩,(R u28 Z1409 28),(R (R Z2220 u75 75) u123 123),(R u121 Z2978 121)⟩,⟨⟨(R u80 Z602 80),(R Z4033 u127 127),(R u80 Z602 80),(R u80 Z602 80)⟩,(R u96 (R u80 Z1648 80) 96),Z2365,(R Z3311 u127 127)⟩,⟨⟨Z921,Z4136,Z921,Z921⟩,Z1851,(R (R u114 Z2588 114) u116 116),Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1194,Z2049,(R Z2885 u64 64)⟩,⟨⟨(R Z455 u75 75),Z3956,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1488 85),Z2263,(R (R Z3101 u92 92) u123 123)⟩,⟨⟨(R Z668 u69 69),Z4081,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1735 u50 50),Z2383,Z3372⟩,⟨⟨(R u91 Z971 91),Z4159,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1894 101),(R (R Z2641 u116 116) u123 123),Z3670⟩⟩,⟨⟨⟨Z158,Z3895,Z158,Z158⟩,(R u96 Z1225 96),(R u121 Z2096 121),(R u57 Z2919 57)⟩,⟨⟨Z486,Z3977,Z486,Z486⟩,(R u96 Z1530 96),(R u37 Z2291 37),(R Z3179 u64 64)⟩,⟨⟨Z741,Z4100,Z741,Z741⟩,Z1775,Z2408,Z3452⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1933 101),(R u37 (R u21 Z2710 21) 37),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3791,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R u114 Z2797 114)⟩,⟨⟨Z189,Z3920,Z189,Z189⟩,(R Z1335 u92 92),Z2168,Z2946⟩,⟨⟨Z513,Z4020,Z513,Z513⟩,(R u96 Z1582 96),Z2343,(R Z3235 u64 64)⟩,⟨⟨(R u96 (R u80 Z820 80) 96),Z4122,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,Z1822,(R u80 Z2474 80),Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),Z2026,Z2851⟩,⟨⟨Z353,Z3940,Z353,Z353⟩,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2251,(R u121 Z2982 121)⟩,⟨⟨Z618,Z4039,Z618,Z618⟩,(R u37 (R u1 Z1666 1) 37),Z2369,Z3321⟩,⟨⟨(R u114 Z925 114),(R Z4140 u127 127),(R u114 Z925 114),(R u114 Z925 114)⟩,(R Z1865 u116 116),(R u114 Z2592 114),Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1203 u32 32),Z2055,Z2900⟩,⟨⟨Z469,(R Z3960 u127 127),Z469,Z469⟩,Z1500,Z2267,(R u57 Z3106 57)⟩,⟨⟨Z681,Z4085,Z681,Z681⟩,(R u114 Z1752 114),Z2388,Z3399⟩,⟨⟨Z981,Z4163,Z981,Z981⟩,(R u101 Z1901 101),(R Z2646 u123 123),Z3707⟩⟩,⟨⟨⟨Z164,Z3900,Z164,Z164⟩,Z1231,(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨Z492,Z3981,Z492,Z492⟩,(R u96 Z1537 96),(R u101 Z2307 101),Z3183⟩,⟨⟨(R Z748 u16 16),Z4104,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1788,Z2421,Z3491⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1938 101),(R u101 (R u85 Z2736 85) 101),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2806⟩,⟨⟨Z262,Z3927,Z262,Z262⟩,(R Z1340 u92 92),(R Z2192 u44 44),(R u57 Z2952 57)⟩,⟨⟨Z521,Z4024,Z521,Z521⟩,(R u91 Z1596 91),Z2347,(R u96 Z3303 96)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4127,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1839 u44 44),Z2482,Z3583⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),Z2031,Z2859⟩,⟨⟨(R Z378 u16 16),Z3947,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u21 Z1461 21),Z2255,(R u57 Z3010 57)⟩,⟨⟨(R Z643 u5 5),Z4044,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2375,Z3327⟩,⟨⟨(R Z930 u81 81),Z4151,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1869 u116 116),Z2606,Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1216 96),Z2061,(R Z2908 u116 116)⟩,⟨⟨Z474,Z3967,Z474,Z474⟩,Z1517,Z2271,(R u57 Z3118 57)⟩,⟨⟨(R Z697 u16 16),Z4092,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u114 Z1757 114),Z2392,Z3430⟩,⟨⟨(R u28 Z991 28),(R Z4167 u127 127),(R u28 Z991 28),(R u28 Z991 28)⟩,(R u37 Z1907 37),Z2655,Z3713⟩⟩,⟨⟨⟨Z175,Z3906,Z175,Z175⟩,(R Z1256 u27 27),(R Z2138 u44 44),(R u57 Z2929 57)⟩,⟨⟨Z498,Z3993,Z498,Z498⟩,(R u96 Z1541 96),(R u101 Z2317 101),Z3199⟩,⟨⟨(R u80 Z804 80),Z4109,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1798,Z2437,Z3515⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1957,Z2753,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3823,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1128,Z2011,Z2814⟩,⟨⟨(R Z294 u69 69),Z3931,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2198,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z565,Z4029,Z565,Z565⟩,(R u96 Z1641 96),Z2356,Z3307⟩,⟨⟨Z883,Z4131,Z883,Z883⟩,(R Z1844 u44 44),(R u114 Z2573 114),Z3598⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2043,(R Z2880 u64 64)⟩,⟨⟨Z429,Z3951,Z429,Z429⟩,(R u85 Z1475 85),Z2259,(R u28 Z3061 28)⟩,⟨⟨Z651,Z4048,Z651,Z651⟩,Z1712,Z2379,Z3337⟩,⟨⟨(R u91 Z967 91),Z4155,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1889 101),Z2618,Z3663⟩⟩,⟨⟨⟨Z151,Z3883,Z151,Z151⟩,Z1221,(R u57 Z2074 57),(R u57 Z2914 57)⟩,⟨⟨Z478,Z3971,Z478,Z478⟩,(R Z1521 u32 32),Z2275,(R Z3155 u127 127)⟩,⟨⟨Z715,Z4096,Z715,Z715⟩,Z1770,Z2400,Z3436⟩,⟨Z1018,(R u37 Z1911 37),Z2665,Z3719⟩⟩,⟨⟨⟨Z179,Z3911,Z179,Z179⟩,(R u121 (R u91 Z1274 91) 121),Z2142,(R u121 Z2934 121)⟩,⟨⟨Z502,Z4003,Z502,Z502⟩,Z1545,Z2330,Z3206⟩,⟨⟨(R u80 Z810 80),(R Z4113 u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,Z1808,(R (R Z2459 u16 16) u64 64),Z3522⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R Z2776 u50 50),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1078 21),(R u37 Z1972 37),Z2794⟩,⟨⟨Z186,(R Z3917 u127 127),Z186,Z186⟩,(R u28 Z1300 28),Z2165,(R u121 Z2943 121)⟩,⟨⟨Z508,Z4013,Z508,Z508⟩,Z1573,Z2340,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z816 80),Z4119,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1817,(R u80 Z2470 80),Z3560⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1140 21),Z2022,Z2838⟩,⟨⟨(R Z323 u5 5),Z3937,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u28 Z1410 28),(R (R Z2221 u75 75) u123 123),(R u121 Z2979 121)⟩,⟨⟨(R u80 Z604 80),Z4036,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u96 (R u80 Z1652 80) 96),Z2366,Z3317⟩,⟨⟨(R u114 Z922 114),Z4137,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1853,(R (R u114 Z2589 114) u116 116),Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1195,Z2051,Z2887⟩,⟨⟨Z459,Z3957,Z459,Z459⟩,(R u85 Z1490 85),Z2264,(R (R (R Z3102 u92 92) u116 116) u123 123)⟩,⟨⟨(R Z669 u69 69),Z4082,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1749,Z2385,Z3380⟩,⟨⟨Z972,(R Z4160 u127 127),Z972,Z972⟩,(R u101 Z1895 101),(R (R Z2642 u116 116) u123 123),Z3680⟩⟩,⟨⟨⟨Z159,Z3896,Z159,Z159⟩,(R u96 Z1226 96),(R u121 Z2100 121),(R u57 Z2921 57)⟩,⟨⟨Z488,Z3978,Z488,Z488⟩,Z1532,(R u37 Z2296 37),(R Z3180 u64 64)⟩,⟨⟨Z743,(R Z4101 u127 127),Z743,Z743⟩,Z1782,Z2409,Z3458⟩,⟨(R Z1038 u116 116),(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37),Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R u114 Z2798 114)⟩,⟨⟨Z190,Z3922,Z190,Z190⟩,(R Z1336 u92 92),Z2169,(R u57 Z2947 57)⟩,⟨⟨Z516,Z4021,Z516,Z516⟩,(R u96 (R u91 Z1584 91) 96),Z2344,(R Z3236 u64 64)⟩,⟨⟨(R u96 (R u80 Z822 80) 96),(R Z4123 u127 127),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,Z1824,(R u80 Z2476 80),Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),Z2028,(R Z2853 u127 127)⟩,⟨⟨Z359,Z3941,Z359,Z359⟩,(R (R u28 (R Z1419 u27 27) 28) u32 32),Z2252,(R u57 Z3000 57)⟩,⟨⟨Z619,Z4040,Z619,Z619⟩,(R u37 (R u1 Z1672 1) 37),Z2372,Z3322⟩,⟨⟨(R u114 Z927 114),Z4148,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1866,(R (R u114 Z2593 114) u116 116),Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1204 u32 32),Z2056,Z2901⟩,⟨⟨Z471,Z3961,Z471,Z471⟩,Z1506,Z2268,(R u57 Z3111 57)⟩,⟨⟨(R Z692 u16 16),Z4086,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1753,Z2389,Z3410⟩,⟨⟨(R u91 Z982 91),(R Z4164 u127 127),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 (R Z1904 u69 69) 101),Z2652,Z3708⟩⟩,⟨⟨⟨Z172,Z3901,Z172,Z172⟩,Z1235,Z2117,(R u57 Z2925 57)⟩,⟨⟨Z495,Z3983,Z495,Z495⟩,(R u96 Z1538 96),(R u101 Z2310 101),(R Z3184 u64 64)⟩,⟨⟨(R Z749 u16 16),Z4105,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1791,Z2426,Z3500⟩,⟨(R u21 Z1045 21),(R u101 Z1939 101),(R u101 (R u85 Z2742 85) 101),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2811⟩,⟨⟨(R Z270 u5 5),Z3928,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1378 91),(R Z2193 u44 44),(R u57 Z2953 57)⟩,⟨⟨Z525,Z4025,Z525,Z525⟩,(R u96 (R u80 Z1635 80) 96),Z2348,Z3304⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4128,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1840 u44 44),Z2488,Z3586⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),Z2034,Z2860⟩,⟨⟨Z402,Z3948,Z402,Z402⟩,(R u21 Z1462 21),Z2256,(R u57 Z3011 57)⟩,⟨⟨(R Z644 u5 5),Z4045,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),Z2376,Z3328⟩,⟨⟨Z936,Z4152,Z936,Z936⟩,(R Z1870 u116 116),Z2613,Z3656⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,(R u96 Z1217 96),Z2064,Z2909⟩,⟨⟨Z475,Z3968,Z475,Z475⟩,Z1518,Z2272,(R u121 Z3137 121)⟩,⟨⟨(R u80 Z701 80),Z4093,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u114 Z1758 114),Z2394,Z3432⟩,⟨(R u28 Z997 28),(R u37 Z1908 37),Z2656,Z3715⟩⟩,⟨⟨⟨Z176,Z3907,Z176,Z176⟩,(R u121 (R u91 Z1265 91) 121),(R Z2139 u44 44),(R u121 Z2931 121)⟩,⟨⟨Z499,Z3995,Z499,Z499⟩,(R u96 Z1542 96),(R u101 Z2322 101),Z3200⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4110,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,Z1799,(R (R Z2456 u44 44) u64 64),Z3517⟩,⟨(R u85 Z1060 85),Z1958,Z2767,Z3761⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z1129,Z2016,Z2815⟩,⟨⟨(R Z295 u69 69),Z3933,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2201,(R u121 Z2975 121)⟩,⟨⟨(R u28 Z568 28),Z4030,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u96 (R u80 Z1642 80) 96),Z2358,(R u96 Z3308 96)⟩,⟨⟨Z897,(R Z4132 u127 127),Z897,Z897⟩,Z1846,(R u114 Z2574 114),Z3602⟩⟩,⟨⟨⟨Z87,Z3862,Z87,Z87⟩,Z1188,Z2045,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z440 65),Z3952,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1478 85),Z2260,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z656,(R Z4049 u127 127),Z656,Z656⟩,Z1723,Z2380,Z3339⟩,⟨⟨Z968,Z4156,Z968,Z968⟩,(R u101 Z1890 101),Z2619,Z3665⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,(R u96 Z1222 96),(R u57 Z2076 57),(R u57 Z2915 57)⟩,⟨⟨Z479,Z3972,Z479,Z479⟩,(R Z1524 u32 32),Z2276,Z3158⟩,⟨⟨Z724,Z4097,Z724,Z724⟩,Z1771,Z2401,Z3439⟩,⟨Z1021,(R u37 Z1913 37),Z2666,Z3721⟩⟩,⟨⟨⟨Z181,Z3913,Z181,Z181⟩,(R u121 (R u91 Z1277 91) 121),(R Z2143 u44 44),(R u121 Z2939 121)⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,Z1546,Z2332,Z3207⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z4114,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,Z1809,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3524⟩,⟨(R u85 Z1068 85),(R u37 Z1962 37),(R Z2778 u50 50),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1080 21),(R u37 Z1974 37),Z2795⟩,⟨⟨Z187,Z3918,Z187,Z187⟩,Z1313,Z2166,(R u121 Z2944 121)⟩,⟨⟨Z510,(R Z4015 u127 127),Z510,Z510⟩,(R (R Z1574 u27 27) u32 32),Z2341,(R Z3233 u64 64)⟩,⟨⟨(R u96 (R u80 Z817 80) 96),Z4120,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,Z1818,(R u80 Z2471 80),Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1142 21),Z2023,Z2839⟩,⟨⟨Z332,Z3938,Z332,Z332⟩,(R u28 Z1414 28),(R (R Z2222 u75 75) u123 123),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u80 Z609 80),Z4037,(R u80 Z609 80),(R u80 Z609 80)⟩,(R u96 (R Z1654 u92 92) 96),Z2367,Z3318⟩,⟨⟨Z923,Z4138,Z923,Z923⟩,Z1855,(R (R u114 Z2590 114) u116 116),Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1198,Z2053,Z2888⟩,⟨⟨Z462,Z3958,Z462,Z462⟩,(R u85 Z1493 85),Z2265,(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨Z671,Z4083,Z671,Z671⟩,(R u114 Z1750 114),Z2386,Z3388⟩,⟨⟨(R u91 Z979 91),(R Z4161 u127 127),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1896 101),(R (R Z2644 u116 116) u123 123),Z3684⟩⟩,⟨⟨⟨Z160,Z3897,Z160,Z160⟩,Z1227,(R u121 Z2102 121),(R u57 Z2922 57)⟩,⟨⟨Z489,Z3979,Z489,Z489⟩,Z1533,Z2299,(R Z3181 u64 64)⟩,⟨⟨(R Z746 u16 16),(R Z4102 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1785,Z2413,Z3463⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1936 101),(R u37 (R u21 Z2719 21) 37),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u101 Z1987 101),Z2799⟩,⟨⟨Z258,Z3923,Z258,Z258⟩,(R Z1337 u92 92),Z2170,(R u57 Z2949 57)⟩,⟨⟨Z517,Z4022,Z517,Z517⟩,(R u96 (R u91 Z1585 91) 96),Z2345,Z3301⟩,⟨⟨(R u96 (R u80 Z823 80) 96),Z4124,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,Z1825,(R u80 Z2480 80),Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z2029,(R Z2856 u127 127)⟩,⟨⟨(R Z374 u16 16),Z3943,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u21 Z1449 21),Z2253,(R u57 Z3001 57)⟩,⟨⟨Z621,Z4041,Z621,Z621⟩,(R u37 (R u1 Z1677 1) 37),Z2373,Z3323⟩,⟨⟨(R u114 Z928 114),Z4149,(R u114 Z928 114),(R u114 Z928 114)⟩,(R Z1867 u116 116),Z2594,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1213 96),Z2059,(R Z2906 u116 116)⟩,⟨⟨Z472,Z3963,Z472,Z472⟩,Z1507,Z2269,(R u57 Z3112 57)⟩,⟨⟨(R Z693 u16 16),Z4089,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u114 Z1754 114),Z2390,Z3412⟩,⟨⟨(R Z985 u81 81),Z4165,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1905,Z2653,Z3710⟩⟩,⟨⟨⟨Z173,Z3904,Z173,Z173⟩,(R u57 Z1242 57),Z2122,(R u57 Z2926 57)⟩,⟨⟨Z496,Z3989,Z496,Z496⟩,(R u96 Z1539 96),(R u101 Z2313 101),Z3187⟩,⟨⟨(R u80 Z760 80),Z4107,(R u80 Z760 80),(R u80 Z760 80)⟩,Z1796,(R Z2432 u127 127),Z3501⟩,⟨(R u21 Z1049 21),(R u101 Z1940 101),(R u101 (R u85 Z2745 85) 101),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z2812⟩,⟨⟨Z287,Z3929,Z287,Z287⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2194 u44 44),(R u57 Z2956 57)⟩,⟨⟨Z530,Z4027,Z530,Z530⟩,(R u96 Z1636 96),Z2353,(R u96 Z3305 96)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4129,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1842 u44 44),(R Z2511 u50 50),Z3587⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),Z2035,Z2862⟩,⟨⟨(R u1 Z408 1),Z3949,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1467 21),Z2257,(R u57 Z3013 57)⟩,⟨⟨Z645,Z4046,Z645,Z645⟩,(R u101 (R u65 Z1703 65) 101),Z2377,Z3331⟩,⟨⟨Z946,(R Z4153 u127 127),Z946,Z946⟩,(R u37 Z1873 37),Z2615,Z3658⟩⟩,⟨⟨⟨Z146,Z3881,Z146,Z146⟩,(R u96 Z1219 96),(R u57 Z2067 57),(R Z2910 u116 116)⟩,⟨⟨Z476,Z3969,Z476,Z476⟩,Z1519,Z2273,(R u121 Z3138 121)⟩,⟨⟨(R u80 Z710 80),Z4094,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1760,Z2398,Z3433⟩,⟨Z1012,(R u37 Z1909 37),Z2657,Z3716⟩⟩,⟨⟨⟨Z177,Z3908,Z177,Z177⟩,(R u121 Z1268 121),(R Z2140 u44 44),(R u121 Z2932 121)⟩,⟨⟨Z500,Z3997,Z500,Z500⟩,Z1543,Z2325,Z3204⟩,⟨⟨(R u80 Z808 80),Z4111,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1800,(R (R Z2457 u16 16) u44 44),Z3519⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z2768,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1130 21),Z2017,Z2823⟩,⟨⟨(R Z298 u69 69),Z3934,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z2217 u123 123),(R u121 Z2976 121)⟩,⟨⟨(R u28 Z579 28),Z4031,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u96 (R u80 Z1646 80) 96),Z2361,(R u96 Z3309 96)⟩,⟨⟨(R Z906 u50 50),Z4134,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1848,(R u114 Z2577 114),Z3608⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,Z1189,Z2047,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z441 65),Z3954,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1481 85),Z2261,(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z663,Z4079,Z663,Z663⟩,Z1725,Z2381,Z3341⟩,⟨⟨Z969,Z4157,Z969,Z969⟩,(R u101 Z1891 101),Z2636,Z3666⟩⟩,⟨⟨⟨Z156,Z3885,Z156,Z156⟩,(R u96 Z1223 96),(R u57 Z2080 57),(R u57 Z2916 57)⟩,⟨⟨Z480,Z3974,Z480,Z480⟩,(R u96 Z1527 96),(R u37 Z2278 37),Z3176⟩,⟨⟨Z738,Z4098,Z738,Z738⟩,Z1773,Z2402,Z3446⟩,⟨Z1027,(R u37 Z1915 37),Z2667,Z3722⟩⟩,⟨⟨⟨Z182,Z3914,Z182,Z182⟩,(R u121 Z1280 121),Z2154,(R u121 Z2940 121)⟩,⟨⟨Z504,Z4006,Z504,Z504⟩,Z1551,Z2333,Z3208⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4115,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,Z1811,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3525⟩,⟨(R u85 Z1073 85),(R u37 Z1969 37),(R u114 Z2790 114),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1082 21),Z1983,(R u114 Z2796 114)⟩,⟨⟨Z188,Z3919,Z188,Z188⟩,Z1331,Z2167,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z511,Z4017,Z511,Z511⟩,(R u96 (R u91 Z1580 91) 96),Z2342,(R Z3234 u64 64)⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4121,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,Z1819,Z2472,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),Z2025,Z2842⟩,⟨⟨(R Z352 u69 69),(R Z3939 u127 127),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2250,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4038,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1659,Z2368,Z3319⟩,⟨⟨(R u114 Z924 114),Z4139,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1857,(R (R u114 Z2591 114) u116 116),Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,Z2054,Z2899⟩,⟨⟨Z466,Z3959,Z466,Z466⟩,Z1496,Z2266,Z3105⟩,⟨⟨Z677,Z4084,Z677,Z677⟩,Z1751,Z2387,Z3390⟩,⟨⟨(R u91 Z980 91),Z4162,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1898 101),(R (R Z2645 u116 116) u123 123),Z3689⟩⟩,⟨⟨⟨Z161,Z3898,Z161,Z161⟩,(R u96 Z1228 96),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨Z491,(R Z3980 u127 127),Z491,Z491⟩,Z1536,(R u101 Z2304 101),(R Z3182 u64 64)⟩,⟨⟨(R Z747 u16 16),Z4103,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1787,Z2415,Z3467⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1937 101),(R u37 (R u21 Z2720 21) 37),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2803⟩,⟨⟨Z261,Z3926,Z261,Z261⟩,(R Z1338 u92 92),(R Z2191 u44 44),(R u57 Z2950 57)⟩,⟨⟨Z519,Z4023,Z519,Z519⟩,(R u96 Z1587 96),Z2346,Z3302⟩,⟨⟨(R u80 Z825 80),Z4126,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1830,(R u80 Z2481 80),Z3582⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z2030,(R Z2858 u127 127)⟩,⟨⟨(R Z377 u16 16),Z3944,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u21 Z1458 21),Z2254,(R u57 Z3002 57)⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,(R u37 (R u1 Z1678 1) 37),Z2374,Z3325⟩,⟨⟨(R u114 Z929 114),Z4150,(R u114 Z929 114),(R u114 Z929 114)⟩,(R Z1868 u116 116),Z2600,Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,Z2060,(R Z2907 u116 116)⟩,⟨⟨Z473,Z3964,Z473,Z473⟩,Z1510,Z2270,(R u57 Z3117 57)⟩,⟨⟨(R Z694 u16 16),Z4090,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u114 Z1755 114),Z2391,Z3417⟩,⟨⟨Z989,(R Z4166 u127 127),Z989,Z989⟩,(R u37 Z1906 37),Z2654,Z3712⟩⟩,⟨⟨⟨Z174,Z3905,Z174,Z174⟩,(R u57 Z1245 57),Z2135,(R u57 Z2928 57)⟩,⟨⟨Z497,Z3990,Z497,Z497⟩,(R u96 Z1540 96),(R u101 Z2316 101),Z3198⟩,⟨⟨(R Z776 u75 75),Z4108,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1797,Z2435,Z3506⟩,⟨(R u21 Z1053 21),(R u101 Z1941 101),(R u101 (R u85 Z2746 85) 101),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z2813⟩,⟨⟨Z290,Z3930,Z290,Z290⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R Z2195 u44 44),(R u121 Z2973 121)⟩,⟨⟨(R Z533 u27 27),Z4028,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u96 (R u80 Z1640 80) 96),Z2354,(R u96 Z3306 96)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4130,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1843 u44 44),(R u121 (R u114 Z2516 114) 121),Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),Z2042,Z2865⟩,⟨⟨(R u1 Z421 1),Z3950,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1470,Z2258,Z3052⟩,⟨⟨Z648,Z4047,Z648,Z648⟩,(R u101 (R u65 Z1704 65) 101),Z2378,Z3333⟩,⟨⟨(R Z957 u27 27),Z4154,(R Z957 u27 27),(R Z957 u27 27)⟩,(R u37 (R Z1888 u5 5) 37),Z2616,Z3661⟩⟩,⟨⟨⟨Z150,Z3882,Z150,Z150⟩,Z1220,(R u57 Z2070 57),(R Z2911 u116 116)⟩,⟨⟨Z477,Z3970,Z477,Z477⟩,Z1520,Z2274,(R u121 Z3150 121)⟩,⟨⟨(R u80 Z712 80),Z4095,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1765,Z2399,Z3434⟩,⟨Z1016,(R u37 Z1910 37),Z2664,Z3718⟩⟩,⟨⟨⟨Z178,Z3909,Z178,Z178⟩,(R u121 Z1271 121),(R Z2141 u44 44),(R u121 Z2933 121)⟩,⟨⟨Z501,Z3999,Z501,Z501⟩,Z1544,Z2329,Z3205⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z4112,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,Z1801,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3521⟩,⟨(R u85 Z1064 85),(R u37 Z1960 37),Z2769,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),Z2019,Z2824⟩,⟨⟨Z300,Z3935,Z300,Z300⟩,(R u28 Z1408 28),(R (R Z2219 u75 75) u123 123),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4032,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u96 Z1647 96),Z2362,(R u96 Z3310 96)⟩,⟨⟨Z920,Z4135,Z920,Z920⟩,Z1849,(R u114 Z2586 114),Z3611⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1192,Z2048,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z449 65),Z3955,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1482 85),Z2262,(R (R (R Z3100 u92 92) u116 116) u123 123)⟩,⟨⟨(R Z665 u69 69),Z4080,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1727,Z2382,Z3353⟩,⟨⟨(R u91 Z970 91),Z4158,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1892 101),Z2639,Z3668⟩⟩,⟨⟨⟨Z157,Z3886,Z157,Z157⟩,Z1224,(R u121 Z2093 121),(R u57 Z2917 57)⟩,⟨⟨Z481,Z3976,Z481,Z481⟩,(R u96 Z1529 96),(R u37 Z2285 37),Z3178⟩,⟨⟨Z740,Z4099,Z740,Z740⟩,Z1774,Z2404,Z3449⟩,⟨(R Z1036 u92 92),(R u101 Z1932 101),Z2700,Z3724⟩⟩,⟨⟨⟨Z183,Z3915,Z183,Z183⟩,Z1288,Z2156,(R u121 Z2941 121)⟩,⟨⟨Z505,Z4009,Z505,Z505⟩,Z1553,Z2335,Z3209⟩,⟨⟨(R u80 Z814 80),Z4117,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1813,(R u80 Z2465 80),Z3545⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1970 37),(R u114 Z2791 114),Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
