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
private def s2514247 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12617996332616565440534) (lf 3424633) (lf 9518817198302440767492)) (node (lf 17044376608787) (lf 15101321431) (lf 109962437656616) (lf 17044376608787)) (node (lf 1548349) (lf 16175194343) (lf 138553498501216) (lf 1548349)) (node (lf 1695939) (lf 141304224751857) (lf 1695939) (lf 1695939))) (node (node (lf 4764917767) (lf 136903762043033) (lf 116557896908816) (lf 4764917767)) (node (lf 1843345) (lf 193520556802128) (lf 876596) (lf 1843345)) (node (lf 1614019) (lf 1153054011731607728) (lf 1614019) (lf 1614019)) (node (lf 14832738445) (lf 3547567) (lf 14832738445) (lf 14832738445))) (node (node (lf 110511187370117) (lf 1810525) (lf 136349643374616) (lf 110511187370117)) (node (lf 126455515512966) (lf 13208400242012188368966) (lf 1925315) (lf 126455515512966)) (node (lf 47834058006599) (lf 8121147479) (lf 47834058006599) (lf 47834058006599)) (node (lf 62127843385361) (lf 3375433) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 83417800140907063963435012) (lf 139103053717661) (lf 92369580261406) (lf 83417800140907063963435012)) (node (lf 1958063) (lf 1958123) (lf 123159530176596) (lf 1958063)) (node (lf 8486466157489704943750) (lf 14020088509751603462204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 5839151123) (lf 3539287) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 13020217476) (lf 122060287959238) (lf 3187075) (lf 13020217476)) (node (lf 10478164998020038557708) (lf 14967070879) (lf 126455112319016) (lf 10478164998020038557708)) (node (lf 12684992669) (lf 16040714415) (lf 138553901154406) (lf 12684992669)) (node (lf 1925339) (lf 17249050849) (lf 1925339) (lf 1925339))) (node (node (lf 40133852209159) (lf 136903762026697) (lf 10200834072) (lf 40133852209159)) (node (lf 11611218085) (lf 17248821471) (lf 16912449588) (lf 11611218085)) (node (lf 46734143692805) (lf 1007735) (lf 46734143692805) (lf 46734143692805)) (node (lf 14966989007) (lf 3178773) (lf 14966989007) (lf 14966989007))) (node (node (lf 42333143965709) (lf 53332555767837) (lf 10469408796) (lf 42333143965709)) (node (lf 10994736881380318609442) (lf 62129454243913) (lf 16644595832) (lf 10994736881380318609442)) (node (lf 56629748359175) (lf 17181909208) (lf 56629748359175) (lf 56629748359175)) (node (lf 132505178595529) (lf 3162443) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 117108525670533) (lf 9298167940976811278492) (lf 126454441230366) (lf 117108525670533)) (node (lf 16174686383) (lf 13429788191944845393964) (lf 136353669906516) (lf 16174686383)) (node (lf 12101424440460528091144) (lf 1153060608667254972) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 12544200348022960848916) (lf 3440993) (lf 12544200348022960848916) (lf 12544200348022960848916)))) (node (node (node (lf 2483134469) (lf 14899929286) (lf 3506557) (lf 2483134469)) (node (lf 1302673) (lf 8265145767599913156766) (lf 138549740404776) (lf 1302673)) (node (lf 2105533) (lf 13577312605488510992464) (lf 16912449643) (lf 2105533)) (node (lf 7315529805) (lf 17248952545) (lf 7315529805) (lf 7315529805))) (node (node (lf 40134926016521) (lf 136904298930329) (lf 13087473688) (lf 40134926016521)) (node (lf 1433769) (lf 1933508) (lf 14228676692) (lf 1433769)) (node (lf 112713432342661) (lf 811091) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040845519) (lf 3522845) (lf 16040845519) (lf 16040845519))) (node (node (lf 1543675923) (lf 68725718556701) (lf 116558702215196) (lf 1543675923)) (node (lf 3020201997) (lf 57731273269289) (lf 117661166649416) (lf 3020201997)) (node (lf 127007486189767) (lf 17181909208) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506252353741) (lf 3375445) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 47830836371475) (lf 53332690034719) (lf 11274616867) (lf 47830836371475)) (node (lf 11879653521) (lf 139104396091597) (lf 15772336214) (lf 11879653521)) (node (lf 972891882211819716) (lf 1949918) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 121510599237829) (lf 3539297) (lf 121510599237829) (lf 121510599237829)))) (node (node (node (lf 13221568645) (lf 119311441764505) (lf 85771570872336) (lf 13221568645)) (node (lf 1286289) (lf 1585320401457348688) (lf 14227767348) (lf 1286289)) (node (lf 565315) (lf 132507192107185) (lf 565315) (lf 565315)) (node (lf 14832771277) (lf 3350935) (lf 14832771277) (lf 14832771277))) (node (node (lf 110511187370119) (lf 9150593986187708924056) (lf 123155503644696) (lf 110511187370119)) (node (lf 1892521) (lf 15839297700) (lf 15033983072) (lf 1892521)) (node (lf 14295867589) (lf 8389566549) (lf 14295867589) (lf 14295867589)) (node (lf 62128917192783) (lf 3522869) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 29139004497941) (lf 123709890928845) (lf 15771861020) (lf 29139004497941)) (node (lf 12684992653) (lf 893035) (lf 131954818023496) (lf 12684992653)) (node (lf 127007083520135) (lf 14020088513050675347548) (lf 127007083520135) (lf 127007083520135)) (node (lf 5839167571) (lf 3539285) (lf 5839167571) (lf 5839167571))) (node (node (lf 10268876937) (lf 52232909938719) (lf 16643981347) (lf 10268876937)) (node (lf 3557105689) (lf 9298240007368015970476) (lf 126458870415456) (lf 3557105689)) (node (lf 12175328519692063703106) (lf 2105597) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 120960574849172) (lf 3457393) (lf 120960574849172) (lf 120960574849172))))) (node (node (node (node (lf 1106053) (lf 12618104422856248672278) (lf 3449251) (lf 1106053)) (node (lf 50029859676187) (lf 15101321423) (lf 116559507521576) (lf 50029859676187)) (node (lf 68723570860085) (lf 16175194319) (lf 15772467302) (lf 68723570860085)) (node (lf 1794255) (lf 141304224751841) (lf 1794255) (lf 1794255))) (node (node (lf 1122439) (lf 123709622493385) (lf 136349106503696) (lf 1122439)) (node (lf 1008893188419813520) (lf 15101321437) (lf 1925172) (lf 1008893188419813520)) (node (lf 1630403) (lf 1153054011597390000) (lf 1630403) (lf 1630403)) (node (lf 15906480269) (lf 3178761) (lf 15906480269) (lf 15906480269))) (node (node (lf 110512261111941) (lf 68725987057755) (lf 138548666662936) (lf 110512261111941)) (node (lf 1384489) (lf 16040911047) (lf 16107044931) (lf 1384489)) (node (lf 56630151028807) (lf 7986798679) (lf 56630151028807) (lf 56630151028807)) (node (lf 62128917192721) (lf 3424585) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 86321931657349) (lf 139103053652125) (lf 10603626526) (lf 86321931657349)) (node (lf 16040452239) (lf 1941613) (lf 126458065109076) (lf 16040452239)) (node (lf 1646665) (lf 140754468831452) (lf 1646665) (lf 1646665)) (node (lf 1744981) (lf 3318163) (lf 1744981) (lf 1744981)))) (node (node (node (lf 1089541) (lf 14899937495) (lf 3391869) (lf 1089541)) (node (lf 1302559) (lf 14967038159) (lf 15771959336) (lf 1302559)) (node (lf 16980091053) (lf 8855513644349823500462) (lf 16108052592) (lf 16980091053)) (node (lf 1053962173398220994) (lf 141303956250849) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 40134925950983) (lf 119311307448473) (lf 92369177608216) (lf 40134925950983)) (node (lf 11342749829) (lf 15101305049) (lf 13422362691) (lf 11342749829)) (node (lf 11953832472922519257092) (lf 974931) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040730831) (lf 3375385) (lf 16040730831) (lf 16040730831))) (node (node (lf 9887797121270329483268) (lf 68725987057741) (lf 10469531676) (lf 9887797121270329483268)) (node (lf 1433773) (lf 62129454243881) (lf 16912449603) (lf 1433773)) (node (lf 56630687948871) (lf 2097401) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506252353743) (lf 3293515) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 85772108734596) (lf 9298167940976408625308) (lf 131951999451166) (lf 85772108734596)) (node (lf 11879686313) (lf 16980517101) (lf 138552693194836) (lf 11879686313)) (node (lf 12101532530700077023240) (lf 2097390) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 12544308438262509879316) (lf 3473761) (lf 12544308438262509879316) (lf 12544308438262509879316)))) (node (node (node (lf 4630683653) (lf 123709622509781) (lf 3539325) (lf 4630683653)) (node (lf 1843359) (lf 1843297) (lf 548916) (lf 1843359)) (node (lf 2105521) (lf 13577312605488242360368) (lf 136355548954736) (lf 2105521)) (node (lf 5436448781) (lf 3162371) (lf 5436448781) (lf 5436448781))) (node (node (lf 79791760605864921497911300) (lf 136903761928345) (lf 109961363914776) (lf 79791760605864921497911300)) (node (lf 11745435783) (lf 1933476) (lf 14362001475) (lf 11745435783)) (node (lf 14295834821) (lf 8389599349) (lf 14295834821) (lf 14295834821)) (node (lf 16040714383) (lf 3309867) (lf 16040714383) (lf 16040714383))) (node (node (lf 10109185061857406386195) (lf 123709890978005) (lf 117658213859356) (lf 10109185061857406386195)) (node (lf 15906250925) (lf 66528037642313) (lf 123158724870216) (lf 15906250925)) (node (lf 113812943986823) (lf 8389615707) (lf 113812943986823) (lf 113812943986823)) (node (lf 132505178579089) (lf 3391829) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 47830836371463) (lf 53332690001999) (lf 426019) (lf 47830836371463)) (node (lf 16174686377) (lf 16980484301) (lf 131955757547606) (lf 16174686377)) (node (lf 936859236700815496) (lf 17249050873) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 120960776315076) (lf 3359079) (lf 120960776315076) (lf 120960776315076)))) (node (node (node (lf 11074183301) (lf 136904298930391) (lf 92368640737296) (lf 11074183301)) (node (lf 1843357) (lf 193520556818524) (lf 14362001460) (lf 1843357)) (node (lf 581699) (lf 141303419347153) (lf 581699) (lf 581699)) (node (lf 15906513101) (lf 3416479) (lf 15906513101) (lf 15906513101))) (node (node (lf 110512261111943) (lf 6376104027) (lf 126454038577176) (lf 110512261111943)) (node (lf 15503532167) (lf 108203214782563847118798918) (lf 15435874371) (lf 15503532167)) (node (lf 117111747289221) (lf 8389566517) (lf 117111747289221) (lf 117111747289221)) (node (lf 62128917192781) (lf 3350935) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 46731190542357) (lf 139103322218709) (lf 131951865233436) (lf 46731190542357)) (node (lf 15906349229) (lf 909419) (lf 136352864600136) (lf 15906349229)) (node (lf 127008023044231) (lf 14020088513050675347516) (lf 127008023044231) (lf 127008023044231)) (node (lf 6107603027) (lf 3359063) (lf 6107603027) (lf 6107603027))) (node (node (lf 14563877013) (lf 123710025195735) (lf 11274715176) (lf 14563877013)) (node (lf 8120606761) (lf 1957999) (lf 15772418144) (lf 8120606761)) (node (lf 1695949) (lf 2105593) (lf 1695949) (lf 1695949)) (node (lf 990910679573102740) (lf 3482023) (lf 990910679573102740) (lf 990910679573102740))))) (node (node (node (node (lf 1597573) (lf 12618104419007622332438) (lf 3473785) (lf 1597573)) (node (lf 1286173) (lf 15101321375) (lf 117659019165736) (lf 1286173)) (node (lf 68723570810925) (lf 16175194287) (lf 131956831289446) (lf 68723570810925)) (node (lf 1925327) (lf 17249050873) (lf 1925327) (lf 1925327))) (node (node (lf 13355786375) (lf 136904298930389) (lf 85772107743256) (lf 13355786375)) (node (lf 1351717) (lf 15101321433) (lf 16107044916) (lf 1351717)) (node (lf 1613893) (lf 1007733) (lf 1613893) (lf 1613893)) (node (lf 8707854109071898083468) (lf 3326221) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 110512261177481) (lf 53332555767885) (lf 86871887822876) (lf 110512261177481)) (node (lf 11342749833) (lf 15973802182) (lf 16107724912) (lf 11342749833)) (node (lf 56630687899719) (lf 2039929) (lf 56630687899719) (lf 56630687899719)) (node (lf 101553901283135817486237712) (lf 3457353) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 117108525703317) (lf 8265136760400524181660) (lf 10603749406) (lf 117108525703317)) (node (lf 62125695639569) (lf 68727060930637) (lf 15772319828) (lf 62125695639569)) (node (lf 44535120453701) (lf 140754468831420) (lf 44535120453701) (lf 44535120453701)) (node (lf 51132995510293) (lf 3375457) (lf 51132995510293) (lf 51132995510293)))) (node (node (node (lf 872488965) (lf 14497276102) (lf 3416479) (lf 872488965)) (node (lf 1302685) (lf 14967038111) (lf 131952670539816) (lf 1302685)) (node (lf 16980091037) (lf 1974385) (lf 16643981419) (lf 16980091037)) (node (lf 5436448837) (lf 17249018097) (lf 5436448837) (lf 5436448837))) (node (node (lf 40133852209157) (lf 136903762026649) (lf 10200973336) (lf 40133852209157)) (node (lf 11611185285) (lf 17248821469) (lf 13423370312) (lf 11611185285)) (node (lf 117111747322053) (lf 1007715) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972615) (lf 3522841) (lf 14966972615) (lf 14966972615))) (node (node (lf 927837191354310790) (lf 68725987057693) (lf 13087506460) (lf 927837191354310790)) (node (lf 15704899756) (lf 66527500755017) (lf 16913031292) (lf 15704899756)) (node (lf 56630687883271) (lf 17181909208) (lf 56630687883271) (lf 56630687883271)) (node (lf 123709085556937) (lf 3342667) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 116558702747780) (lf 1826911) (lf 136350046027806) (lf 116558702747780)) (node (lf 132503030833321) (lf 16175177933) (lf 123159664394326) (lf 132503030833321)) (node (lf 12101532530700077006856) (lf 2097374) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 12544308434414017740820) (lf 3490145) (lf 12544308434414017740820) (lf 12544308434414017740820)))) (node (node (node (lf 10000343173) (lf 119311441764553) (lf 3383707) (lf 10000343173)) (node (lf 10537345169) (lf 53332690051153) (lf 1597492) (lf 10537345169)) (node (lf 17181409456) (lf 13577312604388730732592) (lf 138554572243056) (lf 17181409456)) (node (lf 6241755205) (lf 3187075) (lf 6241755205) (lf 6241755205))) (node (node (lf 92918464454791) (lf 9150593986187843240136) (lf 116558433779736) (lf 92918464454791)) (node (lf 15503581353) (lf 15839297700) (lf 14362894422) (lf 15503581353)) (node (lf 117111478853765) (lf 8121131093) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712209) (lf 3424565) (lf 1712209) (lf 1712209))) (node (node (lf 1220629) (lf 139103053766869) (lf 123155772080156) (lf 1220629)) (node (lf 12684992677) (lf 66528037642281) (lf 126457259802696) (lf 12684992677)) (node (lf 127008023060679) (lf 8389615675) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506252353737) (lf 3473749) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 1253401) (lf 53332690001951) (lf 1597475) (lf 1253401)) (node (lf 16174686353) (lf 16980484269) (lf 136353804124246) (lf 16174686353)) (node (lf 972888033719779464) (lf 17249050865) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 120960776315028) (lf 3457383) (lf 120960776315028) (lf 120960776315028)))) (node (node (node (lf 13221666949) (lf 123709622509721) (lf 9664102416) (lf 13221666949)) (node (lf 1253521) (lf 1585320401457348688) (lf 15033172020) (lf 1253521)) (node (lf 680003) (lf 132507057660081) (lf 680003) (lf 680003)) (node (lf 15906480325) (lf 3449251) (lf 15906480325) (lf 15906480325))) (node (node (lf 92918464454789) (lf 6376087579) (lf 15771828248) (lf 92918464454789)) (node (lf 1892527) (lf 13208400242012188368994) (lf 15436636262) (lf 1892527)) (node (lf 13758931077) (lf 7852433461) (lf 13758931077) (lf 13758931077)) (node (lf 62128917192777) (lf 3547567) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 46732801155093) (lf 139103053717709) (lf 136349911810076) (lf 46732801155093)) (node (lf 15906218125) (lf 1007723) (lf 138551887888456) (lf 15906218125)) (node (lf 7896134315035445444742) (lf 14020088513050675216444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 5704933395) (lf 3408215) (lf 5704933395) (lf 5704933395))) (node (node (lf 14563877001) (lf 15101321435) (lf 11274838056) (lf 14563877001)) (node (lf 8120606745) (lf 62129856897103) (lf 131956428636256) (lf 8120606745)) (node (lf 1679555) (lf 2105585) (lf 1679555) (lf 1679555)) (node (lf 1761367) (lf 3375481) (lf 1761367) (lf 1761367))))) (node (node (node (node (lf 1597575) (lf 12618104422856248573974) (lf 3506553) (lf 1597575)) (node (lf 10478164998020038606868) (lf 14967070935) (lf 123156577386536) (lf 10478164998020038606868)) (node (lf 68723570810909) (lf 16040911023) (lf 136354877866086) (lf 68723570810909)) (node (lf 1794243) (lf 17249050865) (lf 1794243) (lf 1794243))) (node (node (lf 1630343) (lf 123709622493337) (lf 86871619387416) (lf 1630343)) (node (lf 95119098552453) (lf 15101321425) (lf 16643981364) (lf 95119098552453)) (node (lf 46734412161093) (lf 958547) (lf 46734412161093) (lf 46734412161093)) (node (lf 14027448519) (lf 3358995) (lf 14027448519) (lf 14027448519))) (node (node (lf 110512261243017) (lf 68725987057749) (lf 92369446043676) (lf 110512261243017)) (node (lf 96768365985928) (lf 66528037642343) (lf 16643981379) (lf 96768365985928)) (node (lf 47833655336967) (lf 1693419988264583272) (lf 47833655336967) (lf 47833655336967)) (node (lf 123709085573321) (lf 3490121) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 117108257235077) (lf 9298167940976811344028) (lf 116558836432926) (lf 117108257235077)) (node (lf 11879702697) (lf 68727060930605) (lf 131955623329876) (lf 11879702697)) (node (lf 12101532530700077023300) (lf 140754468700348) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 12544308438262509879364) (lf 3408225) (lf 12544308438262509879364) (lf 12544308438262509879364)))) (node (node (node (lf 2483101701) (lf 122060287959238) (lf 3441021) (lf 2483101701)) (node (lf 1302681) (lf 14966972575) (lf 136350717116456) (lf 1302681)) (node (lf 138551150084252) (lf 62129856946257) (lf 16644923512) (lf 138551150084252)) (node (lf 6241787981) (lf 17249018081) (lf 6241787981) (lf 6241787981))) (node (node (lf 40133852274697) (lf 123709622395033) (lf 10201096216) (lf 40133852274697)) (node (lf 94569275629700) (lf 15906414757) (lf 14227767363) (lf 94569275629700)) (node (lf 13758963909) (lf 1007699) (lf 13758963909) (lf 13758963909)) (node (lf 16040714439) (lf 3440925) (lf 16040714439) (lf 16040714439))) (node (node (lf 7674638247921714299016) (lf 68725718556749) (lf 109961632350236) (lf 7674638247921714299016)) (node (lf 7315267629) (lf 66527500754985) (lf 116561655005256) (lf 7315267629)) (node (lf 118211393167559) (lf 2040024) (lf 118211393167559) (lf 118211393167559)) (node (lf 132505178579145) (lf 3178833) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 47830836387863) (lf 53332690034775) (lf 138549069316126) (lf 47830836387863)) (node (lf 16174686381) (lf 16175177901) (lf 126458199326806) (lf 16174686381)) (node (lf 114912455614601) (lf 17181819102) (lf 114912455614601) (lf 114912455614601)) (node (lf 12544308438262509764628) (lf 3514795) (lf 12544308438262509764628) (lf 12544308438262509764628)))) (node (node (node (lf 11074084997) (lf 136903762043093) (lf 83572547584016) (lf 11074084997)) (node (lf 1286297) (lf 1585320401457348688) (lf 13422362676) (lf 1286297)) (node (lf 1597507) (lf 141303419363565) (lf 138555109113976) (lf 1597507)) (node (lf 7315497029) (lf 3326211) (lf 7315497029) (lf 7315497029))) (node (node (lf 92919001325703) (lf 9150593986187843141784) (lf 117657945423896) (lf 92919001325703)) (node (lf 1384583) (lf 1605796) (lf 15033172035) (lf 1384583)) (node (lf 13490495621) (lf 8121131061) (lf 13490495621) (lf 13490495621)) (node (lf 53331750412361) (lf 3506485) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 29139004465171) (lf 121510733455517) (lf 126454307012636) (lf 29139004465171)) (node (lf 15906218149) (lf 66527500509225) (lf 15772221512) (lf 15906218149)) (node (lf 118210990497927) (lf 2072701) (lf 118210990497927) (lf 118210990497927)) (node (lf 132505178546321) (lf 3490133) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 1261021641035644936) (lf 53332689936415) (lf 1925155) (lf 1261021641035644936)) (node (lf 11363716799950764670996) (lf 15906480301) (lf 138552827412566) (lf 11363716799950764670996)) (node (lf 972891882211803272) (lf 17249050849) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 118761551593620) (lf 3309933) (lf 118761551593620) (lf 118761551593620)))) (node (node (node (lf 7231862348606289805445) (lf 119311441666201) (lf 9664225296) (lf 7231862348606289805445)) (node (lf 1843353) (lf 193520556818512) (lf 15435874356) (lf 1843353)) (node (lf 811075) (lf 1153054011731837104) (lf 811075) (lf 811075)) (node (lf 15906611405) (lf 3514795) (lf 15906611405) (lf 15906611405))) (node (node (lf 92919001325701) (lf 14967087323) (lf 131951596797976) (lf 92919001325701)) (node (lf 1892487) (lf 13208400238713586335814) (lf 1925187) (lf 1892487)) (node (lf 14295801989) (lf 8121147495) (lf 14295801989) (lf 14295801989)) (node (lf 53331750363153) (lf 3178821) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 46732801187861) (lf 121510330736797) (lf 138548935098396) (lf 46732801187861)) (node (lf 16040468655) (lf 1941739) (lf 117661971955796) (lf 16040468655)) (node (lf 8486430125394151096454) (lf 14020088513050138345532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6107619411) (lf 3473751) (lf 6107619411) (lf 6107619411))) (node (node (lf 118757524668552) (lf 123710025162959) (lf 13087604776) (lf 118757524668552)) (node (lf 8120508441) (lf 62129856897071) (lf 136354475212896) (lf 8120508441)) (node (lf 1794253) (lf 2105569) (lf 1794253) (lf 1794253)) (node (lf 12618104422856248672326) (lf 3408249) (lf 12618104422856248672326) (lf 12618104422856248672326))))))
set_option maxRecDepth 65536 in
private def p2514247 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80a28cc14503fd 0xcbc0f3451b83b2 0xcac100451d86b2 0x81e13a8201840e) (w 0xf6a28fc28b0411 0x10342054521882a 0xd64292c3e70a47 0xbac1b145278536)) (q (w 0x14ae0ec81ea8a53 0xd9a103c06f040d 0x10541e8452d86f2 0x24c236452f87b6) (w 0xed420183ae8a63 0x14ce20a83e4875f 0x14d61bd83790a2d 0xf4a29bc30106d5))) (q (q (w 0x10361f383d3881a 0xf6a29cc2eb0561 0x14ce14c83db8a66 0xebe04483af01ed) (w 0x8321f6c3ef07d9 0x103414c453b82aa 0xd9a29ec33503de 0x25c222453f86ee)) (q (w 0x150e07580cc8a83 0x5e41d983e30795 0x55c00440c98192 0x1516182831e8767) (w 0x7a60f4832703dd 0xa82264c4c90011 0xf5a0f7c1ef081a 0xdcc1a5454787de)))) (q (q (q (w 0x152604f849c86e7 0x13b21d9c1230765 0xaa41b3454b813e 0x153620184008553) (w 0xfca2a7c3d307fd 0x153c1a343f3882a 0x154e07680c68aa3 0x7da2aac403081d)) (q (w 0xca41ae45578266 0x156e09982b68ab3 0xfa41e1c4030785 0xa7c2aec16b0807) (w 0xadc06b82f88abf 0x35c06345618562 0xd722b1c2f901a6 0xd721cdc39b0816))) (q (q (w 0x1596150840b8a4a 0xac22b3c13f0ac1 0xe641cb456985e6 0xe541df812a872f) (w 0x7aa095c1790792 0xe6619e824900be 0xa821dfc37b0695 0x103414d456b8a4a)) (q (w 0x15be0de82a08adb 0xf1a205c40b0535 0xe841d643c787de 0x16e02d8448875b) (w 0xfbe1ae832f03d5 0xe741cf840f07ae 0xe7619c83b5076e 0x3320cbc19706b1))))) (q (q (q (q (w 0x2d4066439f817a 0xe861d083b8816b 0x59a1dac4030541 0xcbc1ae43b7837a) (w 0xf5e1fd83f88773 0xe041a543eb87d6 0xf161fd83c48703 0xaca02dc05d00b5)) (q (w 0xe4c00043f985ea 0x9240f54393872a 0x100e124829a872b 0xa7a207c13f056d) (w 0x7ca2b8c20107b6 0x8841a745738266 0x15de116834e8aeb 0x102a1cec39d01ed))) (q (q (w 0xd2a2bcc33b020e 0xcc415d457b871e 0x86c1a6457d840a 0x7060e0816a8aff) (w 0xd322c0c25103d5 0xe3c2bf4225844a 0x160e140836c8aff 0x146e28d852f03d5)) (q (w 0x161607f80f9094d 0x1612084c1090199 0xcc415f45878af6 0x162e04d84248b13) (w 0xd221fac3fb07e9 0x7ea1a4c38f0462 0x1554200438f8482 0xff21fdc34706ba)))) (q (q (q (w 0xd1c10084018a42 0x10041014555828a 0x163e0ec858d868e 0x82a155c2ab0415) (w 0xdfc2c145918426 0x110407d842c8b27 0x7aa2bdc57b0b0e 0xd922a7c3470a9e)) (q (w 0x15442c0458785d6 0x100620083468b2b 0x163e19a83410b1d 0xb02000c3970001) (w 0x10040ff4397828a 0xcd40ec85948803 0x165e140820a8b2b 0x15ea2cac3410b29))) (q (q (w 0x42c066457b813e 0xcf402f85808b33 0x32e065810e8b37 0x7da087c1d90a35) (w 0x3fc25340198032 0x3e4220451b885a 0x146e28d859d81f6 0xc2a0b0c12302c1)) (q (w 0x48c0af430b85c2 0x576091815c82bf 0xba217cc2df05f1 0xd0c28c42e985b2) (w 0x160619c85808a33 0x15e22b1c2df0ac5 0xd0c2aa4579849a 0x14e1d380528aab)))))) (q (q (q (q (q (w 0x5e21d3c3c902f1 0xf340bc43c98796 0x14e20a805282f3 0xe9a1d8c3bd0761) (w 0xf8c1e443a78812 0xe961dd83a4877b 0x221ddc4c10011 0x48400441818302)) (q (w 0xf2623a80088243 0x2208bc1170011 0x5f400441238246 0x61e0c3800882fb) (w 0x221e5c47f0011 0x12c400443cd895a 0x1026266800887c7 0x2220ac4c50011))) (q (q (w 0x12f40044475896a 0x10c6218800888ff 0x22256c4b90011 0x11340044495892a) (w 0x16002818a8013 0x1552003c0070315 0x1c264418b859a 0xf2a226c50f000a)) (q (w 0x51424f44b180ce 0x20402944b5892e 0x6e40dd817880a7 0xef41fb82e88373) (w 0xef6143844c85d3 0xfde1bc828d06d9 0x113225cc14f0a3d 0xd941b3819f04aa)))) (q (q (q (w 0x13061bc836c897b 0x79a16ec2dd06b1 0xd92262c11d0232 0xe9c1e744cd86f2) (w 0x55410441c5838a 0xf3e10a820a874f 0x145216ec2d905b9 0xb1228fc37906fa)) (q (w 0x6fc0b6455582aa 0xfd61fa840482db 0x6460c681910a39 0x13c4002800708e9) (w 0x167e0ab820c8a3b 0xdb22aec55d0541 0xdf41b545a186fa 0xe9e10a83a68b47))) (q (q (w 0xa6a2d2c1af06e1 0x3a406645a7848e 0x6fc21040ef81de 0x56e0ad820c8843) (w 0x16a628580070829 0xc5618a83eb0539 0x103614d840d03d5 0xd8a2d5c30506d5)) (q (w 0x5b2178c2f104ba 0x1314257416d805e 0x4640b384aa8b5b 0xa1c10445af8236) (w 0xdc417d82bc8413 0x148c1f9835d065a 0xcfc1a383ff07fa 0xcac19783fa8b63))))) (q (q (q (q (w 0xca42a6834687f7 0x16ce14d840b07d2 0x99a2dac1bd052d 0x101a0bfc26b02fe) (w 0x9ae14d826787da 0xa7a2dbc22906a1 0xe0c1a645b9837e 0x153e0ec854e869b)) (q (w 0xd1a154c2a30551 0x10442ac45bb859a 0xf4c1ff8547068e 0x16f618085a28ab3) (w 0xa72176c2ed0645 0x80a14ec35d0a4a 0x12121edc29b07b6 0x16fe13682750416))) (q (q (w 0xcdc12681070b65 0xd1c133829e8b83 0x45418c84cc8b87 0xc661b583050b32) (w 0x7dc052805501ed 0xb342408133056a 0xd8418082e30912 0xf9c1d0852306d6)) (q (w 0x41c14d85c107e2 0x16fc18c8491049a 0x5d207bc3370916 0x1e425883a1804e) (w 0x2ba1f8c13303ee 0x3dc22344b18216 0x3de0478461012e 0xfc61f882d30901)))) (q (q (q (w 0x122410682c306d5 0xd1c1a0833f090a 0xa7c1f4854d07e2 0x3dc24681c3066e) (w 0x118404e841b0b7e 0x121c2bb848f011e 0x99c1a340f7813e 0xfc61f885c08b8b)) (q (w 0x12441f8837d0919 0x118407b85bf06f2 0x123c04b808f088e 0x3de04f84870aee) (w 0x111c2cd832f0af1 0xcbc20543f1812e 0xf4c19e859b020e 0x15e6123829b07ce))) (q (q (w 0xa6c1f383d307e1 0x16fc23043f1848e 0x27c24383f1011e 0x13021f8c0f70906) (w 0xb0c06045bf84da 0xdaa2e3c02701c2 0x171e2e385c986f2 0xe640ec8485041a)) (q (w 0x111c20183e707a6 0x172e24385bf012e 0x12422e6c2d3068d 0x120c04f83f10b96) (w 0x6f42e140f781ee 0x27420d43f185a6 0x6e61d281b88837 0x82c1d2c1ad02bd))))))) (q (q (q (q (q (q (w 0x172e2e284028b87 0xf6a230c08f08c1 0x11ea2e7c40b065e 0x15ac1b040f781ee) (w 0x121c13a84608ad7 0xe62230c21f090a 0xa6c22383e707a6 0x7642438461012e)) (q (w 0x8ac241821f090a 0x25c223446188f6 0x120c23082490ba3 0x3dc04f84870456) (w 0x16fc1a083f088c3 0x123c242847b066e 0x8421f8c22d0432 0xd1a2e3c26d0b8e))) (q (q (w 0xf4c2a683990656 0x171c14b83e707d2 0xb4c19a823508f6 0x120c12481bd068a) (w 0xcae243848107e2 0xa5c2e3c26d06d9 0x11ec1cc83d307ce 0x8841c2848503b2)) (q (w 0x120c124832b091e 0x3dc04b844707e2 0x121c2308481037a 0xdec2e3432b813e) (w 0x166c1e983e7052e 0x121423d81d9049a 0x3dc11684830442 0x12442308481037a)))) (q (q (q (w 0xdee04f84870656 0xca41ae810708f5 0xfa4291854d068e 0xb4c150833307ce) (w 0x6f4126837b091e 0xcac24884610902 0xcae2e8809f090e 0xd2a1bdc1bf0835)) (q (w 0x12c41b443f1871a 0xac415981f1027e 0x14dc24441f185d6 0xfa42a68347059a) (w 0x7c42488333053e 0x8d41bd83f1091e 0xfc424784850682 0x1184240832b091a))) (q (q (w 0xdf404f848701ee 0x14620f8c32b091a 0x2b415942358b12 0xe7c05f82ef0796) (w 0xda624582cd0912 0x91c08a81010b65 0xc6424880ef06d2 0x120c19a848b06fa)) (q (w 0xfc424781f10432 0x1184240832b091a 0x3de04f848701ee 0x3dc0f8c26d0b41) (w 0xdaa07bc32b091a 0x9ac1a3431981c2 0xda60a282008657 0xefc24780fd08f5))))) (q (q (q (q (w 0x14b207bc0f70856 0x452130c10d04c2 0x88c2b940d381a6 0x14841f9857c86f7) (w 0x111e1e0816a8837 0xf6a230c1d50645 0x1206121826f03be 0xb942b7852506c1)) (q (w 0x740fa424b8496 0xce4262401d83e6 0x4d40fd4483848e 0xa0c1b7413580d2) (w 0x131600281168963 0x1fa292c0d7015d 0x9242d6457d808e 0x27c04b84b70896))) (q (q (w 0x4341b3459b895e 0xa3c1b745ad86f2 0x42c1b2428f8606 0x6b410645d385ea) (w 0x46c1db45d58416 0x14bc24143b78232 0x4cc15844838996 0x12fc00384c48a5f)) (q (w 0x37606e82f8898b 0xbe613d827f0989 0xd422ebc13302e1 0x72419043518716) (w 0xc8c0d5831e8717 0x53c0e485d68357 0x176610c820a8baf 0x176e01b803f022d)))) (q (q (q (w 0x79a2eec2750535 0x45a2a8c2470aa2 0xbe410545df8b3e 0x9b410542f9839a) (w 0x112c25782490a7a 0x1fc02a806300ce 0x5dc0da82f9096e 0x131c08c85df0082)) (q (w 0x25420f4063869e 0x59c20181bf0896 0xd1c20383c707da 0x25619a81190236) (w 0x12ec17cc0b908f9 0x82a29ec2cd05ae 0x13162ea84c5050e 0x97425b85c10995))) (q (q (w 0x7cc225826d04b2 0x7dc032820b0926 0x107c0df816684b3 0x7b41ea809d078a) (w 0x47408d807f00aa 0x12dc25783350232 0x14f426282590b2e 0x18c255834f098e)) (q (w 0x3ec2ed847c80c7 0x5c08b41678926 0x5e0318023056e 0x12cc13a808f08c9) (w 0x5dc2554023802e 0x107c14f81b5037e 0x14841f28167013a 0x46c25b802303fe)))))) (q (q (q (q (q (w 0x5c2598341023a 0xd3c2634017813e 0xed42d74017802e 0x18e07d84928047) (w 0xffc0b3c3d30b35 0x12fc1cf41ed868e 0x2a4031847c84b3 0xcfc25d8259056e)) (q (w 0xada1a7c3bf098e 0x35e158825901ae 0xff412cc3f3057d 0x46c2498337068e) (w 0xdc21dac2cd023e 0x7fc15d826d05f6 0xd1c1fe852107e6 0xcd408f811d0236))) (q (q (w 0xdc418b82b08577 0x46c0ff826d06da 0x59c1ee4317823a 0xaec16384c3062e) (w 0x8ac25984af066a 0x5c1da84ab043e 0x59e06b84bb069e 0xd2c164838d0985)) (q (w 0xe0424183168577 0xedc12c83c0862f 0x12bc15d83170986 0x8b425b84b30956) (w 0x131c11882210466 0xd3c06b84bb02ce 0x5e08f811b002e 0x7ca06bc3f5068d)))) (q (q (q (w 0xddc1b1411f84b6 0x6fc011416784b6 0x12dc225841f049a 0x12ac04f8097013a) (w 0x131c29e80170266 0x5c09984ab0aee 0x88604f84b68047 0x166406680d306c9)) (q (w 0x12fc2e4837901c2 0x252011c0230996 0xf1c0f385af052a 0xd1c1ff840707a6) (w 0x12bc19a8119023a 0x131c255853d0046 0x18c2634095877e 0x7b2031c2f9077e))) (q (q (w 0x8c2578335059e 0x8e1df84c7067e 0x5c09b80b7022d 0xefc263833f012a) (w 0x18c25d802308fa 0x39c2a140178442 0x6bc01281608047 0xe62031c17102ee)) (q (w 0x10c204ac2490ada 0x34e21e8005000e 0x45e16682d30a09 0x47628580050b51) (w 0x4f609e82f70571 0x38e07181b30615 0x14aa0d9c26d0405 0xc0c1c541ed848e))))) (q (q (q (q (w 0xfc05380c68443 0x2c401183c9019a 0x11c42148477016e 0x8c623980fb01fa) (w 0x8c611883bf08f1 0x7ca119c3050b31 0x924150425984aa 0xbde10f853a8577)) (q (w 0x10ba17cc337068d 0x68c06e4017802e 0x68e1bc85d281bb 0x5a181c2150ae5) (w 0x8542eb430581fa 0x14e02b8052862f 0x153a02bc2d905d1 0xccc2ac42d98682))) (q (q (w 0xc9e19383fa85d3 0x6421a7c3430835 0xccc2d941918672 0xe2e19985b08703) (w 0x64216cc33505b1 0xd0c2834191849e 0x99c150424f8682 0xea40304267868e)) (q (w 0x99a030c2310726 0x33c02b438d837e 0x80a02bc3110626 0xdb2067c06f04f2) (w 0x63c14d420386ee 0x8c41c9418f853e 0x6118800084f3 0x13d2064c2310191)))) (q (q (q (w 0x10da118c4410432 0x85e1188217045a 0xce01982790745 0x12b210dc21b0699) (w 0x8c627d8005000e 0x172213cc00102f1 0x146c07b42338466 0x18602880608627)) (q (w 0x9e21a6c0b10199 0x3ec2454127824e 0x135c16f852e86ef 0xe8e170836a8727) (w 0x3f425141138226 0xed62aa84d68753 0xdc21dbc57b01ed 0xf2617083c184da))) (q (q (w 0xe4a1ddc0670775 0x51411a43d5859a 0xfd6013820c846b 0x8d629083f30469) (w 0x5d2064c2ff0191 0x19413442ff808e 0xe3a032c1f303ee 0x140a1c7c055024a)) (q (w 0xea428743fb8172 0xe8a1d4c43d077e 0x140a1d1c4fb06fe 0x143c17082c70aaa) (w 0xb841b8441b877e 0xcb619682bc883f 0x61420f808f0521 0x7f414983a90312)))))))) (q (q (q (q (q (q (q (w 0x19c03f41898746 0x10a610f857c883f 0xea404b840308b1 0xddc25144038746) (w 0x143c19f83fa86ef 0xefc2878347077e 0xeee1dd83a8885f 0xdde1df83770a1d)) (q (w 0x10bc20383ed0805 0x143c1bb84a3066e 0x10a40af442f877e 0x83405b80b90776) (w 0x13941d48219030a 0xddc0c484f1085e 0x61604b83a882bf 0x100a0afc3c902bd))) (q (q (w 0xe641e983e70792 0xe8c0ec84590946 0x140a0c2c4f1030a 0xb8416782d7076a) (w 0x6260af83bf0a1e 0x106c285837d063d 0x57c08982df05c2 0x135c16683fa8227)) (q (w 0x6140c4848b0226 0x44e1df850f02be 0x44c27282d70725 0x6160af83bf0a1e) (w 0x140c0c280b90915 0x143c08984e507aa 0x182089c15f077e 0xa1410140218042)))) (q (q (q (w 0x57e07f80f680c3 0x118c25480610939 0x5060a0817880c3 0x11220c2c5ad0891) (w 0x9241898189812e 0xb642bd849d068a 0x8bc0ea817085bf 0xb8607d849c845f)) (q (w 0x127218fc3010589 0x14b21bbc0fb0af6 0xe4e08984430b32 0x91c12481850951) (w 0x3ec1bb81858482 0x7fc00980208747 0xff41e9852103ce 0xcd41a3858f07fe))) (q (q (w 0x8600b81d90682 0xd040f3c3350b95 0x3ec16f83a30042 0x12a2010c37702be) (w 0xe8e13682df8982 0x2ba1d4c0fb0042 0x44c06640af85ea 0xbd60898566819b)) (q (w 0x15821cfc113073d 0x44c08443b58226 0xeee08985988213 0x1a002c1130009) (w 0x44c07740078226 0x8e089802281df 0x8ca05ac1130169 0x44c1a642338226))))) (q (q (q (q (w 0x30c1ab83a88227 0xb7616e8510869b 0xfb40f2818d0541 0xd0419a8347080e) (w 0x8140b282a0831b 0x14840ec800100a2 0x4ac20383ed07fa 0xb740c681790026)) (q (w 0xd041a383ff0a46 0x9bc19a834d03ca 0x57c00b802104e6 0x27420e40518186) (w 0xac0b581bf085a 0x6340958051028e 0x101c29183c705ba 0x794009834707fe))) (q (q (w 0x5c07d8341066a 0x9bc139834d02be 0x1542009c0c30042 0x76400983a9066a) (w 0x4e1bb80c30682 0x5e04b809f08a9 0x4c170824705b1 0x1252009c0c3076e)) (q (w 0x4c1d44021800a 0x57c21540138186 0x26c24e402b8026 0x4ae02e805b00a3) (w 0x10920a3c08f08c5 0x10b4213805f011a 0x174046846282bf 0x57e13a815f00b6)))) (q (q (q (w 0x10e4216805f0b15 0x1c010416582be 0x57c09581648043 0x2a417782b28257) (w 0x4ae09582d882bf 0x9d40a3805f0a81 0x17c00b4147811e 0xb6409581470a92)) (q (w 0x51e04785408257 0x34a0b2c0a9018d 0x17c216416b85e6 0xb7a02dc05b084a) (w 0x5e6095826d048e 0x4ac128844900a2 0x63410184a8831b 0x5e61368179093a))) (q (q (w 0x5e40c6c0fd0871 0x115404b812b048e 0x796095824704a2 0xdc421f82fb00ad) (w 0x3f4221836d06ea 0xf5c182827304da 0xd0419a8347080a 0x4ac11d8295048a)) (q (w 0x7940bc818d02f2 0x4ac124814680af 0x140202bc05704ea 0x15e0f280570b7e) (w 0x15c2c580fd02f1 0x3f42608442828f 0x4ac136814704a2 0x27c02b412b82f2)))))) (q (q (q (q (q (w 0x17142d340578256 0xcaa095c341066a 0x6140a3c341066a 0x8c08a417980ae) (w 0x7960858112830b 0x110c101c379030a 0x5e4015812b01fa 0x8cc08a412b80ae)) (q (w 0x5e622f845b01e6 0xdb41b581b10521 0x91604b845e8477 0xa7c0bc81c30831) (w 0x9141bc8097013a 0xcd41a3840707da 0x92400985d10682 0x15c0958147048e))) (q (q (w 0x3b607681648257 0x4ac028805b05b1 0x10b40378060828f 0x163c028844904a2) (w 0x15240958057028e 0x66c0b940518256 0x51e0ea832080c3 0x596095818d00a1)) (q (w 0x4520bcc05f0b29 0x5e428083790216 0x121c08980eb002e 0x14409581650026) (w 0x10cc09881a48027 0x9f4151814501a6 0x36c06c82a70506 0x4541b684310876)))) (q (q (q (w 0x44c07580b70172 0x4c01580fd06fe 0xcd40ec840100a2 0x4c04f80570682) (w 0x5e09481268027 0x7a015c0fd0861 0x12a200fc2b501ba 0xefc253405186e6)) (q (w 0x36e123810e80af 0xf6a06ec0a907f1 0x8fc132410f84ea 0x5dc0d38160824f) (w 0x4dc15a412982ea 0xca4205412b8156 0x5e604f84fe82cb 0x11720d2c09b08b9))) (q (q (w 0x91604a81a7812e 0x9be0de85330a31 0x108a139c1c30541 0xa0e139846d0122) (w 0x52e0a6814b04f1 0x11b2148c3570a69 0x2f41dd4295811a 0xc441f5829e817b)) (q (w 0xa9e18c83ba853f 0xace1b581b106d9 0xc2a00bc119002d 0x8fc226411981c2) (w 0xeec1b2852d033e 0xdb42e482b3060e 0xb760ec824485b3 0xdcc00982d90a0d))))) (q (q (q (q (w 0xada16fc0130522 0xb62057c2b1015e 0xdcc28383570a6a 0x8fc0b5836485b3) (w 0xacc18383930776 0xd5c21d836d0b92 0xb8607d80f682d7 0x1c0028121015d)) (q (w 0x67c1b682b3047e 0x2be05e852d06ca 0x8ea04ac2750129 0xbbe296836d047e) (w 0xbba18cc09f09f9 0xbbe0fe808f013e 0x2d6177810b0169 0x3bc2a2410b815e))) (q (q (w 0xbbe17585870776 0x13e2190c2d50a0a 0x115c04f8469012a 0x5ac0858097011e) (w 0xb5423d409583b2 0xc84244410b894a 0x2d424f40af815e 0xb7c04a842d015e)) (q (w 0x3741cf409585b2 0x2561bc8094816b 0x11042df82dd02f1 0x5ae06f830a81bb) (w 0x3761b980dd094d 0xdb216cc587087d 0x14b40cf8265047e 0xc6404b829306ca)))) (q (q (q (w 0x147c0f182d90b0e 0xd5c06e8013058e 0x3761538095812a 0x37216cc0b1091d) (w 0x161404ac0950222 0x61424740dd86e6 0x446148837301ba 0x4441dd80dd05b1)) (q (w 0x1c1e640dd86e6 0x6142464111800a 0x61405742918b0e 0x3fc0098291058e) (w 0x3da057c09501ba 0xa461dd81858162 0x25406e80af01fe 0x4bc2b4409586f2))) (q (q (w 0x376185836a815f 0x98e179826306c5 0x32206ec2b301b9 0x77c06740c985fa) (w 0x77e19985cc819f 0x52a11ac3430469 0xb6c064411b8236 0x52e1a0858c8193)) (q (w 0x43a112c3830449 0x764206410f80de 0xb6e0ac812285b3 0x44a16ec0470aa5) (w 0x127a076c04701da 0x135216fc4a5058e 0x127217ec4d9058e 0x14b218cc499044a))))))) (q (q (q (q (q (q (w 0xdcc18940bd817a 0xcae1a283128643 0xd3612a825d0899 0xc821b2c0ab081d) (w 0x1c09040b5816a 0x8209cc13f0272 0x12b2190c25504ba 0x3f421f437780ce)) (q (w 0x108c01784da8707 0x1403581f8805f 0x8c21c9c2f30272 0x12721d4c25504ba) (w 0x1ec0fc43c785c2 0x1f40fa407b84b2 0xabc05980c706ee 0x39c07e843900f6))) (q (q (w 0x14b417983bb0462 0xf1c1d4849d06c6 0x1f618484b080f7 0x1302059c11705f9) (w 0x27c1c980e784fa 0x45e12d816704c2 0x96c29f807d0775 0x47e09c811e80fb)) (q (w 0x3fc216808f0475 0xb841b3825503fa 0xc5207fc2a701ee 0x39617181c301ca) (w 0x80c149837901fd 0x59e099817281ff 0x11c09982db02e9 0x10fa0fac3650456)))) (q (q (q (w 0x125a101c43b058e 0x10ca11dc49f059a 0x1212cc43b059a 0x1ea12dc1c9039e) (w 0x1ee07f83790566 0x1ec03ec07d022d 0xde403e407b86f2 0x3fe0d7830a80fb)) (q (w 0xb8208bc041083d 0x4e40f941af8172 0x10dc07e849a854f 0xb6e07e8434855f) (w 0x126a17ec0fd0931 0x13d2184c499012a 0xdb218ac43701fa 0x2541f1427d84fa))) (q (q (w 0x1ec253437780f6 0x13a407e84990632 0x10d41c482930696 0x9fc08f407d80fa) (w 0x13d408fc2130416 0xc6408f82ae8633 0x39e112807d01ce 0x10d410d82fd09d1)) (q (w 0x1f603e80e709be 0x79415482ab06cd 0xe241a540e78712 0x86e18a849a823f) (w 0x39c03e811f012a 0x126203ec09f076e 0xd82073c335066e 0xc7a08fc35f064a))))) (q (q (q (q (w 0x6fc2af4225804e 0x25403d84e08553 0x7d405b81288557 0x82094c0470266) (w 0xc220fac28b050e 0xac217ec49b00f6 0x15c2184c2b70a4a 0x83218cc145037a)) (q (w 0xc9610c85d9074a 0x7aa1afc3350729 0xa042c84327864e 0xc9e19a832686c3) (w 0x13221b3c1230419 0xe141da438981fa 0xc341da434b8696 0xbe617c8494870b))) (q (q (w 0xcfc23f81af0929 0x10241238296872b 0xf341f185c9037a 0x2e410f82190616) (w 0xc3417080b1041a 0xa04118826d0246 0x12540c3817d0302 0x44410f82fe874b)) (q (w 0xbe416a82d30796 0xe541d283e90a9a 0x5f40c081230242 0x15d42264111830e) (w 0x5f40c381810222 0x1252088c1230422 0xd2c22642f981fa 0x604090830d05f2)))) (q (q (q (w 0x444218817d030e 0xc341ab83b48223 0xe1217fc12102fa 0xdcc204434b8242) (w 0x8b403242ff85fe 0x14741bb834a80cb 0x61c0be81810222 0xe72088c2ff0992)) (q (w 0x9d418c42ff8672 0x97c12b80048633 0xccc126838c8697 0xdde00d812286e7) (w 0x9a60bd818304d1 0x8fc0d481990041 0xe3612e81f2870b 0x82001c00300d5))) (q (q (w 0xb620e5c1cb03a2 0x4520e8c2470672 0x4520b5c36b02d6 0xcbc20640ef81de) (w 0x1124126805b0a4e 0x6f418842d98672 0xe560e782ec8623 0x2ee05d83650929)) (q (w 0x125c11d82d708f6 0x5541c28170873b 0xe141074155874e 0xc74063420f82e2) (w 0x840c380ab0256 0x55c18b81cf02de 0x4ae0998303041e 0x5dc0b7c0430929)))))) (q (q (q (q (q (w 0xc0c10781570256 0xb7c167847b0266 0x4cc1818155093e 0x8541ce412b873a) (w 0x6c15b412b8256 0x56c24a813f03ee 0x55e0ad849482ab 0x2ec0aa82190655)) (q (w 0x5560fa820a8177 0x73e11d81d505bd 0x89c24d80130931 0x87c105420f843a) (w 0xb3c076847a844f 0xc5e09983b481db 0xd1418ec0b90625 0x5240a180168657))) (q (q (w 0x50e1bd849c802f 0xaca0a4c2e9064d 0x26420e42e986f2 0x130405781f4864f) (w 0xd5c02884a705fa 0x112402d835e80a3 0xd041b984a8815f 0xc8a1afc49b05fa)) (q (w 0x2c24a437386fa 0x2dc05c849f0236 0xfb40c782010942 0xff420381e10a42) (w 0x15c1a083470296 0x52e037809b093a 0x43e12381d9021d 0x63e05b80ab0929)))) (q (q (q (w 0x3cc0c7816f018d 0x5be05b80b905be 0xc4c0b780b90475 0x12040a5418f868a) (w 0x9d403784a90666 0x52e24d82fd0682 0x78624b82150b3d 0x125200cc0670031)) (q (w 0x86400c820d004a 0x7cc120829a8033 0x175420383ed0272 0xa1c1368597093a) (w 0x55a012c2190416 0xcfc03f849f00ce 0x4ac00c8219068e 0x4e41c64019804a))) (q (q (w 0xa1c00c83330952 0x86410581550baa 0xd1402b401980ae 0x4e60348494804b) (w 0xdb415982870725 0x934254837906c6 0x55622482410032 0x12540abc13f03f1)) (q (w 0x9c10843858272 0x16e41934385870a 0xccc1a3840707da 0xc9e02b82610952) (w 0xc9c19f832b093d 0x4ac1b0849d04da 0x7ea193c0570032 0x78410a812d0272))))) (q (q (q (q (w 0xe140fa8327092e 0x9041b0849d02aa 0x4e61ba82f0825b 0x7fa0aac37506d9) (w 0x7861f985210b12 0x6b60ae81ad0b49 0x129a088c1110829 0x4c24d420f841e)) (q (w 0x13d2178c499094e 0x45a193c4e9012a 0xdf4147432b8456 0x83e1a4820e851f) (w 0x1422094c22b0251 0x2ca1a4c4dd059a 0x4bc08980b902be 0xdb415a81b101a6))) (q (q (w 0x29408f82e306d6 0x41c2a382ff0822 0x16c212858104a2 0x10b41bf809b04fa) (w 0x4c0ec80950886 0xbb401041b1876e 0xb7c0e780f30442 0x9f405c837f0476)) (q (w 0x4c0d880fd06fe 0x14520d8c09f076e 0x14220e7c49105aa 0x115a16ac515058e) (w 0x4421b0c44f059a 0xb5c23d4375800a 0x3f421d42d7892e 0x57e0af80cc870b)))) (q (q (q (w 0x12a2129c25306f5 0xb521bdc51701fa 0x2a405c834905ba 0x110c28b80130226) (w 0x16f4284411386f6 0x44c24881cf059e 0xefc089c5170026 0xa26144836c839f)) (q (w 0x18609780610561 0x129216ac26d0535 0xb542b782dd8b42 0xf3c24b4349825a) (w 0x4b609682d50692 0xd1c05d833f093d 0xccc09683e90a9a 0xd8a02bc0570256))) (q (q (w 0xacc14383210726 0xde413080190982 0xd1a00cc0570952 0x15e24f82df067e) (w 0xe6a05dc13b03f5 0x2fc24a412b865e 0x7ee1bf827c825b 0xed2130c0250639)) (q (w 0x4cc0f982b1033e 0xbf408582f10456 0x2e42de8025094e 0x6b418f410b84c2) (w 0xbd424a41ad844a 0xb1405f815d02f6 0xbf405c82d705e2 0x42c0d68025094e))))))))) (q (q (q (q (q (q (q (q (w 0x1274171831082bb 0x7dc056820f0572 0x4b4033813f019a 0x12940ef840507ae) (w 0x57417d83070602 0x42c24b82d705e2 0xbf41a084a904c2 0x2e401284a70936)) (q (w 0x84416183708217 0x57409e81f482bb 0x4b4085839f015a 0xcd419f85ba815b) (w 0x12a412681888217 0x9425381fd05fa 0x52a096c2750536 0x93424b844902de))) (q (q (w 0xc4c03785dd0316 0x2b424f812d085a 0xbf4254833304ea 0x4b601284a703fa) (w 0x4f6012818f094d 0x129c05680ed093d 0xd1c24b813d004a 0x1534076c0570b76)) (q (w 0x12a4199812d07d2 0x127c19f81fd05fa 0x4b601284a7015a 0xe8c02885b9092d) (w 0x15342dd413d8952 0x14414d849707d2 0x127c19f84a90746 0x126c00c80e7015a)))) (q (q (q (w 0x52e01284a7025a 0x3d424b81d706e5 0xb8c2a680570b76 0xcfc14d82d907d2) (w 0x129c07380ad093e 0x9240a5809d004a 0x6424c80990892 0x15a07ac12d0936)) (q (w 0x9425380ad0b42 0xb1c18782bc82df 0xcc40c88359038a 0xfb405782a1065e) (w 0x101c1e9852307e6 0x12840b783ff07fa 0x2b424f833f0926 0x27401284a701ce))) (q (q (w 0x26422482490296 0x126c00c8499083a 0x9c413b826d025a 0x99c0de82dc815f) (w 0xcfc13680af059a 0x129c07380ad093e 0x2642248249004a 0x126c00c8499083a)) (q (w 0x2be20e80f5025a 0x11ec07ac0b102bd 0xcfc076414b859e 0x6407380ad093e) (w 0x94253812d0936 0x9cc13682dc81cf 0x4f412380ed8536 0x2bc073840707da))))) (q (q (q (q (w 0x4b424d80190932 0x12a412680ec815f 0x1074046844900a2 0xfb405784630122) (w 0x92424c40e7880e 0x6fc1af82a10032 0x112407384970476 0x2b4048808d083a)) (q (w 0x2bc2318025094e 0x1262073c40707da 0xbf424b80190216 0x127c01284a700a2) (w 0x8200cc0e7015a 0xdf41478289072a 0xb3c23d805701e6 0xccc2dd8347092e))) (q (q (w 0x118c07380190952 0x2b424f833f015e 0x127a00cc025094e 0x9425380ad0296) (w 0x168419781b28043 0xc8c03782e306b6 0x4042918521085a 0xffc1fe809f0396)) (q (w 0x118c1a3827d022a 0x127c19f809301e6 0x1f42548333015a 0x12740108391094e) (w 0x12741db80250032 0x164c24d40218032 0x8600c849d0042 0x12d4028c06f0401)))) (q (q (q (w 0xa04142849b08c6 0xdfc1b6405784da 0xd1c1fe852100ae 0x12a4199849f067e) (w 0xb7c00c849d00fa 0x9425380ad0042 0x10b400c854880af 0x164c178405780ae)) (q (w 0xb7c00c849d03c6 0x9425380ad0042 0x15c00c81428043 0xdb2010c0210932) (w 0x6424e82a3055a 0x6540cb40198042 0x9612484ea8043 0xd1a02bc28b0779))) (q (q (w 0xcbc2b240ad8682 0xf4c19c81070732 0x2be12382a107ce 0x39e27b81cf09d5) (w 0x7aa076c28706d9 0x1a4088412d848e 0x1ec04a84e6827b 0x4760cf811c80f7)) (q (w 0x4720a1c15302e1 0x130426682b3047e 0x144a08ec3790a5a 0x52e00c83bf05c2) (w 0x15e428a81e50239 0x116c27e822704da 0x744089411d812e 0x474279807b04ea)))))) (q (q (q (q (q (w 0x116c27e851300be 0x167c088407b812e 0x139c11581290656 0x640a5838300f6) (w 0x1ee26c83bf0a26 0x144c089c0fd0031 0x1ec235808f087e 0x44c21f407b877e)) (q (w 0xefc289807b013e 0xd0419f84ee80f7 0x10d40d88436823b 0x18c0a880d28253) (w 0x88c099825302e2 0x27c0ea801901fa 0xe441db80f3028e 0x18c089812880c7))) (q (q (w 0x160a031c07b013e 0x18e03d80630722 0xe441db80f305d9 0x18e03d806303aa) (w 0x27c069c1130865 0x41c0a4406380c6 0x91c12684508253 0x52615584ec828f)) (q (w 0x52e19d805d03d9 0x2ee002834b0175 0x54612183530539 0x9740a9c00706e9) (w 0x7340a9415f84aa 0x4fe09f81f682df 0xfba0abc06902ad 0x62619c83d90826)))) (q (q (q (w 0x9440c483b10111 0xd1404f821a8317 0x4a61288128831f 0x64612b825f02a5) (w 0xa9a0b7c1c702dd 0xca419641958426 0x8fc0cc844c832f 0x5d40a78303033f)) (q (w 0x85425c414f842a 0x25604a81ce835b 0x11740d180af0a2d 0x27421181bf012e) (w 0x14d20d9c09f09fe 0x334070836b015e 0x108c22e81bf0366 0x27c04e809709fe))) (q (q (w 0xdf407481148367 0x71612d817681d3 0xe020e3c3bf09e9 0x4040e3854b04da) (w 0x9341b6823309ee 0x152c1be823309ee 0x72e04b845309e6 0x72c16780f50909)) (q (w 0x16f407784ef038e 0x71e15784f306fa 0x13cc0e383f109e9 0x5d40238308838f) (w 0x8ac08b81330246 0x45c01c83a0822f 0x1aa08bc1330456 0x4cc0ba8557002a))))) (q (q (q (q (w 0xddc2ab406b822e 0x5600a85568397 0x1ae2ad81cb00d5 0x45c03580030aad) (w 0x1c0e481428007 0xc6c2db838880d7 0x48c21881710562 0x97c12b806b022e)) (q (w 0x1ae09980030ae6 0x95c03580150389 0x6409980030ae6 0x561be85aa8007) (w 0x8a4035c1170625 0x1322001c0f50006 0x45c189803b0086 0x10e00183168077))) (q (q (w 0x88c129816f02ed 0xec001813309fe 0x5dc0a783ce81eb 0x50e01d8133042a) (w 0x5820a7c1990769 0x50c0a78167004e 0x21413483130172 0xec08b80030266)) (q (w 0x10a013c0f50526 0x9e013845d04be 0x56408883650625 0xec09983b500c2) (w 0x59a021c1170006 0x158c0bd819b02c2 0x4cc05b82b10006 0x10c01383030076)))) (q (q (q (w 0x2a4066402780d6 0xc4c01180c70162 0x372011c1170076 0xde41b5803b81c2) (w 0x136c1b484f48087 0x1ae179815280c3 0x3da042c099082d 0x92421240b18172)) (q (w 0x117a05cc0990542 0x992012c147004a 0x3da06ec17b0306 0x108413340c7818e) (w 0x119a07ac333013a 0x4a099c4e104ea 0xdc07b4143858e 0xb241698506806f))) (q (q (w 0x48429c8110828f 0x6a40cf414f8812 0x52e0a5809482a7 0x252034c0690175) (w 0x43c04a40bb83a2 0x4b619c812c821f 0x3da0acc34303c1 0x29c07b40eb81d6)) (q (w 0x3c607880f6814f 0x3da079c0f301ed 0x11c07b4045808a 0xfe01f80f6808f) (w 0x3da01ec03d01ed 0x2a407b4035806a 0x2ae05580f68153 0x3da062c0c501ed))))))) (q (q (q (q (q (q (w 0x30c06040b7816e 0x30e07d80188183 0x132207bc2f90861 0x42a0b3c11107e2) (w 0x91c058847f04d6 0xf341f1823104da 0x87c10c821d0422 0x5f4091814f06ce)) (q (w 0x59c07b8181030e 0x31a07bc1670186 0x25c004407980f2 0x8bc0da84ad015e) (w 0xf3400c804702e6 0x48c090814f059a 0x5d2004c3e30222 0xbec2d1416f8456))) (q (q (w 0xcfc1fe83f30582 0xb3423a8145015a 0xccc058847f064a 0x5bc1e68111029e) (w 0x2b60908123018a 0x1324032822d06a1 0xd5c0908111015a 0xadc0c3817d029e)) (q (w 0x19600c80fb0242 0x4c00480b108fd 0x1941f180f708ea 0x59c01581670186) (w 0xeba015c0190013 0x3619e800f001a 0x3e0558137003d 0x136c27a814500a1)))) (q (q (q (w 0x108c01781c0803f 0xd2c09a405189b6 0x1941d9820880cb 0xe40154065835a) (w 0x13fa01cc07f0082 0x45c2694041877e 0x6407d804080ff 0x2b62e1820c8083)) (q (w 0x332061c0ab081d 0x2dc0b340c5830a 0xd041cb807e819b 0xefc27f801309c2) (w 0xb3406b839680ff 0xccc1a0811709a6 0x13fc0fe81490a02 0xbfa06bc4f9077e))) (q (q (w 0x486083805f04a2 0x641df81af09fd 0x115405281208247 0x3cc2708097018e) (w 0x140416384fd022e 0x7f41df84ff0292 0x11c09184f90032 0x45c27040418082)) (q (w 0x13fc26980410026 0xbec1b54041877e 0xb3400984e101ae 0xdf409184f90082) (w 0x146206bc3bf09fe 0xafc17d83310782 0xff429083f300fe 0x524280834103be))))) (q (q (q (q (w 0xefc27f82cd03fa 0x48c27c8041028a 0x10406b84fc8083 0xdac18080c08083) (w 0x32c0744015802a 0x30606a80c680ff 0x57c143806b06c5 0xaa035c2e90982)) (q (w 0x22002c005000e 0x82a003c037007e 0x4642e4402b851a 0x29c07580c6806f) (w 0x3dc003803f818a 0x9ca065c019016e 0x17c09440d7848e 0xba4086816a81d3))) (q (q (w 0x2e405140f786f2 0x6f407e844301ee 0x2e6045840707da 0x10fa086c1130871) (w 0x11ba05cc0fd0172 0x79a046c0f7011a 0x11bc22284c104da 0x2e605c810a8233)) (q (w 0x6405c808d0231 0x10ea046c0b3067e 0x23406940b98226 0x8e4086802b0172) (w 0x212015c3450196 0x3f421f842504e6 0x3a420383ed048e 0xcfc19a8347031a)))) (q (q (q (w 0x32c0598019070a 0x2a4063402b8056 0x640038085818a 0x110a046c02b01e6) (w 0x2e6089837d05de 0x32e07781850211 0x3a407e837d084a 0x2e400c8385059a)) (q (w 0x234069802b011a 0xb541c5402b8b26 0x13ac2288025020e 0xfb42708043012e) (w 0xb3419b8347080e 0xac26784e3067e 0x10d2046c02b05b6 0x13ac01280fd01ea))) (q (q (w 0x3bc0c282330212 0xdf427182cd067e 0xac27084cf011a 0x27c16d40258032) (w 0x640158025011b 0x25c15d8452804b 0x101c1f68345062a 0x6f408e8337068e)) (q (w 0x2cc00984d109e6 0x2cc00984ed004a 0x1c063402b804a 0x17c08382ff014a) (w 0x10404b824706c2 0x106009809501e6 0x4c02080fd04b1 0x94015830d038e)))))) (q (q (q (q (q (w 0x23c09981588057 0xb6c26782cd028a 0x137c166834707fa 0x47401584cf09c6) (w 0x232015c337004a 0x94015818f0362 0xee409640258032 0xae12383d30a46)) (q (w 0x10622180d7082d 0xba407682630009 0x50c276408d86f2 0x3ac03c40b389f2) (w 0x87c01c80c50152 0x8406482bc80f3 0x414197833103b6 0xac0f4812d0206))) (q (q (w 0xffc29183d3048e 0xcfc1a383fd07e6 0x2640204021866a 0xcfc1a3840707da) (w 0x3f419a807b0876 0x1e40b1818d011a 0x109407484428083 0x1e4020804301fa)) (q (w 0x3f41014041804a 0x9403c8041011b 0x15401040418b26 0x10c00480e7001e) (w 0x2cc1828047016e 0x4c277816300f6 0xd1418a80250082 0x11fa007c0410026)))) (q (q (q (w 0x23402380b7007e 0x58c03d800f058e 0x6c40c7400f804a 0x31a007c041001e) (w 0x62009c0f1008a 0xfc004400f801e 0xb6c010c047016e 0x3e00c8025001e)) (q (w 0xe5400282870b41 0x161be80f30442 0x11c06380d50189 0x7c405d403f81e6) (w 0x71c01f805b0872 0x424012830d000a 0x3c1be80ef030a 0x940b1806301fa))) (q (q (w 0x10d2020c00f061a 0x10407780fd007e 0x64007837d004a 0x960708370801f) (w 0x941b880ff0421 0x5201fc15d004b 0x44200ac37d0b3e 0x13a01ac035007a)) (q (w 0x19c09f403d807a 0x10e1bc806a8083 0x1160c8813d03f1 0x15a02ac0ab0569) (w 0x136a02dc1550272 0x59a031c1470046 0xe1c294406782b6 0x14d402d806a80f3))))) (q (q (q (q (w 0x117202dc357077e 0x16c27482490b5a 0x16e1df84ff0482 0x136c211802f0551) (w 0x9340ab845c80f7 0x16c28b824709d2 0x16e12083bf09fe 0x16c004c0b70011)) (q (w 0x13a202dc3bf0b3a 0x145c22e82510b22 0x652046c05b00fa 0x13a4120827b04fe) (w 0x23403e851704a2 0x16c04d805b08ba 0x59a02dc05b0afe 0x13a410b801d07ea))) (q (q (w 0x16c03a824103fa 0x117404b805a803b 0x27c27f801d0492 0x172200ec3bf00b6) (w 0x2c41ab85350076 0xfcc06481968077 0xf941a9835505ce 0x15bc12585650ad6)) (q (w 0x16e26384db037a 0x7427480630606 0x144c083833b0a0e 0x12c11e81b8811b) (w 0x70c0688011010e 0x15e417f83b10376 0x2340c480af0316 0x2c401d8517020e)))) (q (q (q (w 0x144c263850d003a 0x110422e805909fe 0x68401a804e8023 0x38c18580df0146) (w 0x13042e48153024e 0x4402180dd07ee 0x30c00440358162 0x4401a817f0077)) (q (w 0x4405880f68023 0x941458044806b 0xf0c211816d024a 0x136c2b783e90132) (w 0x7428980b700c6 0x6b403280688087 0x10e0048043042a 0x1440ee81db002d))) (q (q (w 0xf4c1e1809903d6 0x15bc0f783e707d2 0x143426d81bd028e 0xb8c02a40178a0e) (w 0xf9c197852306b2 0x15c2d3840d0262 0x2400b802504da 0x7402184e900ba)) (q (w 0x145c05885130676 0x13fc2208011006a 0xbac0d5834c8013 0x461c380f300f2) (w 0xbba00bc2910229 0xa342d04025870e 0x74c026803c806b 0x36402b828b02ce)))))))) (q (q (q (q (q (q (w 0x1fc05180c506da 0xd41be80ef016e 0xd6004802501e6 0x2401a837d0195) (w 0x11b2004c5930b3a 0x6cc2744035811e 0xd5c29a806b007b 0x2b2021c4db0012)) (q (w 0x1160fe8075042e 0x112025c0af09d1 0x7f403a821707ea 0x10403340458012) (w 0x2403a8217008a 0x145c025804183fa 0x117426d81bd0086 0x22021c4ff0a26))) (q (q (w 0x39415c40218042 0x1b400d8423025e 0xe404e826d00ae 0x841658117007e) (w 0x2410f801d0a0e 0x2402182f70a26 0x27c004401b89fe 0x10401e401b8036)) (q (w 0x6a00ec4db0012 0x6c00a801d000a 0x25c004801d043e 0x1da002c3bf0012) (w 0x8c1934009805e 0x6e00280158a2e 0x7612881a509fd 0xa7a010c357004d)))) (q (q (q (w 0x13042e4826d05f6 0x6f4120836305c6 0x9e26d807d09fe 0x1484103809108d9) (w 0x15bc2ae83e5005e 0x13fc0a281bd004e 0xc9c03e850700c6 0x13d428b8535016a)) (q (w 0x110400284db0a26 0xe62ce80b0804f 0x93402d403d8a0e 0xa5201fc4db0592) (w 0x1427a84ff04ea 0xcec083803e8083 0x13fc04c807a807f 0x13d40a285130592))) (q (q (w 0x104220800509b6 0x144c27f803f08ba 0xeac0508008807f 0x164298806f069e) (w 0x1427a814508ba 0xdfc1b782fb09b6 0x144c16484410136 0x9c01e803f09b6)) (q (w 0xf1405080508083 0xa14236801f07be 0x110401f804104da 0x1427a8145004e) (w 0x136c289803d0592 0x9c010801a804f 0x13a4123801c8043 0x1401380150042))))) (q (q (q (q (w 0x144c0878282802b 0xf4c1f3803d0686 0x54220805d03d6 0x8427481d9067a) (w 0x14c200ec00509ea 0x12408d403f8116 0x2240a6800d0066 0x14c07c820500ee)) (q (w 0xfc236806f019e 0x1434263845d020e 0xec41d680950686 0x7ac1e8852107b2) (w 0x13d40ec833d00ba 0x7427f809b000a 0xf400a802109d2 0x36220802702c6))) (q (q (w 0x5a00ac09309fd 0xada00bc0f3070e 0x314226813b014e 0xdf41478289019a) (w 0x146200ec59d001a 0xf44290837d0b8e 0x764220800d0296 0x141c00a800509ea)) (q (w 0xe400e84e909b6 0xa241ca844c802b 0x34079837d051e 0x9e200ac59d002a) (w 0x20c0408193036e 0x93404380890532 0xb40088517020e 0x131c02c80770052)))) (q (q (q (w 0x1104037800d0a1a 0x13d400a846d04ea 0xe3c0b44011800a 0xbc0df80770532) (w 0x117200ec4db0846 0x167427480110132 0xf940a584e9003a 0xeb41d883d3078a)) (q (w 0xf841ee83df0a42 0x1bc2838145003e 0x5423682750882 0xa4c11b84db09ea) (w 0x462ce80b1000a 0x4200bc0170a2d 0x36a001c00d0006 0xcec00184e900ba))) (q (q (w 0x1bc006824f002e 0x5423682750882 0x1674058800509ea 0x14842e380608007) (w 0x117402c80090756 0x1bc283809b0142 0x1427a801508da 0xc27f83910882)) (q (w 0x262ce80b1001a 0x6742d082a502e1 0x7ec1108161089a 0x1407980b708c2) (w 0x13fc00481d50722 0x16f42ce800d0006 0xacc1a64003801a 0x11b418c8507017a)))))) (q (q (q (q (w 0xc9c0018379011e 0x136c00284f50a2e 0x9d401a40098a26 0xc9c0118008801b) (w 0x145c01280050a2e 0x1400684f48013 0x23c001400d8006 0x9cc00984228023)) (q (w 0xac17f83e7014a 0x13a4123833b00be 0x173a009c1a70046 0x9340d3401582ca) (w 0x11741268014802f 0x9d419d8003012e 0x1427a801108da 0xb4411a8446802b))) (q (q (w 0x54004401d828a 0x145c0d180c48013 0x9bc09583e6802b 0x5c00fc1bd052e) (w 0x1427a833b0006 0x8405885068043 0x302010c4db0a26 0xdf406280ef000e)) (q (w 0x9d401080f30006 0x13d400a801108da 0x4c0014007800a 0x3cc04240118036) (w 0x1c02380110a26 0x5040ff40078006 0x619782e50002 0x68c174839f006d)))) (q (q (q (w 0xca400040118a2e 0x4441ae811f0016 0xf9405f85230a42 0x7c2da850707ce) (w 0x9d4038807302a2 0x144c0de850d098e 0xcec00b803509b6 0xc00284f50022)) (q (w 0x6fc00e40018012 0x108c13685070062 0xdf404e836d0a6e 0x1427a84db0002) (w 0x912000c0070006 0x8c27481d9001a 0x4001800509ea 0x1e08381a68003))) (q (w 0x14d419382e90979 0x408080050a2e 0x5e40008003000e 0x3a000c3bf0006) (w 0x3ec00080b10076 0x190002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2514247 : (runProg 5 (evenMask 217) (s2514247,get4 s2514247 0) p2514247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u19 := (R u83 Z936 83)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2192 u44 44),Z3860,(R (R u1 Z18 1) u5 5)⟩,⟨Z619,(R u127 Z2414 127),Z4022,Z619⟩,⟨Z1500,(R u127 Z2837 127),Z4139,Z1500⟩,⟨(R u101 Z1894 101),Z3301,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨(R u1 Z103 1),Z2259,Z3907,(R u1 Z103 1)⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z4044 u90 90),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z2910 u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z1940 101),Z3339,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z182,Z2329,Z3937,Z182⟩,⟨(R u83 (R Z985 u81 81) 83),(R Z2619 u19 19),Z4094,(R u83 (R Z985 u81 81) 83)⟩,⟨Z1770,(R u57 Z3002 57),Z1770,Z1770⟩,⟨Z2030,Z3652,Z2030,Z2030⟩⟩,⟨⟨Z480,Z2374,Z3963,Z480⟩,⟨(R u85 (R u83 Z1168 83) 85),(R u101 (R u85 Z2742 85) 101),Z4115,(R u85 (R u83 Z1168 83) 85)⟩,⟨Z1817,(R Z3184 u64 64),Z1817,Z1817⟩,⟨(R u57 Z2080 57),Z3724,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R Z2217 u105 105) u123 123),Z3866,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R Z697 u16 16),(R u127 Z2424 127),Z4027,(R Z697 u16 16)⟩,⟨(R u96 Z1540 96),(R u127 Z2852 127),Z4152,(R u96 Z1540 96)⟩,⟨(R u101 Z1901 101),(R u96 Z3306 96),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z150,Z2263,Z3920,Z150⟩,⟨(R u114 Z922 114),(R u80 Z2471 80),(R Z4048 u90 90),(R u114 Z922 114)⟩,⟨Z1727,(R u57 Z2919 57),Z1727,Z1727⟩,⟨(R u101 Z1986 101),Z3412,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z262,Z2342,(R Z3944 u90 90),Z262⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2653,Z4098,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1775,(R (R (R Z3099 u116 116) u122 122) u123 123),Z1775,Z1775⟩,⟨Z2043,Z3661,Z2043,Z2043⟩⟩,⟨⟨Z503,Z2379,Z3974,Z503⟩,⟨(R u96 Z1217 96),(R Z2778 u50 50),Z4121,(R u96 Z1217 96)⟩,⟨(R Z1840 u44 44),(R Z3210 u122 122),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2139 u44 44),Z3760,(R Z2139 u44 44),(R Z2139 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3878,(R u1 Z41 1)⟩,⟨(R u96 (R u80 Z811 80) 96),Z2430,Z4032,(R u96 (R u80 Z811 80) 96)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z2880 u64 64),Z4158,(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u37 Z1908 37),(R u96 Z3310 96),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z160,Z2268,Z3927,Z160⟩,⟨(R u91 (R u83 Z967 83) 91),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z4082,(R u91 (R u83 Z967 83) 91)⟩,⟨Z1751,(R u57 Z2926 57),Z1751,Z1751⟩,⟨(R u101 Z1998 101),Z3458,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u1 Z408 1),Z2348,Z3950,(R u1 Z408 1)⟩,⟨(R u21 Z1082 21),Z2657,Z4104,(R u21 Z1082 21)⟩,⟨Z1797,(R (R (R Z3103 u92 92) u116 116) u123 123),Z1797,Z1797⟩,⟨Z2051,Z3707,Z2051,Z2051⟩⟩,⟨⟨Z525,Z2386,Z3981,Z525⟩,⟨(R u96 Z1225 96),Z2793,Z4128,(R u96 Z1225 96)⟩,⟨(R Z1865 u116 116),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2154,Z3764,Z2154,Z2154⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2253,Z3896,(R u65 Z65 65)⟩,⟨(R u96 (R u80 Z817 80) 96),(R (R Z2457 u16 16) u44 44),(R Z4039 u90 90),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2889,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z1933 101),Z3328,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z176,Z2275,Z3931,Z176⟩,⟨(R u91 (R u83 Z971 83) 91),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4086,(R u91 (R u83 Z971 83) 91)⟩,⟨(R u114 Z1755 114),(R u57 Z2952 57),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2019,Z3570,Z2019,Z2019⟩⟩,⟨⟨Z471,Z2366,Z3956,Z471⟩,⟨(R u85 Z1110 85),(R u37 (R u21 Z2710 21) 37),Z4110,(R u85 Z1110 85)⟩,⟨Z1801,(R Z3179 u64 64),Z1801,Z1801⟩,⟨(R u57 Z2067 57),Z3715,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u80 Z602 80),Z2395,Z4011,(R u80 Z602 80)⟩,⟨(R u28 Z1408 28),Z2803,Z4134,(R u28 Z1408 28)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R u127 (R u96 Z3294 96) 127),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R (R Z2168 u105 105) u122 122),Z3829,(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2193 u44 44),Z3861,(R u65 Z19 65)⟩,⟨Z622,(R u127 Z2416 127),Z4023,Z622⟩,⟨Z1507,(R u127 Z2840 127),Z4149,Z1507⟩,⟨(R u101 Z1895 101),Z3302,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u83 (R u65 Z117 65) 83),Z2260,Z3915,(R u83 (R u65 Z117 65) 83)⟩,⟨(R u80 Z825 80),(R u80 Z2465 80),(R Z4045 u90 90),(R u80 Z825 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z2911 u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z1941 101),Z3351,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z183,Z2332,Z3938,Z183⟩,⟨Z989,(R u83 Z2639 83),Z4095,Z989⟩,⟨Z1771,(R u57 Z3013 57),Z1771,Z1771⟩,⟨Z2031,Z3654,Z2031,Z2031⟩⟩,⟨⟨Z496,Z2375,(R Z3964 u90 90),Z496⟩,⟨(R u85 Z1171 85),Z2753,Z4117,(R u85 Z1171 85)⟩,⟨Z1818,(R (R Z3205 u122 122) u125 125),Z1818,Z1818⟩,⟨Z2117,Z3756,Z2117,Z2117⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z2219 u75 75) u105 105) u123 123),Z3874,Z35⟩,⟨Z724,(R u127 Z2425 127),Z4029,Z724⟩,⟨(R u96 Z1541 96),Z2855,Z4155,(R u96 Z1541 96)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3307,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z151,Z2264,Z3922,Z151⟩,⟨(R u114 Z925 114),(R u80 Z2474 80),Z4079,(R u114 Z925 114)⟩,⟨(R Z1735 u50 50),(R u57 Z2921 57),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u101 Z1987 101),Z3432,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R Z270 u5 5),Z2343,Z3947,(R Z270 u5 5)⟩,⟨(R u85 Z1060 85),Z2654,Z4099,(R u85 Z1060 85)⟩,⟨Z1782,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z1782,Z1782⟩,⟨Z2045,Z3668,Z2045,Z2045⟩⟩,⟨⟨(R (R Z506 u73 73) u90 90),Z2381,Z3977,(R (R Z506 u73 73) u90 90)⟩,⟨(R u96 Z1219 96),(R u114 Z2790 114),Z4122,(R u96 Z1219 96)⟩,⟨(R Z1843 u44 44),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2140 u44 44),Z3761,(R Z2140 u44 44),(R Z2140 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2250,Z3879,(R u1 Z44 1)⟩,⟨(R u96 (R u80 Z813 80) 96),Z2435,(R Z4036 u90 90),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z2884 u64 64),Z4162,(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u37 Z1909 37),Z3317,(R u37 Z1909 37),(R u37 Z1909 37)⟩⟩,⟨⟨Z164,Z2269,Z3928,Z164⟩,⟨(R u83 Z968 83),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z4083,(R u83 Z968 83)⟩,⟨(R u114 Z1752 114),(R u57 Z2947 57),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u101 Z2000 101),Z3524,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R Z429 u25 25),Z2356,Z3951,(R Z429 u25 25)⟩,⟨(R u85 Z1106 85),Z2664,Z4105,(R u85 Z1106 85)⟩,⟨Z1798,(R u57 Z3111 57),Z1798,Z1798⟩,⟨Z2053,Z3708,Z2053,Z2053⟩⟩,⟨⟨Z530,Z2387,(R Z3983 u90 90),Z530⟩,⟨(R u96 Z1226 96),(R u114 Z2796 114),Z4129,(R u96 Z1226 96)⟩,⟨(R Z1867 u116 116),(R u127 Z3291 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2164 u105 105) u122 122),Z3784,(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2255,Z3900,(R u65 Z69 65)⟩,⟨(R u96 (R u80 Z819 80) 96),(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z4040 u90 90),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2899,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z1934 101),Z3331,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z177,(R u37 Z2278 37),Z3933,Z177⟩,⟨(R u83 Z972 83),Z2615,Z4089,(R u83 Z972 83)⟩,⟨Z1756,(R u57 Z2953 57),Z1756,Z1756⟩,⟨Z2025,Z3613,Z2025,Z2025⟩⟩,⟨⟨Z472,Z2367,Z3957,Z472⟩,⟨(R u85 Z1111 85),(R u37 (R u21 Z2716 21) 37),Z4111,(R u85 Z1111 85)⟩,⟨Z1811,(R Z3180 u64 64),Z1811,Z1811⟩,⟨(R u57 Z2070 57),Z3716,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u80 Z604 80),Z2409,(R Z4017 u90 90),(R u80 Z604 80)⟩,⟨(R u28 Z1409 28),Z2806,Z4136,(R u28 Z1409 28)⟩,⟨(R u101 Z1889 101),(R u127 (R u96 Z3297 96) 127),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2169 u122 122),Z3830,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2194 u44 44),Z3862,(R u65 Z23 65)⟩,⟨Z671,(R u127 Z2418 127),Z4024,Z671⟩,⟨Z1518,(R u127 Z2841 127),Z4150,Z1518⟩,⟨(R u101 Z1896 101),(R u96 Z3303 96),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u65 Z118 65),Z2261,Z3918,(R u65 Z118 65)⟩,⟨Z883,(R u80 Z2468 80),(R Z4046 u90 90),Z883⟩,⟨Z1712,(R u57 Z2915 57),Z1712,Z1712⟩,⟨Z1957,Z3380,Z1957,Z1957⟩⟩,⟨⟨Z186,Z2340,Z3940,Z186⟩,⟨(R u83 Z1018 83),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4096,(R u83 Z1018 83)⟩,⟨Z1773,Z3052,Z1773,Z1773⟩,⟨Z2034,Z3656,Z2034,Z2034⟩⟩,⟨⟨Z498,Z2377,Z3967,Z498⟩,⟨Z1201,Z2767,Z4119,Z1201⟩,⟨Z1819,(R (R Z3206 u122 122) u125 125),Z1819,Z1819⟩,⟨Z2135,Z3758,Z2135,Z2135⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z2220 u75 75) u105 105) u123 123),Z3875,(R u1 Z36 1)⟩,⟨(R u96 (R u80 Z806 80) 96),(R u127 Z2427 127),Z4030,(R u96 (R u80 Z806 80) 96)⟩,⟨(R u96 Z1542 96),Z2859,Z4156,(R u96 Z1542 96)⟩,⟨(R u37 Z1906 37),(R u96 Z3308 96),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z156,Z2265,(R Z3923 u90 90),Z156⟩,⟨(R u114 Z928 114),(R u80 Z2477 80),Z4080,(R u114 Z928 114)⟩,⟨Z1749,(R u57 Z2923 57),Z1749,Z1749⟩,⟨(R u101 Z1995 101),Z3439,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R Z352 u69 69),Z2345,Z3948,(R Z352 u69 69)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93),Z2655,Z4100,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93)⟩,⟨Z1785,(R (R (R Z3101 u92 92) u122 122) u123 123),Z1785,Z1785⟩,⟨Z2048,Z3670,Z2048,Z2048⟩⟩,⟨⟨(R (R Z510 u73 73) u90 90),Z2382,Z3978,(R (R Z510 u73 73) u90 90)⟩,⟨Z1221,(R u114 Z2791 114),Z4124,Z1221⟩,⟨(R Z1844 u44 44),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2141 u44 44),Z3762,(R Z2141 u44 44),(R Z2141 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2251,Z3881,(R u65 Z63 65)⟩,⟨(R u80 Z814 80),Z2437,(R Z4037 u90 90),(R u80 Z814 80)⟩,⟨(R u96 (R (R Z1654 u92 92) u95 95) 96),(R Z2885 u64 64),Z4163,(R u96 (R (R Z1654 u92 92) u95 95) 96)⟩,⟨(R u37 Z1910 37),Z3318,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z173,Z2270,Z3929,Z173⟩,⟨(R u83 Z969 83),(R (R u114 (R Z2590 u113 113) 114) u116 116),Z4084,(R u83 Z969 83)⟩,⟨Z1753,(R u57 Z2949 57),Z1753,Z1753⟩,⟨Z2011,Z3566,Z2011,Z2011⟩⟩,⟨⟨Z459,Z2361,Z3952,Z459⟩,⟨(R u85 Z1107 85),Z2665,Z4107,(R u85 Z1107 85)⟩,⟨Z1799,(R u57 Z3112 57),Z1799,Z1799⟩,⟨Z2054,Z3712,Z2054,Z2054⟩⟩,⟨⟨Z565,Z2389,Z3990,Z565⟩,⟨(R u96 Z1228 96),(R u114 Z2797 114),Z4130,(R u96 Z1228 96)⟩,⟨(R Z1868 u116 116),(R u127 Z3292 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2166 u105 105) u122 122),Z3789,(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2256,(R Z3901 u90 90),(R u65 Z70 65)⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R Z2459 u16 16) u64 64),(R Z4041 u90 90),(R u96 (R u80 Z820 80) 96)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2901,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z1937 101),Z3333,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z179,(R u37 Z2291 37),Z3935,Z179⟩,⟨(R u91 (R u83 Z980 83) 91),(R Z2616 u19 19),Z4090,(R u91 (R u83 Z980 83) 91)⟩,⟨(R u114 Z1757 114),(R u57 Z2956 57),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2028,Z3620,Z2028,Z2028⟩⟩,⟨⟨Z475,Z2372,Z3958,Z475⟩,⟨(R u85 Z1112 85),(R u37 (R u21 Z2720 21) 37),Z4112,(R u85 Z1112 85)⟩,⟨Z1813,(R Z3181 u64 64),Z1813,Z1813⟩,⟨(R u57 Z2074 57),Z3718,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u80 Z609 80),(R u127 Z2411 127),Z4020,(R u80 Z609 80)⟩,⟨(R u28 Z1410 28),Z2812,Z4137,(R u28 Z1410 28)⟩,⟨(R u101 Z1890 101),(R u127 (R u96 Z3299 96) 127),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2170,Z3858,Z2170,Z2170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2195 u44 44),Z3863,(R u65 Z27 65)⟩,⟨(R Z694 u16 16),(R u127 Z2420 127),Z4025,(R Z694 u16 16)⟩,⟨Z1519,(R u127 Z2850 127),Z4151,Z1519⟩,⟨(R u101 Z1898 101),(R u96 Z3305 96),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),Z2262,Z3919,(R u83 (R u65 Z130 65) 83)⟩,⟨Z921,(R u80 Z2470 80),(R Z4047 u90 90),Z921⟩,⟨Z1723,(R u57 Z2917 57),Z1723,Z1723⟩,⟨(R u101 Z1985 101),Z3401,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z187,Z2341,Z3943,Z187⟩,⟨(R (R Z1041 u92 92) u116 116),Z2652,Z4097,(R (R Z1041 u92 92) u116 116)⟩,⟨Z1774,(R (R Z3073 u44 44) u64 64),Z1774,Z1774⟩,⟨Z2042,Z3658,Z2042,Z2042⟩⟩,⟨⟨Z500,Z2378,Z3970,Z500⟩,⟨(R u96 Z1213 96),Z2768,Z4120,(R u96 Z1213 96)⟩,⟨(R Z1839 u44 44),(R (R Z3207 u122 122) u125 125),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2138 u44 44),Z3759,(R Z2138 u44 44),(R Z2138 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2221 u75 75) u123 123),Z3876,(R u1 Z38 1)⟩,⟨(R u96 (R u80 Z809 80) 96),(R u127 Z2428 127),Z4031,(R u96 (R u80 Z809 80) 96)⟩,⟨(R (R Z1551 u90 90) u93 93),Z2862,Z4157,(R (R Z1551 u90 90) u93 93)⟩,⟨(R u37 Z1907 37),(R u96 Z3309 96),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z159,Z2267,Z3926,Z159⟩,⟨(R (R Z930 u81 81) u90 90),(R u114 Z2586 114),Z4081,(R (R Z930 u81 81) u90 90)⟩,⟨(R u114 Z1750 114),(R u57 Z2924 57),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u101 Z1996 101),Z3454,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z402,Z2346,Z3949,Z402⟩,⟨(R u21 Z1080 21),Z2656,Z4103,(R u21 Z1080 21)⟩,⟨Z1796,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z1796,Z1796⟩,⟨Z2049,Z3689,Z2049,Z2049⟩⟩,⟨⟨Z519,Z2383,Z3979,Z519⟩,⟨(R u96 Z1223 96),(R u114 Z2792 114),Z4126,(R u96 Z1223 96)⟩,⟨Z1851,(R u127 (R (R Z3262 u95 95) u123 123) 127),Z1851,Z1851⟩,⟨(R Z2143 u44 44),Z3763,(R Z2143 u44 44),(R Z2143 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2252,Z3895,(R u65 Z64 65)⟩,⟨(R u96 (R u80 Z815 80) 96),(R (R Z2456 u44 44) u64 64),(R Z4038 u90 90),(R u96 (R u80 Z815 80) 96)⟩,⟨Z1659,Z2887,Z4165,Z1659⟩,⟨(R u37 Z1911 37),Z3327,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z175,Z2274,Z3930,Z175⟩,⟨(R u91 (R u83 Z970 83) 91),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z4085,(R u91 (R u83 Z970 83) 91)⟩,⟨(R u114 Z1754 114),(R u57 Z2950 57),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2016,Z3569,Z2016,Z2016⟩⟩,⟨⟨Z465,Z2362,Z3954,Z465⟩,⟨(R u85 Z1109 85),Z2667,Z4109,(R u85 Z1109 85)⟩,⟨Z1800,Z3158,Z1800,Z1800⟩,⟨Z2056,Z3713,Z2056,Z2056⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z2391,Z4006,(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1313 u25 25),(R u114 Z2798 114),Z4131,(R Z1313 u25 25)⟩,⟨(R Z1870 u116 116),(R u127 Z3293 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2167 u105 105) u122 122),Z3816,(R (R Z2167 u105 105) u122 122),(R (R Z2167 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨Z87,Z2258,Z3904,Z87⟩,⟨(R u96 (R u80 Z822 80) 96),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z4043 u90 90),(R u96 (R u80 Z822 80) 96)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z2907 u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z1939 101),Z3337,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z181,(R u101 Z2304 101),Z3936,Z181⟩,⟨(R u91 (R u83 Z982 83) 91),(R Z2618 u19 19),Z4092,(R u91 (R u83 Z982 83) 91)⟩,⟨(R u114 Z1758 114),(R u57 Z3001 57),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2029,Z3632,Z2029,Z2029⟩⟩,⟨⟨Z478,Z2373,Z3959,Z478⟩,⟨(R u85 Z1159 85),(R u101 (R u85 Z2736 85) 101),Z4114,(R u85 Z1159 85)⟩,⟨Z1814,(R Z3182 u64 64),Z1814,Z1814⟩,⟨(R u57 Z2076 57),Z3721,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z2413,Z4021,(R (R Z615 u75 75) u92 92)⟩,⟨(R u28 Z1414 28),Z2813,Z4138,(R u28 Z1414 28)⟩,⟨(R u101 Z1891 101),(R u127 (R u96 Z3300 96) 127),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2191 u44 44),Z3859,(R Z2191 u44 44),(R Z2191 u44 44)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2514247 ok2514247)
