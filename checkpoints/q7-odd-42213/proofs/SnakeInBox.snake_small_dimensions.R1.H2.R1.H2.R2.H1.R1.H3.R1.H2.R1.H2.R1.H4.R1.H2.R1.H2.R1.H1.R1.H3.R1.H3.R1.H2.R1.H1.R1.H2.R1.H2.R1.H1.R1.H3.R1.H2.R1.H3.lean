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
private def s2514247 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136349106503696) (lf 286725) (lf 286725)) (lf 1450033) (lf 12544200348022960848916) (lf 1859795)) (node (node (lf 7379454313395251101828) (lf 16643981347) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11658617006051033448476) (lf 68725718605909) (lf 14093884494345342271550)) (node (node (lf 47830836371475) (lf 14227955796) (lf 47830836371475) (lf 47830836371475)) (lf 14295867589) (lf 53332690051153) (lf 3375401)) (node (lf 99517145063557) (lf 14832738445) (lf 1941613) (lf 3473761))) (node (node (node (lf 2483101701) (lf 15771828248) (lf 2483101701) (lf 2483101701)) (lf 16174686353) (lf 12617996332616565440534) (lf 16980549845)) (node (node (lf 10035389090457605734408) (lf 139649252048936) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 139100905971869) (lf 139103053766869) (lf 17249067233)) (node (node (lf 102815008792731) (lf 15772418144) (lf 102815008792731) (lf 102815008792731)) (lf 118211393167559) (lf 9445746397716005191888) (lf 3227961)) (node (lf 15503581351) (lf 14966972615) (lf 69826572574823) (lf 3260783))) (node (node (node (lf 4764803079) (lf 15771861020) (lf 4764803079) (lf 4764803079)) (lf 846776247694688404) (lf 123709622509721) (lf 8523849851)) (node (node (lf 46730922074117) (lf 14227767363) (lf 46730922074117) (lf 46730922074117)) (lf 140200551866527) (lf 1826911) (lf 3293443)) (node (node (lf 1302559) (lf 16913358972) (lf 1302559) (lf 1302559)) (lf 1477224663142137864) (lf 13208400238163494748198) (lf 3408201)) (node (lf 1532077) (lf 101553901283135817486237712) (lf 9372022478413690945710) (lf 3506553))) (node (node (node (lf 40134925950981) (lf 131951999451166) (lf 40134925950981) (lf 40134925950981)) (lf 1405189057927249944) (lf 9150562459341049888920) (lf 14020088513050675347516)) (node (node (lf 117108525703317) (lf 16913031292) (lf 117108525703317) (lf 117108525703317)) (lf 811075) (lf 69825364353055) (lf 3178773)) (node (lf 1286289) (lf 1794243) (lf 1974473) (lf 3490133)) (node (lf 15906349229) (lf 5839167571) (lf 974931) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 86871619387416) (lf 548883) (lf 548883)) (lf 62125695672361) (lf 12544308438262509764628) (lf 2007157)) (node (node (lf 9887797121270329483268) (lf 11274838056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16980091067) (lf 68725987057749) (lf 1153061709118554302)) (node (node (lf 1677910025) (lf 138552693194836) (lf 1677910025) (lf 1677910025)) (lf 7822338331541218279556) (lf 1585320401457348688) (lf 3244331)) (node (lf 11611185285) (lf 5436465223) (lf 13429734148749316948012) (lf 3228003))) (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (lf 3557187603) (lf 122610110881991) (lf 16443416757)) (node (node (lf 82814444134824463330082835) (lf 116560312827956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 69823216705567) (lf 139103322218709) (lf 17249050865)) (node (node (lf 837756402579759250) (lf 139653010145376) (lf 837756402579759250) (lf 837756402579759250)) (lf 127008023109831) (lf 15235326117) (lf 3178813)) (node (lf 2751782949) (lf 16040714383) (lf 69826572574767) (lf 3441009))) (node (node (node (lf 11208302727) (lf 139648446742556) (lf 11208302727) (lf 11208302727)) (lf 1098981675319459988) (lf 123709622493385) (lf 8523833403)) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (lf 1564849) (lf 53332690001999) (lf 3449251)) (node (node (lf 10551960982613777367054) (lf 138554572243056) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 13490512009) (lf 15503777959) (lf 3162443)) (node (lf 128655344124076) (lf 114912858284177) (lf 1657386792662171696) (lf 3375485))) (node (node (node (lf 40134926082057) (lf 11274616867) (lf 40134926082057) (lf 40134926082057)) (lf 4228341787) (lf 6241869851) (lf 141304224522429)) (node (node (lf 117108525670533) (lf 117661166649416) (lf 117108525670533) (lf 117108525670533)) (lf 1859779) (lf 140202833862871) (lf 3408153)) (node (lf 1843353) (lf 5436448837) (lf 1646761) (lf 3424599)) (node (lf 3288719399) (lf 5839151123) (lf 1007667) (lf 86871082516496)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (lf 11879702697) (lf 8117540287063797563540) (lf 8389566549)) (node (node (lf 1171471) (lf 117659019165736) (lf 1171471) (lf 1171471)) (lf 12685058221) (lf 68725987057693) (lf 141304359002361)) (node (node (lf 14563877001) (lf 14362173526) (lf 14563877001) (lf 14563877001)) (lf 56630687899719) (lf 15101321433) (lf 3178801)) (node (lf 56628003282983) (lf 7449731143) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 12148170899) (lf 122060287959238) (lf 8523800679)) (node (node (lf 945853788618653843) (lf 12080472116) (lf 945853788618653843) (lf 945853788618653843)) (lf 12819325087) (lf 121510330736797) (lf 17248952545)) (node (node (lf 33537050976269) (lf 136354877866086) (lf 33537050976269) (lf 33537050976269)) (lf 8486430125394151096454) (lf 1613989) (lf 3350935)) (node (lf 2751766537) (lf 62128917192783) (lf 110621361578709332567638062) (lf 3359091))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 13356032135) (lf 13356032135)) (lf 1556646) (lf 119311307448473) (lf 17114816731)) (node (node (lf 86321931657363) (lf 1925187) (lf 86321931657363) (lf 86321931657363)) (lf 17248526513) (lf 53332689936415) (lf 3178761)) (node (node (lf 1302685) (lf 139654889193596) (lf 1302685) (lf 1302685)) (lf 12175328519692063703106) (lf 2040039) (lf 3293515)) (node (lf 3020201997) (lf 123709085524113) (lf 132507192107185) (lf 3473789))) (node (node (node (lf 92918464454791) (lf 13422362659) (lf 92918464454791) (lf 92918464454791)) (lf 9224227824150620029082) (lf 14832853203) (lf 9445872513899808129212)) (node (node (lf 7822122132367603810436) (lf 15772221512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 46734143692805) (lf 140202699612375) (lf 3391773)) (node (lf 319523) (lf 7315497029) (lf 893035) (lf 3391835)) (node (lf 7449600047) (lf 14698602707) (lf 111830139851395718072385586) (lf 13087408144)))) (node (node (node (node (lf 106662426886276) (lf 117657945423896) (lf 106662426886276) (lf 106662426886276)) (lf 11879686289) (lf 9003002018649834291348) (lf 2040053)) (node (node (lf 96216999387271) (lf 15771959336) (lf 96216999387271) (lf 96216999387271)) (lf 16980091053) (lf 105181121531399715726917660) (lf 141304358969585)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 56630687883271) (lf 15101305049) (lf 3424565)) (node (lf 96218610196615) (lf 100949364644900102929432590) (lf 15906480301) (lf 3309933))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (lf 4094074917) (lf 136903762043093) (lf 206716307161204)) (node (node (lf 46731190509587) (lf 138550545711156) (lf 46731190509587) (lf 46731190509587)) (lf 2089151) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 14832345243) (lf 16108052592) (lf 14832345243) (lf 14832345243)) (lf 44535120453641) (lf 61029808365639) (lf 3260741)) (node (lf 11342766245) (lf 62128917192777) (lf 132507191861423) (lf 3408249))) (node (node (node (lf 40133852209159) (lf 117658348077086) (lf 40133852209159) (lf 40133852209159)) (lf 8120606745) (lf 136904298930329) (lf 68727732019261)) (node (node (lf 117108525670547) (lf 16107724912) (lf 117108525670547) (lf 117108525670547)) (lf 1597507) (lf 69825364451359) (lf 3326223)) (node (lf 1843359) (lf 1925325) (lf 16175128745) (lf 3375445)) (node (lf 12684992677) (lf 8855446076609906966672) (lf 1007733) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 15435874339) (lf 92918464454789) (lf 92918464454789)) (lf 68723570860061) (lf 9224371956933029675162) (lf 14093884496544902529118)) (node (node (lf 17044108140563) (lf 139651399532616) (lf 17044108140563) (lf 17044108140563)) (lf 13758963909) (lf 140202699579551) (lf 3522847)) (node (lf 29139809902597) (lf 14832738501) (lf 1941739) (lf 3318163)) (node (lf 11745419407) (lf 1744981) (lf 2007219) (lf 123154966773776))))) (node (node (node (node (node (lf 548869) (lf 138548129792016) (lf 548869) (lf 548869)) (lf 26941189333009) (lf 12544308438262509879316) (lf 1859763)) (node (node (lf 15944059559941) (lf 16912449571) (lf 15944059559941) (lf 15944059559941)) (lf 11658900734477227884572) (lf 51133398294557) (lf 115457101795695841518534718)) (node (node (lf 47830836371463) (lf 15772319828) (lf 47830836371463) (lf 47830836371463)) (lf 117111747289221) (lf 1585320401457348688) (lf 3522857)) (node (lf 12148088997) (lf 15906480269) (lf 68727060930637) (lf 3490145))) (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 8855234388183685070992) (lf 12618104422856248672278) (lf 16980549813)) (node (node (lf 7674638247921714299016) (lf 12080144436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139100905906333) (lf 121510733455517) (lf 141304224751841)) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (lf 113812943986823) (lf 13060772241828601151522) (lf 3309881)) (node (lf 15503515783) (lf 16040714439) (lf 62129856897103) (lf 3285391))) (node (node (node (lf 2617434119) (lf 131951865233436) (lf 2617434119) (lf 2617434119)) (lf 1098981675319574692) (lf 136903762043081) (lf 8389615707)) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (lf 17114325167) (lf 53332690034775) (lf 3326211)) (node (node (lf 52231030431771) (lf 17046683755) (lf 52231030431771) (lf 52231030431771)) (lf 110514274869385) (lf 13208400242012120989734) (lf 3424585)) (node (lf 1532079) (lf 101553901350691461298487312) (lf 1974385) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 136350046027806) (lf 22541666230281) (lf 22541666230281)) (lf 4228358203) (lf 9150593986187708924056) (lf 14020088513050675216444)) (node (node (lf 99516071190661) (lf 17046683715) (lf 99516071190661) (lf 99516071190661)) (lf 1614019) (lf 123710025195735) (lf 3277079)) (node (lf 1843357) (lf 1925339) (lf 1974441) (lf 3539285)) (node (lf 15906218125) (lf 6107603027) (lf 974899) (lf 3539327)))) (node (node (node (node (lf 9518817198302440767492) (lf 10200834072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672337) (lf 121510330785941) (lf 8389599349)) (node (node (lf 112709673787525) (lf 13087604776) (lf 112709673787525) (lf 112709673787525)) (lf 103916399665309) (lf 53332555767837) (lf 1153061709118423230)) (node (node (lf 1677893641) (lf 139652204838996) (lf 1677893641) (lf 1677893641)) (lf 1630279) (lf 193520556818512) (lf 3260715)) (node (lf 12148056197) (lf 6376005711) (lf 13429788191944845393964) (lf 3309923))) (node (node (node (lf 2483200005) (lf 86871887822876) (lf 2483200005) (lf 2483200005)) (lf 11289668610479358230546) (lf 999917878962176198) (lf 8523817079)) (node (node (lf 12013707411) (lf 117659824472116) (lf 12013707411) (lf 12013707411)) (lf 69823216607263) (lf 123709890928797) (lf 17249050849)) (node (node (lf 981886983952629915) (lf 15435915366) (lf 981886983952629915) (lf 981886983952629915)) (lf 118211393151111) (lf 1941701) (lf 3277117)) (node (lf 26940786663433) (lf 1712209) (lf 69826438291535) (lf 3457393))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (lf 12752142502) (lf 136904298930389) (lf 17114833147)) (node (node (lf 46732801122309) (lf 15033983072) (lf 46732801122309) (lf 46732801122309)) (lf 17248542897) (lf 69825498701911) (lf 3514795)) (node (node (lf 14966841503) (lf 139654083887216) (lf 14966841503) (lf 14966841503)) (lf 13490495625) (lf 131407143297191) (lf 3195211)) (node (lf 1417261) (lf 132505178595473) (lf 1657386792661942320) (lf 3391869))) (node (node (node (lf 79790579942186610048679940) (lf 12080021539) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 94905178124558541550665754) (lf 6376087579) (lf 9445872513900345131228)) (node (node (lf 117110136348821) (lf 123158724870216) (lf 117110136348821) (lf 117110136348821)) (lf 1613893) (lf 123710025162911) (lf 3522841)) (node (lf 1843345) (lf 6241787981) (lf 16174882985) (lf 3473751)) (node (lf 4228259887) (lf 14430150867) (lf 811091) (lf 92368640737296)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 11879702673) (lf 9003002018649834406036) (lf 8389566517)) (node (node (lf 43432789811215) (lf 123156577386536) (lf 43432789811215) (lf 43432789811215)) (lf 12685058205) (lf 68725718556749) (lf 141304359002353)) (node (node (lf 118757524668552) (lf 15772336214) (lf 118757524668552) (lf 118757524668552)) (lf 47833655336967) (lf 15101321425) (lf 3309875)) (node (lf 56627600613383) (lf 5302181903) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 13221568645) (lf 13221568645)) (lf 1532083) (lf 122060220809414) (lf 8523800663)) (node (node (lf 1220629) (lf 15772057652) (lf 1220629) (lf 1220629)) (lf 17114325179) (lf 139103053717661) (lf 9482770506747171700960)) (node (node (lf 10478164980977407000588) (lf 138553901154406) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8486466157489704943750) (lf 15906414757) (lf 3547567)) (node (lf 3288670217) (lf 53331750395977) (lf 140203907735783) (lf 3391859))) (node (node (node (lf 891803995215036551) (lf 13087522846) (lf 891803995215036551) (lf 891803995215036551)) (lf 12752142502) (lf 136903762026649) (lf 17114816699)) (node (node (lf 99516071190675) (lf 1597547) (lf 99516071190675) (lf 99516071190675)) (lf 2105533) (lf 69825498701855) (lf 3293449)) (node (lf 10671562897) (lf 1695949) (lf 1892553) (lf 3342667)) (node (lf 7315365933) (lf 8855446076609906966728) (lf 17248952497) (lf 3506557))) (node (node (node (lf 92919001325703) (lf 14227767331) (lf 92919001325703) (lf 92919001325703)) (lf 1548349) (lf 16846135515) (lf 9335178535360133824700)) (node (node (lf 7822230220957885309074) (lf 131954818023496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11953832472922519257092) (lf 122610245099679) (lf 3440925)) (node (lf 417827) (lf 7315628109) (lf 909419) (lf 3490139)) (node (lf 11879702695) (lf 14430134419) (lf 2056437) (lf 109960827043856)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 16174686381) (lf 1761367) (lf 16712114389)) (node (node (lf 927837191354310790) (lf 131952670539816) (lf 927837191354310790) (lf 927837191354310790)) (lf 16980091037) (lf 105181121517887267174711324) (lf 141304358969569)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 98530627489893313900199942) (lf 15101305041) (lf 3506485)) (node (lf 11342766215) (lf 14027448519) (lf 139104127393965) (lf 3342701))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 4094074901) (lf 119311441764505) (lf 17249018073)) (node (node (lf 46732801122323) (lf 139650057355316) (lf 46732801122323) (lf 46732801122323)) (lf 12819226783) (lf 9298167940976811344028) (lf 3227907)) (node (node (lf 14832345237) (lf 16643981419) (lf 14832345237) (lf 14832345237)) (lf 1477224663142154308) (lf 61029808136231) (lf 3211591)) (node (lf 792726454291169416) (lf 53331750363153) (lf 140203773452463) (lf 3424633))) (node (node (node (lf 40134925950983) (lf 123155906297886) (lf 40134925950983) (lf 40134925950983)) (lf 8120508441) (lf 136903761928345) (lf 68727329366077)) (node (node (lf 117110136283283) (lf 16643981379) (lf 117110136283283) (lf 117110136283283)) (lf 565315) (lf 69825364418639) (lf 3522833)) (node (lf 10537345169) (lf 1695939) (lf 16711999657) (lf 3391829)) (node (lf 11611185293) (lf 8855446076609906933904) (lf 958563) (lf 3408255))) (node (node (node (lf 92919001325701) (lf 876579) (lf 92919001325701) (lf 92919001325701)) (lf 68723570810925) (lf 1810525) (lf 14093884496544902529086)) (node (node (lf 47830433718291) (lf 117661971955796) (lf 47830433718291) (lf 47830433718291)) (lf 112713432342661) (lf 8265145767599913156766) (lf 3227943)) (node (lf 99517413531813) (lf 15906480325) (lf 1958123) (lf 3375457)) (node (lf 16040452263) (lf 51132995625029) (lf 2056419) (lf 126453501706256))))) (node (node (node (node (node (lf 548871) (lf 139647641436176) (lf 548871) (lf 548871)) (lf 62125695688745) (lf 12544308434414017740820) (lf 1728691)) (node (node (lf 24740957921293) (lf 17046683683) (lf 24740957921293) (lf 24740957921293)) (lf 12685107381) (lf 68725718605853) (lf 141304358756543)) (node (node (lf 10256524826167014998022) (lf 131955623329876) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 13758931077) (lf 1585320401457348688) (lf 3162411)) (node (lf 11342749829) (lf 8707854109071898083468) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 1409392645) (lf 136349643374616) (lf 1409392645) (lf 1409392645)) (lf 1466419) (lf 12618104419007622332438) (lf 2007253)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 9298010295745849426076) (lf 139103053766813) (lf 17249050873)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (lf 127008023060679) (lf 1892579) (lf 3326265)) (node (lf 1035923583082487942) (lf 13893165199) (lf 62129856897071) (lf 3375473))) (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 1098981675319574676) (lf 119311441666201) (lf 8389615675)) (node (node (lf 29139004465157) (lf 14362001475) (lf 29139004465157) (lf 29139004465157)) (lf 17114325151) (lf 69825498701915) (lf 3350935)) (node (node (lf 34636696838159) (lf 17047576702) (lf 34636696838159) (lf 34636696838159)) (lf 119311039013063) (lf 16040911047) (lf 3457353)) (node (lf 1925295) (lf 123709085573321) (lf 62129856946257) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 138549069316126) (lf 40133852274697) (lf 40133852274697)) (lf 4094124083) (lf 1794139) (lf 14020088513050138345532)) (node (node (lf 117108257235077) (lf 17047249022) (lf 117108257235077) (lf 117108257235077)) (lf 1630403) (lf 140202833862875) (lf 3326231)) (node (lf 1253521) (lf 1053962173398220994) (lf 2040009) (lf 3359063)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 1007715) (lf 83572547584016)))) (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 62125695639569) (lf 121510599237781) (lf 8121131093)) (node (node (lf 95118293049477) (lf 109962437656616) (lf 95118293049477) (lf 95118293049477)) (lf 139100906021045) (lf 68725987057741) (lf 1153061708313116862)) (node (node (lf 1261021641035644936) (lf 123159664394326) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 47834058006599) (lf 193520556802128) (lf 3309867)) (node (lf 810742502202318980) (lf 7449747535) (lf 16980517101) (lf 3359079))) (node (node (node (lf 4630683653) (lf 10469269532) (lf 4630683653) (lf 4630683653)) (lf 1482931) (lf 122060287959250) (lf 8121147495)) (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (lf 1432179320012783646) (lf 139103322218701) (lf 17249018097)) (node (node (lf 981886983818403986) (lf 15772467302) (lf 981886983818403986) (lf 981886983818403986)) (lf 127008023044231) (lf 1941669) (lf 3211583)) (node (lf 2751782921) (lf 53331750412361) (lf 69826438291503) (lf 3482023))) (node (node (node (lf 11208351879) (lf 92369580261406) (lf 11208351879) (lf 11208351879)) (lf 1556658) (lf 123709622493337) (lf 16980599003)) (node (node (lf 83417800140907063963435012) (lf 15435874371) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 2105535) (lf 53332690001951) (lf 3547567)) (node (node (lf 999903581552459918) (lf 138555109113976) (lf 999903581552459918) (lf 999903581552459918)) (lf 7969930299079227113608) (lf 1071983720075411622) (lf 3244363)) (node (lf 4094042157) (lf 123709085556937) (lf 1657386792527724592) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 548899) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685107355) (lf 104576584825608357357961242) (lf 9445872513900345131196)) (node (node (lf 117110136283269) (lf 126457259802696) (lf 117110136283269) (lf 117110136283269)) (lf 46734412161093) (lf 140202833862863) (lf 3277083)) (node (lf 1008893188419813520) (lf 7315529805) (lf 16711753897) (lf 3490135)) (node (lf 7449485359) (lf 14698586323) (lf 811059) (lf 98965710602256)))) (node (node (node (node (lf 1597575) (lf 109961363914776) (lf 1597575) (lf 1597575)) (lf 16174686383) (lf 9002984002601856041108) (lf 7852433461)) (node (node (lf 9961593105863934074886) (lf 126455112319016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16980091061) (lf 51132995575837) (lf 141304359002337)) (node (node (lf 17044376608787) (lf 131955757547606) (lf 17044376608787) (lf 17044376608787)) (lf 56629748359175) (lf 17248821471) (lf 3375413)) (node (lf 10846892702916925472774) (lf 7449862223) (lf 16980484301) (lf 3506535))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (lf 1466515) (lf 123709622509781) (lf 7986798679)) (node (node (lf 46730922074131) (lf 131953475846196) (lf 46730922074131) (lf 46730922074131)) (lf 1564847) (lf 139103053652125) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 139653412798566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1646665) (lf 1099008066618687652) (lf 3178821)) (node (lf 10920688686960707141640) (lf 62127843418185) (lf 140203907735759) (lf 3252619))) (node (node (node (lf 1122313) (lf 109961766567966) (lf 1122313) (lf 1122313)) (lf 3557105689) (lf 136904298930377) (lf 9372081034554964132026)) (node (node (lf 117108257235091) (lf 1925315) (lf 117108257235091) (lf 117108257235091)) (lf 2105521) (lf 69825364451415) (lf 3178765)) (node (lf 1302681) (lf 1679555) (lf 1892521) (lf 3359055)) (node (lf 11879686309) (lf 8265082710607389065360) (lf 9445818464107209818288) (lf 3539325))) (node (node (node (lf 110511187370119) (lf 14362001443) (lf 110511187370119) (lf 110511187370119)) (lf 33539064504349) (lf 16846151899) (lf 9445872510601273245884)) (node (node (lf 7822230220957683957892) (lf 136352864600136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11953868503918561476612) (lf 140202699579599) (lf 3522845)) (node (lf 811043) (lf 14832771277) (lf 876643) (lf 3178845)) (node (lf 16040468655) (lf 14698569875) (lf 2007267) (lf 116557896908816)))) (node (node (node (node (lf 872488965) (lf 126454038577176) (lf 872488965) (lf 872488965)) (lf 11879653521) (lf 52232641470535) (lf 16712114357)) (node (node (lf 10035244958226898321416) (lf 136350717116456) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 103915996946589) (lf 123709890978005) (lf 17249067257)) (node (node (lf 10404369013426366930962) (lf 126458870415456) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 98531217785703672605851654) (lf 17248821469) (lf 3522869)) (node (lf 15503532199) (lf 14966989007) (lf 9298240007368015970476) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3557072917) (lf 123709622509769) (lf 140754200461528)) (node (node (lf 29139004497941) (lf 13422362691) (lf 29139004497941) (lf 29139004497941)) (lf 17114325167) (lf 9298167940976811278492) (lf 3252619)) (node (node (lf 14832345229) (lf 16644923512) (lf 14832345229) (lf 14832345229)) (lf 1477220814650114056) (lf 13208400242012121219142) (lf 3227975)) (node (lf 10994736881380318609442) (lf 62127843385361) (lf 140203773255855) (lf 3449251))) (node (node (node (lf 13745036271621) (lf 126454441230366) (lf 13745036271621) (lf 13745036271621)) (lf 171527303921688) (lf 9150593986187843240136) (lf 68726792364093)) (node (node (lf 86321931657349) (lf 16644595832) (lf 86321931657349) (lf 86321931657349)) (lf 581699) (lf 52232641437727) (lf 3358995)) (node (lf 1286297) (lf 1794255) (lf 15503794345) (lf 3424597)) (node (lf 15906218149) (lf 8855446076609772716176) (lf 958547) (lf 3441023))) (node (node (node (lf 110511187370117) (lf 1925155) (lf 110511187370117) (lf 110511187370117)) (lf 68723570810909) (lf 53332555817045) (lf 14093884496544902398014)) (node (node (lf 47830836387863) (lf 123159530176596) (lf 47830836387863) (lf 47830836387863)) (lf 14295834821) (lf 9371954918371161129118) (lf 3309863)) (node (lf 95119098552453) (lf 13758931085) (lf 1925347) (lf 3408225)) (node (lf 16040583343) (lf 51132995510293) (lf 2056403) (lf 15771762704))))) (node (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (lf 26941055115281) (lf 102762974726246480931749908) (lf 1126034062429536434)) (node (node (lf 42333143965709) (lf 98967321215016) (lf 42333143965709) (lf 42333143965709)) (lf 12685107357) (lf 53332555767885) (lf 1153061709118554334)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 14295801989) (lf 193520556818524) (lf 3195179)) (node (lf 12148121765) (lf 1695823) (lf 62129722466349) (lf 3539297))) (node (node (node (lf 2483134469) (lf 138548666662936) (lf 2483134469) (lf 2483134469)) (lf 3959857203) (lf 12618104422856248573974) (lf 2007221)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 123709890928845) (lf 141304224686305)) (node (node (lf 120409073868947) (lf 138553498501216) (lf 120409073868947) (lf 120409073868947)) (lf 118210990497927) (lf 1859749) (lf 3359035)) (node (lf 1384489) (lf 16040845519) (lf 69826572574799) (lf 3408241))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (lf 1098977826827436180) (lf 136903762043033) (lf 8523833435)) (node (node (lf 46731190509573) (lf 14362894422) (lf 46731190509573) (lf 46731190509573)) (lf 1564861) (lf 53332690034719) (lf 3416479)) (node (node (lf 10551960982613777399822) (lf 136355548954736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 14564270279) (lf 16040911015) (lf 3490121)) (node (lf 1925307) (lf 132505178595529) (lf 1657386792662171728) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 139648580960286) (lf 40134926016521) (lf 40134926016521)) (lf 4228341811) (lf 6376104027) (lf 14020088509751603462204)) (node (node (lf 117110136316053) (lf 116561655005256) (lf 117110136316053) (lf 117110136316053)) (lf 1728707) (lf 123710025162959) (lf 3375385)) (node (lf 15100747921) (lf 1679437) (lf 2039977) (lf 3408215)) (node (lf 1433647) (lf 6107619411) (lf 1007699) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 11215841098488869093392) (lf 9003002018649834406084) (lf 8121131061)) (node (node (lf 918828892453707908) (lf 116559507521576) (lf 918828892453707908) (lf 918828892453707908)) (lf 139100906021021) (lf 53332555702301) (lf 1148555359906676926)) (node (node (lf 14563877013) (lf 126458199326806) (lf 14563877013) (lf 14563877013)) (lf 56630151028807) (lf 15101321437) (lf 3326251)) (node (lf 1368103) (lf 6375989319) (lf 16175177901) (lf 3408231))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 12550840499) (lf 118761685926086) (lf 8121147479)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 1564859) (lf 139103053717709) (lf 17249018081)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 7896134315035445444742) (lf 2007237) (lf 3309887)) (node (lf 3288670245) (lf 62127843434569) (lf 110620845065368920025317422) (lf 3506545))) (node (node (node (lf 13355835527) (lf 98966650126366) (lf 13355835527) (lf 13355835527)) (lf 1458342) (lf 136903762026697) (lf 16980598971)) (node (node (lf 83418980732527781374738436) (lf 15436636262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1548465) (lf 69825498701903) (lf 3383707)) (node (node (lf 10671595673) (lf 139654620758136) (lf 10671595673) (lf 10671595673)) (lf 647235) (lf 1974503) (lf 3260747)) (node (lf 7315267629) (lf 132505178579089) (lf 16175194349) (lf 3441021))) (node (node (node (lf 84122371432583) (lf 1597475) (lf 84122371432583) (lf 84122371432583)) (lf 16845889723) (lf 14967087323) (lf 9445872513900345000124)) (node (node (lf 6641530511650192507012) (lf 13422649416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 42336097181701) (lf 140202833862815) (lf 3326235)) (node (lf 303139) (lf 6241755205) (lf 1925227) (lf 3539287)) (node (lf 7449468967) (lf 14295916691) (lf 679987) (lf 9664225296)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 11879686313) (lf 9003002017000365523092) (lf 16980582645)) (node (node (lf 87420906365063) (lf 11275165736) (lf 87420906365063) (lf 87420906365063)) (lf 12684992669) (lf 68725718556701) (lf 17249067261)) (node (node (lf 32437673631771) (lf 136353804124246) (lf 32437673631771) (lf 32437673631771)) (lf 56630687948871) (lf 123709890961617) (lf 3391797)) (node (lf 11745435815) (lf 7449731087) (lf 16980484269) (lf 3178861))) (node (node (node (lf 11074183301) (lf 109961632350236) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 119311441764553) (lf 2039929)) (node (node (lf 29139004465171) (lf 136351522422836) (lf 29139004465171) (lf 29139004465171)) (lf 1564831) (lf 9298167940976811344076) (lf 3187075)) (node (node (lf 10478164998020038557708) (lf 16107044971) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 44535120453701) (lf 1892455) (lf 3227973)) (node (lf 97318121824421) (lf 62128917192781) (lf 140203907735727) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 116558836432926) (lf 13745036271623) (lf 13745036271623)) (lf 8120606761) (lf 123709622395033) (lf 2072701)) (node (node (lf 99516339626131) (lf 16107044931) (lf 99516339626131) (lf 99516339626131)) (lf 140750240579760) (lf 52232909938719) (lf 3326221)) (node (lf 1302673) (lf 1794253) (lf 16175128777) (lf 3178833)) (node (lf 15906250925) (lf 8855378520966094717072) (lf 974965) (lf 3359103))) (node (node (node (lf 84122371432581) (lf 15033172003) (lf 84122371432581) (lf 84122371432581)) (lf 68723570860085) (lf 14967070875) (lf 2089087)) (node (node (lf 7822230220957885309060) (lf 138551887888456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 117111747322053) (lf 122609976598687) (lf 3440927)) (node (lf 1351717) (lf 15906513101) (lf 1007723) (lf 3277149)) (node (lf 12819226791) (lf 8043744303020015894674) (lf 2007251) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 10201423896) (lf 1409359877) (lf 1409359877)) (lf 16174686377) (lf 12618104422856248672326) (lf 2072821)) (node (node (lf 10035389090457605750792) (lf 138549740404776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 139100905971885) (lf 139103322218715) (lf 17249067249)) (node (node (lf 10404369013426501148690) (lf 15033262176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 98531217821735768159698950) (lf 17248821465) (lf 3211577)) (node (lf 11745419399) (lf 16040730831) (lf 1957999) (lf 3244399))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 93091568025196665124454420) (lf 136904298930391) (lf 2056315)) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (lf 17114325151) (lf 9298167940976408625308) (lf 3260675)) (node (node (lf 121506572181645) (lf 16912449643) (lf 121506572181645) (lf 121506572181645)) (lf 1477224663142154248) (lf 13208400242012121219110) (lf 3375433)) (node (lf 1433773) (lf 62128917192721) (lf 8855513644349823500462) (lf 3473785))) (node (node (node (lf 40133852209157) (lf 15771877406) (lf 40133852209157) (lf 40133852209157)) (lf 171531867324440) (lf 8265118743802991411352) (lf 14020088513050675347548)) (node (node (lf 99516339658901) (lf 16912449603) (lf 99516339658901) (lf 99516339658901)) (lf 680003) (lf 69825364418591) (lf 3522835)) (node (lf 15100780697) (lf 1925327) (lf 2040049) (lf 3473749)) (node (lf 12684992653) (lf 1728595) (lf 1007735) (lf 3473791))) (node (node (node (lf 110512261243017) (lf 16107044899) (lf 110512261243017) (lf 110512261243017)) (lf 68723570745373) (lf 68725987057755) (lf 14093884496544365527102)) (node (node (lf 47830433718279) (lf 126458065109076) (lf 47830433718279) (lf 47830433718279)) (lf 117111478853765) (lf 1843297) (lf 3326247)) (node (lf 11611218085) (lf 15906611405) (lf 2056427) (lf 3440993)) (node (lf 16040452239) (lf 12544308438262509879364) (lf 2056371) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9224a9c311083d 0x932120c2410bf2 0x190433e4249845a 0x255e1f0842292ab) (w 0x256632f85e707fd 0xace15982bd0391 0x256e2f085e70cf9 0x108621385e10841)) (q (w 0x109e33a85f30ce1 0x912338c4cd0841 0x13d421546758526 0x257e3ec876492bb) (w 0xcf421089618e7e 0x1f343e549638622 0x197c4b3c77d12cb 0x25ae0fd825292d3))) (q (q (w 0x19ea4b6c2c30d12 0x1634335496f8b42 0x1b9a4b8c6210c9a 0x17bc211497392be) (w 0x17dc20849758bc6 0x192c33544118832 0xf8420144198c42 0x25e63ec87d692ef)) (q (w 0x198c33e897b8f92 0x25f6320863309be 0x25fe27383210861 0x260607682ff0829) (w 0x171c32f89650f4d 0x8d4119812c9307 0x19c607e8670930b 0x261e30e86231299)))) (q (q (q (w 0x2626493815910c9 0xac615882bb0391 0xaee229845b11cd 0xaec47a8451120d) (w 0x205422788168577 0x23aa15dc2bb104a 0x23d2227c45b08b2 0x113e227892508ae)) (q (w 0x209440a84551035 0x1f34378444f889e 0x1f643db46f18efa 0x1a5c337498b8fae) (w 0x39c209498d8c96 0x1d943ec8758931f 0x264e0ac88629323 0x1ef43794995924a))) (q (q (w 0x1a944a849978e32 0x1f1c3a549998d3a 0x5a40aa885a9337 0x267e325866e933b) (w 0x268614a86231319 0x1f5c4d1c7d90ef5 0x17c24d3c50b134b 0x10b2367c6cf0f62)) (q (w 0x1a5c4a747b189f2 0x1daa4ccc999129a 0x1a224d4c7930f5a 0x192c15c89ab8b66) (w 0x26be1628250935b 0x1d6a4d8c2c50499 0x26d63be89b38f9a 0x20544dbc5651049))))) (q (q (q (q (w 0x268e4d187649373 0x265c11f49bb8a0a 0x268c20f4997826e 0x1e0e3c28782937b) (w 0x18f24dfc325085d 0x1ef43ae49c18c2e 0x4dc20386f31387 0x1bce2f38678880f)) (q (w 0x26d428249c5883e 0x272617b840e938f 0x10c24e5c64b0cd9 0x18a44c749cd864e) (w 0x267e34a899e931f 0x14124e7c15d1055 0x20e2234c46b08d2 0x7224e8c83101ce))) (q (q (w 0x116c45b49d3842e 0x1bc428649d5914e 0x39c44341338266 0x1f643d249d7911e) (w 0x187430b88b893b3 0x27762c6842693b7 0x277e2fc85ff0cd9 0x278630b8621120d)) (q (w 0x242a4f1c6211151 0x278a4f2c8bb01ce 0x1de43a849e38c46 0x279e0de83510e1a) (w 0x27a63118617116d 0x27124f5c19b049d 0x621c9c393072e 0xa9c1264397864e)))) (q (q (q (w 0x27b614a866e938b 0x177420449ef8c46 0x1b1438744018802 0xae4126470f837a) (w 0x27ce0cd825093e3 0x8d412649f5856e 0x27e6319894e93ef 0x22a24fdc64f0391)) (q (w 0x27464e880df01c2 0x27f625986210825 0x1b924ffc22d0489 0x1f3438b46e58d8a) (w 0x237646e80188e2f 0x2806222845b122d 0x280447a844711d1 0x280e4da850c9403))) (q (q (w 0x942150c2a10489 0x280c2044a05832e 0x280e3c287608813 0x22b2503c489104d) (w 0xb941cb4a0982d2 0x282e0b488fc872f 0x10ba506c1691219 0x14543374a0f8c0a)) (q (w 0x284e3de87ba9423 0x1e3250ac9b30f71 0x18141274a178fb2 0x286e32684789433) (w 0x6f250ec2cd0499 0x27643eb470d8e1a 0x27661d185c08faf 0x11e250fc5f90cd5)))))) (q (q (q (q (q (w 0x18e2092c3f5024a 0x256c21143f5942a 0x214e42980189443 0xa8611686230541) (w 0x198a511c7bd0f9d 0xbf420a4a258922 0x28a623d8662944f 0x103a515c5df0cc5)) (q (w 0x28be2578a2d8602 0x16bc1a8899b0f39 0x28c63de87689337 0x28d620f8a338fba) (w 0x1dfc3a1c7bd0e85 0x142c51cc33f146f 0x28f632586869477 0x1aea51fc0670fc9))) (q (q (w 0x1cd417a4a418f6a 0x290e1a887490d6e 0x2916146829f0391 0xd440058a410e99) (w 0x25a64b485029483 0x1b1e36387cb0cc5 0x14343e5c9670cc5 0x2926265841e948f)) (q (w 0x129423c4a4b8c66 0x61c12141238246 0xa8c0e44a4d8392 0x269433e428f851e) (w 0x1b0e36286c28547 0x140a362c2330c0d 0x29463f08a4f8f06 0xbca529c7850ed9)))) (q (q (q (w 0x1d2439ac6b70e6a 0x35c1504a5586a2 0x295e11981c881af 0x203a52cc6410cbd) (w 0x8b43034a5b8492 0x122c064840294bb 0x19043314a5f8c2a 0x298e4b3850c94c3)) (q (w 0x141a4dec9bd0a0d 0x1f3c32f4a65936a 0x1d76201875d0d92 0x141a533c3b90a19) (w 0x194c0e447cb8f96 0x29ae3c2874694d3 0x142a375c6cd0dd5 0x2fc4184a6d877e))) (q (q (w 0x29c64e187ce94df 0x29ce33185e70805 0x1b2436587cf0ec2 0x2a364c7190e36) (w 0x1b2235dc6bd0d76 0x264452446bd8c22 0x1b261f086330806 0x7ce0fb81f305ad)) (q (w 0x1622365c3710cbd 0xd443a486b70f2e 0x68452b824c8e33 0x292611682428ec3) (w 0xcfa381c6cd0e05 0x29de0348a758772 0x2922366c6cd0e39 0x28dc286471d830e))))) (q (q (q (q (w 0x29ee1dc833a94f3 0xd42384c7090379 0xa140e4474d8e9a 0xa7414581c894fb) (w 0x29fe2f386628517 0x1e043d5c7ad0f55 0x2a0e28685cd1503 0x1d12542c1d90489)) (q (w 0x30c53747458f5a 0xee41df87f294df 0x2a262cb8672950f 0x1ba2545c5e90cf9) (w 0x1ad400546e99366 0x122c20146b78d6e 0x1ad2547c847151b 0x141a35ac00b0e6a))) (q (q (w 0xae434447358916 0x2a4e15382489523 0x100a534c57f14d1 0xadc1244a958dd2) (w 0x2a661628248952f 0x192c3444a9b909a 0x2cc23d8412953b 0x2a86162868e953f)) (q (w 0x142a551c5f90499 0x1042552c4211346 0xbf42074aa7860e 0x224426588a09553) (w 0xfbc11a86069557 0x185424586c8955b 0xfde1fb86068d93 0x104a364c0c90d91)))) (q (q (q (w 0x1af411f4aaf8966 0x184c13e87ca9563 0x2ad60aa88589567 0x198255bc3eb0859) (w 0x29f255cc58504f6 0x1f5c2e44a7d8522 0x2aee2d482050cf2 0x198a55ec3eb0829)) (q (w 0x125c4bb8a7194e2 0x2afe309827d0192 0x3f412882b7109d 0x14f42f286829583) (w 0x1fb2561c5a10d07 0x1cfc19f83bd02d6 0x2b0421287650fb2 0xf84188855f116a))) (q (q (w 0x112c45588a90c6a 0x1abc034863d087e 0x2b0612a88af114e 0x2b1653e871d0391) (w 0x2b1e18884df0841 0x14f20c5c18b1491 0x2b2e2128ac98bd6 0x2b04566c22d049d)) (q (w 0x25da560c5650c32 0x18f2567c0bf092e 0x10fc31e4ad18c3a 0x25ce4b9810c95a7) (w 0x100a56ac3bd067d 0x190424b8a7194e2 0x168433c4ad78c22 0x2b6e116824a95b3))))))) (q (q (q (q (q (q (w 0x28a56ec4970805 0x24447a880107a2 0x52402a806900c6 0x1ef437386f7021a) (w 0x2463b287690fb2 0x52608b811913cd 0x72237bc7d70b95 0x2b7e15782b5030e)) (q (w 0x18a4570ca49127a 0x2b8e12d8255116e 0x432572c6f70cf1 0x2b3445b46e98dd2) (w 0x96c12a8ac115cf 0x2ba63de87dc9583 0x18f2048c09112ad 0x1abc575c61b0896))) (q (q (w 0x2bbe2fc824a95db 0x1012578c5bb0391 0x2b4a579c0bf0dd2 0x2bde30e8af58d5e) (w 0x954560855115cd 0x2bd44554ac184b6 0x7dc1578ac495cf 0x2b4c4898ac58492)) (q (w 0x1c0c0da4af98d5e 0x186457c8ae695f7 0x932573cac104aa 0x138c2154af983ee) (w 0xfcc2174afd87e2 0x22dc49e8ac495ff 0xae4274868a958b 0x10cc288842e9603)))) (q (q (q (w 0x22dc3138ac49607 0x2b0412d825515ce 0x1ef43ee8954958b 0x18a448389570ed2) (w 0x2b8a573c633130e 0x95445b81f714fa 0x241a571c25b127a 0x7540598ae30122)) (q (w 0x2b9c524824503b6 0x72407e863309be 0xabc53e8863129e 0xa9c0fb82b70572) (w 0x95445b822d127a 0x2644201409184b6 0x24412441db92ae 0x2b0412d8255116e))) (q (q (w 0x18c3f94091958a 0x1844567499180d2 0x2b8e1168af8959f 0x2b9e14a894114f9) (w 0x2b8c57cc5510349 0xd8c1fb4ae3834e 0x61c29381c90afe 0x18f4225822d1492)) (q (w 0xfda293c6af0c3a 0x29f42bf83630afa 0x67c12482af0a4e 0x112c5718013002a) (w 0x106c30e822d0c7a 0x1e143ca43f78d5e 0x2b8e3b685430a4f 0x22ec07e8ac70b42))))) (q (q (q (q (w 0x18d415b82b9109e 0x3f45794ac78622 0x5641758611109e 0xa6441885351172) (w 0x7240ec829703c2 0x2b1c12686030466 0xf84034855f116a 0x112c22a88a9114e)) (q (w 0x22cc357818f0c7a 0x2bce12a81a3115e 0x125c3ec87590805 0x20c43b2ca6f0eca) (w 0x3f426f82970846 0xf8442788bb0392 0x22a415b82b9055e 0x182430d89db049a))) (q (q (w 0x22bc31a8af30bf2 0x2bce12a88b30346 0x22a41f0876512ad 0x1d9641886090c36) (w 0xa1e14382970391 0x130426f868b1175 0x2bcc0d38af8852f 0x29bc4b94af387ee)) (q (w 0x112c26f88a912ae 0x3f4031863d1176 0x213c3f68617153a 0x5640b58635054a) (w 0x7dc0d088af02c6 0x2bcc0df81c303f6 0x25ce1fb86af04aa 0x229c4b182eb0a69)))) (q (q (q (w 0x18c22a81d503ae 0xa5c31e81c901fa 0x180c119884f0fda 0x5640b585ff0bf2) (w 0x22cc35782d7049a 0x157c45a4063915e 0x18f422a88a7158e 0x22ea14bc6af04aa)) (q (w 0x58c15c876509be 0x213c07e829713b6 0x22bc31a8063056e 0x1abc0f98255031e) (w 0xa5e54a810c80c7 0xfdc4b9855100c5 0xfde293874680c7 0x2b0456280630121))) (q (q (w 0x24615c824880c7 0x922293c051049d 0x17ac2a04765856a 0x25ce30c863c92c7) (w 0x7dc0d24a9588aa 0x181450c824d03ef 0x93429381f69583 0x29f20fbc42f049e)) (q (w 0x20845248ac58eca 0x1a242cf8542958f 0x9343e685ff0f1e 0x20a44bb82b90eb6) (w 0x18d41888ad7092e 0x58c403475b87c2 0x107a3adc75b15e7 0x20a426f85a115c6)))))) (q (q (q (q (q (w 0x18d415b82b91012 0x2c160b587e495c7 0x1f6439f833f077a 0x2a744144b078f1a) (w 0x2c1c2a1859f0b42 0x8e43ad882715c6 0x6c4563880f047a 0x113c18881770352)) (q (w 0xf8431a84ff0c6e 0x112c40b8ad31032 0x1a320d8c6af0c7a 0x167c2d088290a22) (w 0x6d40338b048473 0x150c3c687d90e02 0x18d41888ae30472 0x8f62f2853c8473))) (q (q (w 0x1e143ee87951585 0x107c3b4876d0f7a 0xae4404882909be 0x1c0631a82a7056e) (w 0x296a3adc18f04a1 0x1d6c11c81b10c2a 0xc442af88230e02 0xf8427f8637089e)) (q (w 0x112c40b8ad31032 0x6c635786190c7a 0x23e211cc4970cc5 0x2ba43c847018aca) (w 0x1db63208ae48ed3 0x25223c6c7ad0f25 0x50c09a47938abe 0x1eb635789728287)))) (q (q (q (w 0x6c44b9c45912e5 0x18f20d8c6af00c6 0x1abc4b94ac38c36 0x18c0d8881d12e7) (w 0x167c185854c8363 0x10bc2a4824e958f 0x2b962ff824495c7 0x6c2574c1a10495)) (q (w 0x288c3dd41b18aa2 0x19043ddc6390cc6 0x20845624a238c16 0x2c164128257101e) (w 0x1084583c95f0f6d 0x18e2584c3110c72 0x95c52d4b0b9316 0x2c1c2114a5b856a))) (q (q (w 0x9c2586c3e10c72 0xae412541218242 0x18ac585895484e3 0x724313871c961f) (w 0x203c52d8821055e 0x14642164a5b84ae 0x2c4e21a8ab69623 0x296e4128b0514b5)) (q (w 0x2c1601780310481 0x922580c6a11601 0x209412b880f14b6 0x100a52dc1b100c6) (w 0x14d250ac639142a 0x16343364b158b02 0x24142d088fe962f 0x1e143e086389633))))) (q (q (q (q (w 0xfd456e47478e8e 0x2c1e58386389637 0x1052586c62f1619 0x18345864b1d81ce) (w 0x2c3626f8b0c963f 0x2c862fa8603048d 0x2c8e31483eb1639 0x522361c6c30015)) (q (w 0x21609a8137010a 0x2a42592c4e90861 0x68c1274b278be6 0x252c10688049653) (w 0x2cb618885429657 0x7224b6c64b12d9 0xa7c1468b2f8eca 0x2cbe3278b2e851b))) (q (q (w 0x2c6a583cb07083d 0x91a58dc60d07c2 0x13a42164a85950a 0x2cce15382509663) (w 0x18bc58d4b35831e 0x2cde153824a9637 0x92259cc28d0489 0x29f45264b3b8566)) (q (w 0x20841248765055e 0x8344114a4d845a 0x189c5264b3d8fca 0x2912526c16904b6) (w 0x1a224b6c22d12da 0x1abc31e4b3f94d2 0x8344a44b418c3a 0x8344824b439006)))) (q (q (q (w 0x8344a34b458fea 0xb5c0b586b11002 0x24f456246b18402 0x189c57086b0968f) (w 0x3f437446b1968e 0x240c42f8acf017e 0x2b9c41088411226 0x1fca374c29314fa)) (q (w 0x2be2567c8f3041a 0x9140b180f10026 0x112c15b86e90316 0x2d0456982490eca) (w 0x1ac430e86af159a 0x296c0d981a7045a 0x1e420c5ca4d02d2 0xa240e441b38f7a))) (q (q (w 0x187c336444b8532 0x1ba63058b0e8d63 0x2b723c8c4df109d 0xa923dec6150192) (w 0x1a22152c1bf0386 0x7840e44a4d8bfe 0xf840ed4a5b855e 0x2b86019841483b7)) (q (w 0x63c57cc2b704a1 0x2d063208abe961f 0x2b4a37cc7330df1 0x96c45b4b478c32) (w 0x9544124b49901e 0x2d265a48b4b84ae 0x62c0b48063101d 0x62c2af8b4880c7)))))))) (q (q (q (q (q (q (q (w 0x6c40b58b3d02d2 0x18c12a818b1692 0x18bc4fc406382d2 0x1a2c2db8a688317) (w 0x17ec29a41b18d1a 0x19562bf86548bf7 0xcca2e0c57b0b81 0x15ec2df433385ca)) (q (w 0xcc617283308b7f 0xc22197c2e5065d 0x10f44bf430985c6 0x16762bc859c92ff) (w 0x2c8a4ecc57b13b1 0x37c33a49f98876 0x162e2b8858a8ceb 0x6522c4c5710b11))) (q (q (w 0x5cc115419582e2 0xbd616d82f48457 0xc6a179c2db05e5 0xb7418f431b85ba) (w 0xc7616e831c863f 0x16ba2d8c5730b61 0x15d429145af8ae6 0x2c763148b1c8a47)) (q (w 0x2b724a9c63512a5 0x18ac5114add8c22 0x2c363068b0c9447 0x2aca1c9c4db0725) (w 0x18443ae4ab38922 0x2c2631a8b088ebb 0x2a341c6310d05 0x1ae400546c18d82)))) (q (q (q (w 0x2e35f800a8d73 0x2a235fc6dd0151 0x1c140de40a98dbe 0x1b7e38381bc8dbb) (w 0x8aa0dec70b0379 0x1c9c135422b8e26 0x1c163a4835084d7 0xd42383c74b06a1)) (q (w 0x1d441a8470b8e9e 0xd463a983508e27 0x11b21ccc7550731 0x1dcc23647278ee2) (w 0x1d263c4852288db 0x17c2291c78b0a45 0x1f6435f45f18f66 0x9ae3ec826a8d7f))) (q (q (w 0x1c9a1ccc7d90731 0x1f342f847278f9a 0x11b63c2846c8be3 0x1b6a37ac7330de9) (w 0x1ccc05446db8e66 0x1b763e286dc8153 0x1ae2382c7c50e09 0x1f1c36f46b98f8e)) (q (w 0x1c1e3e387068dbf 0x1c8237dc7b50df5 0x1ed439b47218f6a 0x1cde3da873c8e67) (w 0x1e8239ec7b50e91 0x1e8c39c47498f46 0x2e3d1800a8e73 0x1c2a0dec7a30379))))) (q (q (q (q (w 0x1de4369470b8f46 0x1b063bc86c08da7 0x1b62389c7790e25 0x1cc437746d98e62) (w 0x1bfe39886fe8ddf 0x1c9236bc7310dad 0x235400c47258e62 0xd6e1ad80188e63)) (q (w 0x62173c2e70031 0x21bc00c42e385c6 0x1d3e46980188e97 0x6216cc2d90031) (w 0xba400c42e585ca 0xd561aa801885d3 0x621b0c3610031 0x22fc00c47519116))) (q (q (w 0x1d5646180188ea7 0x623b8c8e10031 0x236400c477391ca 0x1e1646380188ef3) (w 0x623c4c8cf0031 0x232c00c478b9026 0x1e8e45280188f43 0x623d9c7f10031)) (q (w 0x5c1b24019906a 0x460088364802f 0x148a00ac01506c9 0x5d439e436582ea) (w 0x1cf63b082508a47 0x23721c9c6330725 0x24f40088015002e 0x1ed60f0866e8ec3)))) (q (q (q (w 0x1f160c18231048d 0x1d423e3c2b30499 0x22ba3e6c0d501ca 0x1aea3ecc8a70622) (w 0x108c21083e90626 0x22d42d088ae8fe3 0x20d60c082469027 0xb9a437c62f12ad)) (q (w 0x1afa445ca190336 0x90a35fc229022a 0xf8c52048a5806e 0x29e41a048bf87ca) (w 0x19bc0eb89fa9187 0x10e431e48c7884e 0x192c34548cb8c36 0x86410981c8919f))) (q (q (w 0xec41db83508427 0x234e26385068433 0x1a1a090c22f0241 0x48a117c59f0982) (w 0x48e32684f307e2 0x1e6638987990b15 0xd4246ac3710801 0x14342858487099e)) (q (w 0x269428348d98432 0x239615b824c91c3 0x141a4fdc47d07fd 0x219a520c47d098a) (w 0x234a591c2b70572 0x256c20148d388fa 0x1df43bd89b312f2 0x13c43b04b4d8a0e)))))) (q (q (q (q (q (w 0x2a7446783a7169f 0x236652088d896a3 0x13e45a9c2bf119d 0xdf40474b558d2e) (w 0xdf6191834c811f 0x25725abc37f0cdd 0x12843b0495d8642 0x192c4e5866f06fe)) (q (w 0x2d6e25789c896b3 0x251400880150ee5 0x2d7e34b88ce96bb 0x19f25b0c3b70a19) (w 0x1ca41404b638552 0x1ca615c868e8503 0x104a5b2c5770cbd 0x19143314b67886e))) (q (q (w 0x260213cc27916d3 0x7b433d49818c52 0xb6c1ff4b6b83d6 0x7b43404b6d85be) (w 0x1a5c4e541eb83d6 0x2dc62c982b296df 0xf043abc7050ead 0x2dce192842a8783)) (q (w 0x2dd61f584370859 0x199a5b2c57116c9 0x1142a04b77839a 0xe3c1ca853c96f3) (w 0xa541498846871f 0x188c14a89fe872b 0x2de60218b7896f7 0x2df631182951491)))) (q (q (q (w 0x2d9a5bfc2b905ad 0x15cc33c4b6787d6 0x16cc3464b818aee 0x2e161f584169707) (w 0xd025c3c03b05c5 0x73c5bb4b898776 0xfac21b89be96ef 0x2e3626986e89717)) (q (w 0x105a5c7ca6b0f81 0x19f25c8c3eb01d6 0x13042184b93854e 0x2e5e302842c972b) (w 0x12f23cfc79f0b5d 0x1efa5ccc41506f2 0xdb44ac4b9b8f1a 0x543c24b9d86d2))) (q (q (w 0x2e7e48980170022 0xb5a5d0c2b505ad 0x28dc1a04ba3856e 0x289a5d2c50b146f) (w 0x10ba5d3c62901b6 0xfac2174ba9864e 0x2eb61f584329757 0x19fa5d7ca390a19)) (q (w 0x1da433fc6810bbe 0x1a7c15981b08d03 0x8541598b3e8363 0x27fa3b4c69f0436) (w 0x2cfe314829301d6 0x2dca5d8c9790cf9 0x10c25b9c43707d6 0x193c3364bb38616))))) (q (q (q (q (w 0x23864708954976b 0x2ede43284d312a1 0x1f2a5dcc5930cd9 0x1c4a5ddc4d30c82) (w 0x1d325dec4cf098a 0x2d325dfc4cf098a 0x27ea5e0c48b017e 0x5c5ae49fb87c6)) (q (w 0x10e42094b5d928a 0x1a444e54bc387d6 0x2f1e1d1868e978b 0x7225e4c4890a0d) (w 0x1fd25e5c21b042a 0xcb42174bcd8776 0x2f463be8504979f 0x6251bca370a05))) (q (q (w 0x1432075c0eb01da 0x2a042844bd38432 0x26025ebc5cd17ab 0x36c0754bd987d6) (w 0x2f6e06d841481d7 0x2f7628389b50805 0x16fa452c8a50489 0x2d5c5e24bdf83fa)) (q (w 0x2f861f982e696af 0x2f8e28389a50cf1 0x19e25f2c5a10c62 0x12bc20c4be78c82) (w 0x1945c445918b22 0x2fa65b688c09713 0xc6a1c7c38f0a15 0xe2429e431b808e)))) (q (q (q (w 0xe3e1c78beb871a 0xb7416d833b1179 0x2fbe268850a97db 0x10aa5f8c1970495) (w 0x167c29f4bf389e2 0x198c31f85e50d1e 0x1ee43db8965142e 0x1eea5fac62d0c72)) (q (w 0x18e23ddc5e10bce 0x1dfc2ef8bf79426 0xcc25fcc5070f96 0x18f25fdc5450746) (w 0xee42814bfd888e 0x12fc1ab84ba97ff 0x12fe3c187c08977 0x37c1504c018a0e))) (q (q (w 0x30161dd850a9807 0x260e2d086411305 0x18f24e0c6a31381 0x186c20a469b8d36) (w 0x28561f08a14980f 0x2842604c32515fd 0x1243a84a118a1e 0x303622c89c09817)) (q (w 0x28aa607c7ab0b8d 0x1ee450186390fa6 0x2cd433d4a2b9366 0xc4432085a10a86) (w 0x1da62d987689823 0x304e12685f90c79 0x2d1a60ac04b0661 0x8d46054c178d5e))))))) (q (q (q (q (q (q (w 0x306613d87089817 0x18f260dc6cd047d 0xc4451d4c1d8d3a 0x44c02a833c983f) (w 0x1dfc44a87430622 0x11ec17585070aa2 0x3086603861b0826 0x2234089834b180d)) (q (w 0xd2e0b488931842 0x198c610c9670a11 0x190413e83bf1847 0x1fac44f889b0c26) (w 0x1a9435688a1105e 0x309660e815d02ca 0x309e12780490225 0xd2c30283ef0ea2))) (q (q (w 0x44c60589ae8697 0x1334555884d1362 0x302e20d81691126 0xb941d0846f002d) (w 0x44c217842d0096 0x2f0c1f58c0706f2 0x186c44c834b1122 0x302c55b88908697)) (q (w 0x2ada1a5c34b0982 0xcc6034c0b8982 0x21344d881130c0a 0x302c4488aab099a) (w 0x30a61a581691126 0x30ae1a58307180d 0x30b628389a30845 0x225431a83111379)))) (q (q (q (w 0x11ec2b28551111a 0x5a444983070822 0x30ac1ef8c290696 0x301c01981129853) (w 0xd2c614889107d6 0x224c6128ac28697 0x4b2561c61b02d2 0x1a3c0a685bf06ba)) (q (w 0x8cc026819f0346 0x26c416289af0bfe 0x1334426863d0d32 0x130460588911556) (w 0x1f3430d81691126 0x1361a580e101aa 0x186c0cfc6a50c79 0x224c5618491113e))) (q (q (w 0xd2c070882f02d2 0x10bc448404d809a 0x18e419d862f0616 0x142c3bf8a130e86) (w 0xbac17e888d0776 0xd2e307847b081e 0x225445089ad113d 0x177c316862b1566)) (q (w 0x141c3bf8a130c72 0x10b444846998c1e 0x1a623e6c4c1099a 0x5943f587cd0696) (w 0x554426815d105e 0x10bc2a28a9c8697 0x2254450889f0572 0x18b43158ab31122))))) (q (q (q (q (w 0x284c31c85df0c5e 0x226c1df850b0efe 0x5943f587cd0696 0x2134307815d105e) (w 0xb1c337434b82aa 0x11ec248824d113e 0x18e43e087830a0e 0xfac448862f099a)) (q (w 0x21341a585fd0c0a 0x183c0ae882f02aa 0x124413e8bf88697 0x18843e6889f0a8b) (w 0x15124d6c60f0bee 0x12fc28545458c1e 0x18ac1df8ac38c72 0x1a5c35488a11136))) (q (q (w 0x183c3e68545113e 0x302e302824c980f 0x26b41a582cd180e 0x5943f5815d105e) (w 0x19b21a5c155109a 0x17445b749ad8b2e 0x2a742db844b05ae 0x301e3208ab28ba3)) (q (w 0x1b1c3ed4c2989a6 0x124413e89550c82 0x30be2cb84269857 0x2272618c4bf0c71) (w 0x5a4449804d0696 0x1ef42f38ab2809b 0x1f2a1a5c15d105e 0x18543de827d0bce)))) (q (q (q (w 0x1224283877d1366 0xd2e4d9834a9867 0x30d624485070efa 0x21343de83df0f99) (w 0x30de0ae8155105e 0x1f344e685571581 0x55442684cd1122 0xefc446889b0982)) (q (w 0x26cc3be850d0776 0x224c2448c35186e 0x155e026888f02d2 0x21342698b5f1141) (w 0x6924e6c4c102aa 0x30d602881fb0a96 0x18e261cc6971539 0x26cc5098a5f0bc2))) (q (q (w 0x1cd461dc77d0efe 0x273430a815d105e 0x5a42ab889f1126 0x2b0a2abc04d111e) (w 0x5943f549cd8772 0x30722abc557187b 0x26cc61b4c3f9546 0x222446c877d184a)) (q (w 0x1864356889b112e 0x30fc24488a11826 0x67e30b819e9827 0x97c3928c13113e) (w 0x224c0838557113a 0x155e026888f02d2 0x324609c48b1699 0x18540ae882f184b)))))) (q (q (q (q (q (w 0xadc450884d09a6 0x224c2ab82a70572 0x136026888f02d2 0x10ba2abc6d70431) (w 0x186460e46d79432 0x30fe03a82e6986f 0xcc2620c6270ce9 0x31162168c438742)) (q (w 0xc3c29e4c47885e 0x19fa625c5a31893 0x2a042864c4d8b42 0x16844504c4f8b96) (w 0x314e618873498a3 0x13462ac091110d 0x31660aa884c98af 0x298444f4c5b89a6))) (q (q (w 0x44a530c273052a 0x2552582c0e3160a 0x914311889f1526 0x2c143a880d30462) (w 0x1dec4b2897914c2 0x122c62d87350efa 0x1432582c62b0c1a 0x317e1dd8c5d9862)) (q (w 0x1bc03a87eb111a 0x1be315860d0226 0x2cc3068a931699 0x316c2458b0500de) (w 0x20bc4478c571142 0x224c026888702ba 0x16a45f1406f82d2 0x9fc2c18709177a)))) (q (q (q (w 0x259413c86630cbe 0x190424588d90efa 0x298405989fe960b 0x17844d989650806) (w 0x21a446c8b050efa 0x184424588971112 0x29862af889a91b3 0x187460e88a111b2)) (q (w 0x1a9456848d9911e 0x1c9439088d9113e 0x1bc44e82610e46 0x224c083815d105e) (w 0x1be026888702d2 0x13444388990519 0x19b42998b1c84c3 0x91412085ff0c0a))) (q (q (w 0x1bc31480e704c2 0x27fa130c04d110e 0x2366314828d81ce 0x2b46026888700de) (w 0xfbc1238c27170d 0x2ef64c784110c0a 0x39c1308ad10cd2 0x134443806f0c52)) (q (w 0x1814169824484c3 0x181a334c62901ce 0x39c11682470a52 0xde425e84730c52) (w 0x5a4130815d163a 0x221c0378669131e 0x179c6164529809a 0x8bc29e46698f96))))) (q (q (q (q (w 0x2fe2117c31112a6 0x315e139898f8c16 0xfac3d8884d0f9a 0x14a4314863d113a) (w 0x221c0378261113e 0x1ec60b48893009a 0x5a444984cd1535 0x22445fc804d110e)) (q (w 0x98444f860b0f62 0x18a4294863d113a 0x224c026888700de 0x14323d8c27302d2) (w 0x54c3f587cd8776 0x1f4c3c18bbb109a 0x1ec445086410cc6 0x98444f860b04e6))) (q (q (w 0x18a4294863d113a 0x224c026888700de 0x11ec5de426182d2 0x221c037862901ce) (w 0x9845684529809a 0x1d408942618a52 0x26045d387510a53 0x134443806f01ce)) (q (w 0x44a3d8c261111a 0x91c29487510062 0x22343d8860507de 0x1bc073862904c2) (w 0x20ba018c04d110e 0x1224245889f0542 0x224c0188451111e 0x298c333404d82d2)))) (q (q (q (w 0x100c01686b880df 0x9744d9871f07fe 0x141c08081030efa 0x55442684cd185a) (w 0x1834083888910d2 0x18bc228888f07c2 0x227411b84451122 0x5a4449803108b6)) (q (w 0x136018810f009a 0x224444984cd18b1 0x26cc52f4261888a 0x574283882f0efa) (w 0x22441f0889304c2 0x221c228888f088a 0xa860ae882e84c3 0x223c02682610916))) (q (q (w 0xc40b4889308a2 0x221c0878b7a809b 0x256c3be89b314be 0xee4285877b12f2) (w 0xa9c15b884d09a6 0x19f2130c2b91142 0x18ac31c85298bb2 0x9844478453113a)) (q (w 0x1dec3bf89791426 0x213445084d30a16 0xee415382b70572 0x1dec2ec8bb084c3) (w 0x1ae61dc850b139a 0x1c7e44389d716f5 0x2aaa3d8c62f1399 0x183c3d884c116be))))))))) (q (q (q (q (q (q (q (q (w 0x10ec44e88910e3e 0x1ec613083f908a6 0x30d461c8c5b1141 0x140a4c0c4c10866) (w 0x221c30289811876 0x11741248251049a 0x9841dc86370c1a 0x22343d8888f0916)) (q (w 0x233c55549819126 0x26cc3be85030982 0xf84124888714be 0x227422386a51122) (w 0x1ec4447848b1302 0xc40ae882f04c2 0x224c026888d0772 0x1304345426182d2))) (q (q (w 0x1df445085030d3a 0x2afc4d9863f0c82 0x1ec61f084910f7a 0x1ec44c0c249110d) (w 0x114c44784471122 0x22843198b048f63 0x1c8430887b10572 0x224444787230e4a)) (q (w 0x18dc223845304be 0x41c44b888910d2 0x13444683b90062 0x5a44498261113e) (w 0x18ac26986b884bf 0xadc15c884d1142 0x9f44c046b9854e 0x284c31c85df0cc6)))) (q (q (q (w 0x182c3be877f12ca 0x97c44e86b90a1a 0x13444683b90922 0x5a44498261113e) (w 0x18e425f850284bf 0x2252130c62f099a 0x257c4a984bf8aa2 0x97c15046b98ef6)) (q (w 0x1c861dd8c3c84bf 0x183c3f583bb1585 0x157c44e871f02ca 0x182c561471f87f2) (w 0x157c44e871f113e 0x2244317845d0e42 0x97c44d855f113a 0x224c018804d111a))) (q (q (w 0x18a4122404d82d2 0x1c7e4b1895288bb 0x9444af8a17031e 0x1ba431c82a70f6e) (w 0x1c86188862f0c16 0x20bc443848b0d31 0x1aa4087815d16f6 0x1ba234cc55f113a)) (q (w 0xd2c3dc4725854e 0x1c9412488870c72 0x223c3068699113e 0x226c2af889d0876) (w 0xb5c1398bf88697 0x8cc44f8bcb0912 0x1a7c1268aa30ba2 0x1a6630688990572))))) (q (q (q (q (w 0x1a64450862b0695 0x2274026843b111e 0xc412f889b0abe 0x288a018c1691126) (w 0x17fc126404d84e6 0x1a7c34cc68b0697 0x130462d88a10572 0x224c12f889b0062)) (q (w 0x257c4ab403182d2 0x1c96296866c84bf 0x1a243d8c1fb04a1 0x2606600863892c7) (w 0x25aa4ebc63312a9 0xbf4208496b83fa 0x2a6e465889094c7 0x203412c8b3f110d))) (q (q (w 0x29341384abf8062 0x2b460d085bb149b 0x14fa54dca9b111d 0x1794344859f0eb6) (w 0x1d6e50b863f0bbe 0xc5407c86bb1831 0x28ec08680a10052 0x172c0328b890b4a)) (q (w 0x584100884d0fd6 0x8ec16b882f02a2 0x1f2c139827704fa 0x21a430982b90eb6) (w 0xc440688971112 0x1bac3bd8551112a 0x1dfc3a187870db6 0xee428187810f56)))) (q (q (q (w 0x226c34e8565111a 0x7cc13840f98abe 0x17fc12181d514d2 0x8042e5859f0d12) (w 0x1e043d583b905ae 0x279c2cf8c4883ab 0x179432186450d12 0x16142c1863f0bbe)) (q (w 0x29f4333866303ce 0x21a444c81d504e6 0x154444a88971112 0x1dec50b877d12ca) (w 0x159444683b90a06 0x18642af889b0d3a 0x3e615c80f9110e 0x177430889531535))) (q (q (w 0x2a940848a3a83ab 0x223c46588910622 0x257c0ea80f90912 0x22341dc850b0ef6) (w 0x15442b2889b112a 0xc4406869d0abe 0x223c55f882e81f3 0x3152084c4890922)) (q (w 0x3e40eac89d04b2 0x263207cc031101a 0x30e211dc29b0966 0xa6422582b30f62) (w 0x8042e4475b9132 0x1a5c61c82d70b3e 0x17262c0889b0572 0x1eac2e48b710ba1)))))) (q (q (q (q (q (w 0x263423d85070f02 0x226430b875b178a 0x75407c889f0d2e 0x141a07cc031101a) (w 0x11ec31f81d58546 0x2b7c12445c98cda 0x221c44c8b7d0eb7 0x2a6e018880d04b2)) (q (w 0x227c30581091301 0x3e4450862b1536 0x168425f4109913a 0x19045f1855f1136) (w 0x2a6e07c88a10212 0x2a6c55fc631097d 0x2a6e07c88a10212 0x100a530c5a114c1))) (q (q (w 0x8b444788870186 0xc44448824b1196 0x14fc29e888d031e 0x17642f285e70aca) (w 0x298433f8679054e 0x1a94018880d0c62 0x25e454d889f097e 0x1df43bd89b3142e)) (q (w 0x42407c88a10a0e 0x2b7e35288ca9537 0x1fc407d80ff0d85 0xb5a582c74d06a2) (w 0xe4c1cc41d783ae 0x257c2d3830d0727 0x26a429e439992f2 0x1e042c08c0e8b4f)))) (q (q (q (w 0xee414d850b084e 0x226c44f882f14c2 0x157c244848b112a 0x11ec465888f0aa2) (w 0x29863188ad89353 0x1dec2a88979112a 0x190456cc3b90a16 0x1a94356889f1136)) (q (w 0x2b6408449a99352 0x1ae256cc0f91142 0xee456c850b0bce 0x26a4448855f1136) (w 0x2a6c08480f91142 0x22342b2810881f3 0x1f5c2e340f981f2 0x103a084c5a114c2))) (q (q (w 0x18cc0ed46b987d6 0x26a62a381a48faf 0x2aac54dc69d0d15 0x17fc30280510866) (w 0x2b66260824d04a2 0xadc45084d31099 0x26a41384b718572 0x1a2c34685ff12d6)) (q (w 0x544096496b8d3a 0x7e41ae89a9829a 0x152422181a50662 0x8cc11a8433085a) (w 0x213412682510c0a 0x25ac4508aab09a6 0x3e42608b7115b2 0x221c5b8824883f3))))) (q (q (q (q (w 0x3e40fc889d04b2 0x2aa207cc031101a 0x226456241f98892 0x257c50b8aca92d7) (w 0x2aae0fa868c9553 0x20bc03280bf0219 0x20340b581630fd6 0x2b1607c88930062)) (q (w 0x213437384df04bd 0x3e44498159158a 0x3f4586425f8c66 0x2b2e39f833e958b) (w 0x292256cc4a9084d 0x2264313896b0eb6 0x224407e825e92d7 0x270422a843f111a))) (q (q (w 0x224c3578aeb111e 0x228412c889d01f2 0x221c15b884d0572 0x97e018880d12d6) (w 0x22542118a3314c1 0x15441f080fd1136 0x186456988910abe 0x1abc575888f0c82)) (q (w 0x96444e80f91126 0xadc42682b91142 0xc4406896b110e 0x2c3412f889e961b) (w 0x137c5a3889084bf 0x3e444986af04be 0xae44508259113a 0x25ac44382b7109a)))) (q (q (q (w 0x228455f8031101a 0x203412c889d0572 0x97e4b588870062 0x227407c87ad1125) (w 0x20344b5888704b2 0x157c44e47ad8062 0x20344b5888704b2 0x1a2c628484d8062)) (q (w 0x9340c785ff0a86 0x285c20f84c104a2 0x20ba55fc63512be 0x2afc3ac87bd02c6) (w 0x226c2a888950622 0x223444883e1109a 0x223c3d68455087e 0x3e444986af15d6))) (q (q (w 0x25ac4438259113a 0x1eb612f8031101a 0x12fc1888abf1595 0x5ac3f58065077a) (w 0x2234448889b07c2 0x270422a843f109a 0x223c12f87ad113e 0x96444e86af15d6)) (q (w 0xc4406896b110e 0x1c72018c0f91126 0x259c33340f9853a 0x97e246858314ce) (w 0xa7620780390825 0x18445b644bf8c36 0x125c5b647ad8912 0x189420947eb8c22))))))) (q (q (q (q (q (q (w 0x213630f866e905f 0x225607482ff0821 0x226e16d82dd14f5 0x90236ac6d50111) (w 0x16cc343496b8306 0x2c365c7833c957f 0x2d1e2c6861f0cd5 0xb625b6c4ed0d19)) (q (w 0x109a5b8c0170022 0x1fc0894b8f8536 0x20cc2458be8974f 0x23040b4815d1192) (w 0x2ef614d866e9763 0x19b25f4c6970c3e 0x187c3258bf98532 0xe842174c018b2e))) (q (q (w 0x10e42164c0f885a 0x10bc1d084fc9833 0x30f6229819e9877 0xde620983790829) (w 0x2ff25cccb990825 0x314634e8c498c32 0x91262ac0b30225 0xfac60c4c598c3a)) (q (w 0x1a06340853c9833 0xb7c30a80c30809 0x2f7c3454c5b85b6 0x18945134bdf8d0e) (w 0x10dc3108b5a944f 0x3845574b5b87d6 0x2abe1f5843b0c42 0x25aa3a3c7471135)))) (q (q (q (w 0xeec3f74c61852a 0x9b6136884c98c7 0x298a426c4051181 0xfbc2094a6381ce) (w 0x2dc600a8b7098cb 0x2dc25dac58d1769 0x78c2ce4b7191a2 0x31a61f78a2698cf)) (q (w 0x27b250dc4e31435 0x2c3431c49ed8d56 0x2c5a586c2db05ba 0x188411d4b178c3e) (w 0x28b63108a2c8477 0x10b2635c5fd0cd5 0x35416c4c6d87e2 0x31c6221863c98df))) (q (q (w 0xee44a9896117d9 0x14f2639c2df117a 0xb742d08bed07ee 0x269c33f4c7585c2) (w 0x31be0728c6e98ef 0x10c403a839d0699 0x31ee21d8ab698f3 0x31f6039807b05b1)) (q (w 0x298a63fc4cd0a0d 0xfd41ff4a6388a2 0xbf435c43f58912 0x2136073884c8d73) (w 0x237a640c625081d 0x129c25788c90a8a 0x228c20788330982 0x189420a80e1085a))))) (q (q (q (q (w 0x1012641c3eb13f2 0x228a62ac9b318aa 0xeec19d4acd959a 0x1d7c0b287450fde) (w 0xb7408980b3080a 0x230430682db05be 0x95c63e8888990b 0x92412688a3046a)) (q (w 0x19f42ec8b0c98fb 0x2144471862b09a6 0x31f415382b70572 0x15444d873f12f2) (w 0x189c06987c498fb 0x321e11a824e8f8b 0x322646484cd10a1 0x13344718a9910a1))) (q (q (w 0x2cc4264c8b8996 0x31a2426c2db05be 0x132c6394c6981aa 0x303434888c911c6) (w 0x18146138ac0991b 0x32463028a1c991f 0xee453cca7917d9 0x11ec45e851d1192)) (q (w 0x325616682509927 0x324c2074c9780a2 0x2322648c63d1922 0x304444d88e30d36) (w 0x1d7c50b89790e8a 0x2322649c6350eb2 0x1fac3d6883302be 0x18f464688df1926)))) (q (q (q (w 0x325c198415f917a 0x1fae217842d0742 0x238c2d086310d01 0x10c415386850982) (w 0x2b043028527049a 0x23040af88c50fd6 0x159446b88cd1922 0x157c2b385510c7a)) (q (w 0x1a0617082dd0c32 0x3152646c60d0c71 0x323458687b900aa 0x315630682db05be) (w 0x286263ecc7d1909 0x23245988b250a92 0x18b447188cd18fa 0x2c961fc8c550c56))) (q (q (w 0x10b423783a116e1 0xfac641840f085e 0x320e0b387ee98fb 0x153c466862d18a9) (w 0x31f44608b2511ae 0x1b5a592c68111b6 0x2cc0c781130692 0x26cc50b84050a82)) (q (w 0x183431c87b90f6e 0xb8416d82df05ba 0x31f62a988cd0c5a 0x10545d480e505b1) (w 0x31f446083eb18d2 0x1a0446d8b25117a 0x44c03a8ac0964b 0x95c45180e7163a)))))) (q (q (q (q (q (w 0x236c2a985691112 0x26cc5d84c858d02 0x183431c8bb18f72 0x18bc6428c919182) (w 0x1a0446d8b25118a 0xfbc03d888a990b 0x1fba445c4150226 0x29ac0b38bed077a)) (q (w 0x18e43a387c11192 0x222c07388a30c1e 0x222e45e8c551182 0x1d1c0338c831191) (w 0x39c59c4c83961a 0x183c46f88a3045a 0x222c4448c830c16 0x236c4688c551182))) (q (q (w 0x323c58e488b917a 0x322420f4b3981ce 0x1fbc4af816702a6 0x2c3431c80670f6e) (w 0x230459c88a30c1e 0x18bc16f82dd18aa 0x235c2b1854f1112 0x321445e862f1116)) (q (w 0x2c94462868111b6 0x22f43a388c882cf 0x158c2b4816911ae 0x222e31782571112) (w 0x10b45718c7d1885 0x23142178527085e 0x189c46088a31116 0x17dc2fc86090c4a)))) (q (q (q (w 0x59e34088db02ce 0x231431a85511199 0x228a340c167088e 0x222412b888b8122) (w 0x18b447188cd0aaa 0x1a0634088db0c56 0x222e3a3860f1115 0x22f444580631191)) (q (w 0x15542a988d71112 0x236a445c6810a9e 0x320a445c88b0aa2 0x258444d4ae38c1a) (w 0x10ec46488c51496 0x258616f82dd089a 0x22f44b08ae31181 0x15542a988d71112))) (q (q (w 0x238c2a888db0a9e 0x222e34081671116 0x1ae03586d30df9 0x18341fc8bb11919) (w 0x63c3078acc8da7 0x1e343db85410c72 0xb8416e876b12be 0x14f40f785b08dfb)) (q (w 0x1d243db8a170a82 0x183c37187470c72 0x322c26688a3020a 0xb7437e8425083e) (w 0x2400282df069e 0x942004c10705c2 0x63c2ec834f9726 0x1edc3f085410c72))))) (q (q (q (q (w 0x1dac4af8a530f1a 0x23140048a4b0996 0x2304226843b1192 0xb8416f82dd0da6) (w 0x1a3c16288508013 0x1304266859f0c96 0x107c29e88df11c6 0x257c50b87ad1496)) (q (w 0x18e43dc87b71366 0x183417082df05ba 0x114446488c51182 0x2445e8457088a) (w 0x222c466868102ce 0x26bc0c785408013 0x1cfc4718851142e 0x31cc44d84cb099a))) (q (q (w 0x231445e855f11ae 0x1164223845b1192 0x222c466800911b6 0xb8416e81670d02) (w 0x59e229863c8013 0xae412844578c36 0x18e2340c19d0b63 0x188420746d39736)) (q (w 0x1a5420c46e38952 0x67412746fd8952 0xcc01c81128e8f 0x12402586d68067) (w 0xd0c0b280808073 0xd0e01981130072 0x29e23a4c95f083d 0x20cc3f784910776)))) (q (q (q (w 0x5a40ae81651192 0x1fbe00482fd117a 0x2dc2419c0e716f5 0x104c1bc83a10942) (w 0x10ec1f5842d085e 0x21463f788df0c42 0xb7452581691191 0x318c464488b85be)) (q (w 0x5a445e8bed02ca 0x10bc4288c6f064e 0x222c462843b07d6 0x1edc3e0895f14d6) (w 0x228c307862b0c72 0x21463f788df1066 0x7240ebc1d71395 0x94411981fb0896))) (q (q (w 0xae461c8697049a 0x1884468885111c6 0x236a428c7ef11be 0x1fbc46f8851187a) (w 0x157c0af88d68fdf 0x230430c8551119a 0x157c46b415f8fde 0x57c22c88c91136)) (q (w 0x222e45e8a6b10a3 0x15444668635045d 0x1eb446f86910c96 0x235c44d87411366) (w 0xb7452588e30abe 0x1fbc46082e105be 0x8be4458795117a 0x8bc464845902bd)))))))) (q (q (q (q (q (q (q (w 0x1dac3a2885082bf 0x13f20afc8bd02be 0x10c4342814b0a2a 0x1814560824d0a4e) (w 0x154431e85670fd6 0xc241a983570c32 0x57c46284470066 0xce2b287ef0012)) (q (w 0x91a0a5c47b0ce5 0x32420afc22d0c4e 0xcc46d862d0fde 0x6541de806a845f) (w 0x14f42a08bed0b4a 0x1edc3e08a1714d6 0x23343168c8d161a 0x15a42aa88d7117a))) (q (q (w 0xc16e81a70ac6 0x183408382e1000a 0x1fbc460803311b6 0x8b442682468007) (w 0x95c3a088a31366 0x235c03188c91136 0x23342a9854f117a 0x14c40018889045e)) (q (w 0x236c30680090a5e 0xe3f788c10066 0x1d52002c18302bd 0x240c00a8011002e) (w 0xce16081208013 0x10c4216832d17c1 0x34406e875480d7 0x48610889d281a3)))) (q (q (q (w 0x57e2458a6514bd 0x14f42a081ef0329 0x12243208be2845f 0xa6c35484268583) (w 0x5400b878a8613 0x286a28ac8210022 0x52297c49f07e2 0x19aa298c3c5079a)) (q (w 0x6ea3a0c66f14b6 0x1ae23d6c037005e 0xfc45f946b98c4a 0x190413e8a248fd7) (w 0x9ee13d86628fdf 0xc142ccc5990a69 0x213625389c8860b 0x7fe0ff83a90b7d))) (q (q (w 0x21e21d4c56710d1 0xad45f848518aa2 0x1d9443e8a7c9113 0x226e26985069117) (w 0x222c121887d0eb5 0x18d418885408eb7 0x2144445c17502e2 0x1a6e22c869a91af)) (q (w 0x1e343ef89c50cf5 0x5d40b885a10a7e 0x114c58e48df8c62 0x189c116875a91c7) (w 0x25862d0853e8eb7 0x20d631480ed1069 0x2df24d7c43717b1 0x2e6c29f49c58306))))) (q (q (q (q (w 0x28124e4c5a10c72 0x1bcc21149d3856a 0x1b4e369888a8de7 0x1d2a50dc56910e1) (w 0x28960088015002e 0x296e1f58437144d 0x25aa2d9c5b31539 0x27244404a6581ce)) (q (w 0x5c435486a510fe 0xdc419d49c982ea 0x29e630e8bfc86e3 0x2582566ca6110a1) (w 0x19e2571c17502e2 0x25da586c6410996 0x1cc3a549778912 0x9f44164b2580f6))) (q (q (w 0x5cc05980e1047e 0x1d6c435861302de 0x2dc62288a269673 0x21cc38b8b3910e2) (w 0x28a651484129737 0x21ac309861b08a6 0x1c5c59c89650eb6 0x184c3128a289763)) (q (w 0x2ce44b2875b10d6 0x13245614a298e2e 0x33c3708705075a 0x28a422688770922) (w 0x2204330866306e6 0x1c000823f1762 0x21cc43d886d02de 0x41c1f389650e2e)))) (q (q (q (w 0x184c2f883df1736 0x5cc0ba875b10d6 0x1e0ae882c8003 0x1d6c435800104fa) (w 0x140c4d28acc8003 0xea612a83a8819f 0x105a38bc75b10d6 0x21ee17e886d8c4a)) (q (w 0x1c5c4d2c2591101 0x202c514c75b10d6 0x96440540018002 0x115c12a880a959b) (w 0x221434e875b10d6 0x2e6e2b388690c82 0x21e4369c6d31435 0x184c12b88690aaa))) (q (q (w 0x2e6c440875b10d6 0x20b2000c8730002 0x57443b884b1852 0x1d6c435816902aa) (w 0x21ac12c8a1b9016 0x184c31c4b9b8eb6 0x43dc875b10d6 0x235e46b88709763)) (q (w 0x2204000878f0aca 0x95443440019762 0x21ac44588790ab6 0x8cc125455b8eb6) (w 0x20b42668c329117 0x5540ae88771096 0x43ad886b02d2 0x32424b8ab08003)))))) (q (q (q (q (q (w 0x184c0b7817304fa 0x202a558c75b10d6 0x26940008bb18e2e 0x1d6c43580011016) (w 0x1d6c12c886a8003 0x1a9e3538b46934b 0x2f664d281691015 0x2d825f0c25710d1)) (q (w 0x297c0034b61890e 0x26944058bd910ee 0x22043ad886b07c2 0x2f6613982d6934b) (w 0x21dc42584cd0e69 0x574416816902aa 0x1d6c43582591016 0x22044d289b30efa))) (q (q (w 0x202c2ad88709097 0x297c43b8c0d08aa 0x1c5438d8a171406 0xa6c41680c9047e) (w 0xf840b7817304e6 0x67c3ad886b0c2a 0x21dc533887082df 0x1c5c4058c0d08b6)) (q (w 0x21fc0cf866f08f6 0x5be30b816f0abe 0x22143c78ae310a1 0x5cc31f864b0be2) (w 0x1d6c435861502ea 0x116c50b88d682e7 0x1c5c0b7880b0ef6 0x67c2af887f02e6)))) (q (q (q (w 0x4441884b07c2 0x4441884b0d4a 0x5bc61e887282df 0x202a000c0011106) (w 0x1d6c43580010752 0x5be2db844a8003 0x95c434860f0da5 0x1d6c43580011102)) (q (w 0x95c434855510f2 0x1d6c43580011102 0x5ce15c8c388003 0x14fc571859f110a) (w 0x21421d4c17502e2 0x431788810c6a 0x156e0ce82508003 0x1b4e0008adf10e9))) (q (q (w 0x154443c863112c1 0x5d40b88715142e 0x10ba0b8c55f10fe 0x2ce420a85670686) (w 0x220c60e888502e2 0x10e430d83eb0da6 0x1c5c405800110ea 0x237c2608b9682e3)) (q (w 0x21c443c83b9019e 0x190424485650aa2 0x1abc442888310ee 0x443a869d0d4a) (w 0x5c4439855f10fe 0x312443a40cf8c76 0x33e5d880cf0002 0x14320b8c87d1449))))) (q (q (q (q (w 0x2c940dd41758916 0x724090866d03ba 0x17fc2fc82350896 0x94412782b5055e) (w 0x202c12b8869033a 0x1d6c435887d1452 0x26fa1a1c0cf1102 0x183c31c46d3888a)) (q (w 0xea450b87b70e2b 0x21ac06788810c5a 0xd0c43c887f0eb6 0x95c2b188688687) (w 0x33c440875b10d6 0x2e6c1a1c8830686 0x2e621d4c0cf1102 0x13c4028874b01ca))) (q (q (w 0x10b421785f9046a 0xfac15c8251049a 0x21cc00088750876 0x5a40ae882d1562) (w 0xea444283430cae 0x21ac0678881159a 0x2ac400343438eb6 0x27242aa8878800f)) (q (w 0x1a5c442862b0753 0x95c43483430c1e 0x1d6c43580cf1102 0x1c5c00388828e2f) (w 0x443a843b10e6 0x33c44082591016 0xea2003c75b10d6 0xd0c3ad886b0c1e)))) (q (q (q (w 0xea606788810c56 0xea44418a291435 0xea44f888848753 0x1a5c44147178c0a) (w 0x39441688731562 0xd5403d811301ba 0x9440b882350336 0x1a1427884f5049a)) (q (w 0x1c5c514880b085a 0x1c1a1800110ea 0x22045f083a9110a 0x63ad886b019e) (w 0xd92001c0031021 0xb84291400785c2 0x3761c18c66819f 0x2f0a0b8c6171789))) (q (q (w 0x316c00143438c36 0xe0e34b8c0086cb 0x1ae21d4c6930b65 0x11446344523886e) (w 0x1a162228c088b67 0xa35cc6291721 0x189c07c471784b2 0x7e631281f881f3)) (q (w 0x27b238dc61f1769 0x12844b8474b8c46 0x2de05b86be8eb7 0x31d235fc64b16ad) (w 0x184c3f7480b8c62 0x20463108b588fdf 0x28523ccc5710f31 0x182c515482d8c5e))))))) (q (q (q (q (q (q (w 0x1eee2ee87ba9097 0x2e72428c6351551 0x136c1cc48698c22 0x1bce31986f28733) (w 0x2fd22e8c6970ba1 0xd4c1ed486b8c16 0x3c07b43db87ba 0x1a4435f40f381e6)) (q (w 0xf763198b0c81ef 0x2b4235fc60d1059 0x124c434482d8586 0x21c63098c2a90d3) (w 0x2df21ccc3af0731 0x121c1a8417b82f6 0x28fc40a43af88fa 0x435a48739322))) (q (q (w 0x18bc31a89308d6b 0x21de188853c90eb 0x254443cca9910c9 0x1b2c1ff487d9172) (w 0x21fe4b289b30926 0x435b86e10199 0x4840fd81ba819b 0x372370c57b14fa)) (q (w 0xc1c29a803d0ac6 0x6041208b21052a 0x606073862900f6 0xd8417184bd082d) (w 0x133448d488186aa 0x132c433488389a6 0x263a441c88310b2 0x210449e88858922)))) (q (q (q (w 0x220c0cc8a7d15ce 0xb3c16986890376 0x1cc3708155058e 0x91c2ff86051102) (w 0x39c31487c50306 0x9cc229843b0302 0x25ac1498285052a 0x6640dd46e181ce)) (q (w 0x237e0c181ba91af 0x1cc3e2c7c50f41 0x237c0cc87c492c3 0x48453e818112c2) (w 0x1b845328921050a 0x48446b81c88333 0x2e64440836300e6 0x60c12386050462))) (q (q (w 0xa4414a82850526 0x604073862914ca 0x221448c41818332 0x15ec57841999076) (w 0x84c3f942318a9a 0x84e1dc83bf11e2 0xa161df83bb11e5 0x5400880170f65)) (q (w 0x268c4ab46e18ffa 0x100417888be8f67 0x432e85830806 0x7a40f785ca8f8b) (w 0x22060ce82708ffb 0x171c2e581cf0f31 0x235e4d38a60910b 0x2bf237bc6f70cfd))))) (q (q (q (q (w 0x137c37948df864a 0x135c211496181fa 0x1a545a944d781fa 0x26462cb866a92e3) (w 0x17d62fa8601082d 0x268e285836b0a0d 0x2120a4c0010291 0x435b40858002)) (q (w 0x2e000800a8d6f 0x1b0a45fc001117d 0x435d46c38002 0x1b0600086c08d77) (w 0x1c3a386c0010e19 0x4384470f8002 0x1b7600086dc8e13 0x6f236fc0010dbd))) (q (q (w 0x43f841bd8002 0x269600089e68fe3 0x2a2a000c0011609 0x157c48b45e38bc6) (w 0x209421d8916934f 0x10e42298818937f 0x111c40b49bf937e 0x159c01849c991f6)) (q (w 0x1c2e385877693cf 0x1c324f6c46f09f9 0x128461d4a158d82 0x18dc4df89c89437) (w 0x23d41dc89469393 0x722512c5690ac6 0x17fc327824f032e 0x1b435b86d09453)))) (q (q (q (w 0x1c2437d819480db 0x1b4621f89c08d6f 0x2f72515c3b90b95 0x19fa51fc4c308fa) (w 0x543d04a658996 0x2a2e49080170022 0x145254cc6c306a1 0x1452252c4b5094a)) (q (w 0x30e4467846f074e 0x2dbc4d0837f0d2e 0xaca554c2950c46 0x2aa64108aa90706) (w 0x209a558c3f30859 0x2b3623d84890ce6 0x19b4213864d0971 0x5be0b78c3895a3))) (q (q (w 0x2b8e30185f91629 0xc250fc5ff143d 0x18b449a4af19692 0xc3420f4afd8c56) (w 0x332582c62b09b6 0x130c3a64b0d814e 0x65c52b4b218992 0x1a3a52bc2510f8e)) (q (w 0xbb454c4b258566 0x39422884109673 0xbc1a64b5785fe 0x108a5acc2ff0822) (w 0x2e4631984df01fa 0x22625cbc19d0a99 0x15fc3584b9b84ae 0xae44a246b18af2)))))) (q (q (q (q (q (w 0x12242138940973b 0x20825d8c57908f6 0x18a449e825b051a 0x181c0568730851b) (w 0x15f42bf88a5048a 0x1cdc18e40ad8c4e 0x33c3a64bb58e9a 0x15fc311866c819f)) (q (w 0x185c3364bc38af2 0x2f862fb8432978b 0x25ba5f6c3bf18b9 0x18c45ce496f8c82) (w 0x15e42bf8bc497e7 0x21042458c5c978b 0xd8c1ac835f1516 0x31725fac9030c1a))) (q (q (w 0x22ca5d8c60d1762 0x2ec41498c0184ae 0xeec316890317ea 0xd8c1ac835f1516) (w 0x21042488c5c9763 0x7141468b3f15ce 0x24f41dd82571166 0x2504573866c851b)) (q (w 0x95c459828d0c16 0x7142bf8a8b1762 0x15e41b1835f06b2 0x23c4031893d0c5a) (w 0x88437088990ac2 0x157c1ac836306be 0x189c600428d8ba6 0x22642af893d051a)))) (q (q (q (w 0x6445d98542851b 0x74c1318583134a 0x184424486630cbe 0x25bc31d8c191206) (w 0x259450b8979173e 0x130426584c5099e 0x28ac3b687a70f4a 0x71c10088f10426)) (q (w 0x15bc1b1835f06b2 0x1a944a0864111a2 0x1a744a285a10c62 0x92445941918aca) (w 0x6442b7c93d04ae 0xd7c1ac80631516 0x24e444c82c906c6 0x1a244a24191851a))) (q (q (w 0x1e9e03189208ba7 0x23462bd857f0d11 0x15be44c82c90add 0x132c3b685650425) (w 0x71c10088cb1226 0x2ece26582c09763 0x134c4598a9710bd 0x84c28a876d04aa)) (q (w 0x71c1008c7117fa 0x71e1b1835f06b2 0x240c0e38bb31225 0x26920e3c6191762) (w 0x71c44c42138b0a 0x1684318856f0322 0x22643d3828d1272 0x28ac1dc8bd4838f))))) (q (q (w 0x1e9c2b288f08f4f 0xd7c1ac8a8b0996 0x1684031847b06c6 0x18642bf85790cd6) (w 0x2b4c46584b88f4f 0xa6c33587a7173e 0x8040e389410d62 0xd8c1af83590afe)) (w 0xa3449c88990af2 0x174c2b786190322 0xb242bd857f0322 0x71e34e86888323)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3813588059840100953665745196412329075820142596),(1,548888),(2,12148088980),(3,27112816739),(4,981901280825409620),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(24,1376296),(25,77078245219249011094184093),(28,118761685328007),(38,851250156950986844),(49,1843241),(53,1040453574210543748),(54,178283314408939000453610389508),(55,37783211994024354570174524),(66,3166850113202627131669033295454382120826470417),(71,887303695062114436),(72,2089141),(84,130869245464505973024653331),(86,1058449278673240198),(91,124824616379946375282081811),(102,163423802254450952530827460612),(103,32040297801484556246286402),(104,7822126636516986896468),(107,139100368904339),(110,138554573168781),(117,959366236432547868),(121,954862087519273109),(123,9408979025203169960124),(124,12148121757),(132,38387896287284599861264464),(144,128655344148649),(145,1139531116677685405),(146,9224371956933029240979),(153,29319845686868234897358860),(161,703178657696796512912113115156),(164,2150128559605231334346751075393563),(165,9335178535360133562461),(175,3579091735399373381661),(179,1153058410180812953),(183,9408979020804452237501),(184,1148557009912430780),(185,17114833134),(186,1585320400853270557),(189,139100369035433),(192,1008923426667438233),(197,139654620700759),(200,129204495908967),(202,1324083581899038726),(204,623986463087110181094920208444),(207,16980582616),(216,1148550411835916460),(217,3449191),(222,1806001728584532012),(227,1148555360645005502),(234,38387896309796550080167998),(235,77380661434358717948068013),(237,292188911588520833979833827348),(245,14093884494344268161071),(249,140750106255527),(251,8486475169637500076200),(252,1013430876733325513),(255,131957436235919),(265,20771479616327491572077834781940203566),(268,123314603042287727034376258),(277,1819486138784964626),(279,886453928529969478109954899974),(280,77077544414117043620905126),(284,114852565098911130903347229),(285,140204712829085),(286,13208422764408774385734),(288,103366241058964),(292,1556661),(303,37783212016542351700336700),(304,36574286124867380379779103),(309,124826092160020613624643610),(310,9445872513898734117019),(312,17114218662),(316,14020088509750529450013),(317,114852565098911131373051949),(320,14314948152665208881180),(322,1080973868241920017),(323,128655545450653),(325,1053946228801650845),(327,1139539361270186141),(331,287229897544375161693055123464),(334,9003002018649834406021),(336,92369244717084),(337,13023973340269748404286),(338,1135011022027219100),(344,128655679651999),(345,140203437580460),(349,977347095474798616),(352,38388006990268139364401237),(364,80273342496835),(369,108311694327940),(370,109411205955716),(371,116008275722372),(372,124804368744580),(377,1459208065542299652),(378,1459212463857246212),(386,9003029034197599944837),(388,1139543212715376797),(397,12027664488512367419431),(398,12027736546106405347334),(399,12027736550504854511622),(407,963883583378350214),(408,1035941177416278150),(409,1035945575865442438),(417,1121517267924459668),(421,2056382),(423,14094060139679417548894),(424,15053020595190753755202),(426,112709740839044),(429,113809252466820),(432,120406322233476),(434,186922681524277),(440,12101555048698482335814),(444,9002984002601856114836),(446,65289669037080275546341511),(449,17114833069),(455,108211847894818590116552783),(457,68629144009654251201440942259461283910),(458,103915996545052),(459,968384434159108228),(460,15237582624165011775561),(468,1148557009375518910),(471,123314344747336099095494722),(480,2271892346101135253292025345753104),(493,1080987069898621072),(494,14093884498193632993367),(506,309521584181342483541563949124),(507,2941257),(512,1531274456545656852),(515,2352987320683521518265182873354252),(516,35062427851552446051024916),(520,990910679573102740),(524,9445881522748330311893),(528,1540282755446259734),(531,1153060608667254972),(549,139103925936302),(551,977347096280104984),(555,140754200207513),(558,959370086871089300),(564,1585320401255923739),(566,129661795582611912733114394),(594,9335047910074916995096),(605,1135030266232471708),(607,9187469459386929922181),(619,103367511418527590241263641),(650,981897982155882520),(657,120960709206217),(659,13356122247),(660,14093884494345812033598),(663,1139534415481462938),(664,8634089656273023344775),(674,4612231007314922348573),(683,81304430810679363213336642),(685,15503704233),(708,1639371844329504812),(709,1639378441399271468),(712,9445881522748665798861),(716,9003029034199143522468),(718,1135039063399170220),(723,12654997919800834670662),(727,13503521126143398363182),(728,2089126),(729,117111478493331),(735,1080995317645164718),(736,1144045712428351662),(740,348491185511900002340614545343300781195326),(744,9408979022454189801662),(753,1720444882952634419),(760,126035018231867610875183154),(762,1022438075987951764),(765,1130537662727880868),(810,1144052860663316666),(820,2535593389368158013301776670228502),(824,12618009843414641926169),(826,1098977826827378841),(831,1720444884026638398),(832,17114652841),(833,945894393560854486646461612094),(834,1040449724912705683),(844,140754602934462),(845,1148554810553540761),(851,1139548160853287132),(858,22972247214609227875139588),(859,32038674249289998237229062),(860,8117535783463230546077),(861,1787965337157812228),(862,11400650838089163833364),(863,544986138285875220),(864,1823994134176776196),(865,1842008532686258180),(866,1126034062429536443),(867,15385147574505182036028),(868,38386973832974677473402909),(869,114852565098911131373248581),(870,3547445),(871,124826092412252981700476978),(872,139104932864215),(873,1040449725517078681),(874,14315015698960621871108),(875,118761685827750),(876,3350799),(877,3547409),(878,1751958533056086060),(879,1769972931565568044),(880,981897982155816976),(881,9335065929974743187652),(882,3350807),(884,572025880273731646),(885,3547417),(887,3350811),(888,2892061),(889,115465033918161135642271766),(890,3547421),(891,38387564232372776082063408),(892,3547423),(893,3252519),(894,1148557009039925461),(895,3350823),(896,139654687866952),(897,3547433),(898,14352044320389790793794),(899,14499618272979467206722),(900,1783483730447679532),(901,12876304794493026664514),(902,1819512527466643500),(903,1842030525603495980),(905,14942340130748496445506),(906,206716307161141),(907,8120721461),(908,277331515939624790701357154348),(909,1153060609002537147),(910,134153036538029),(911,7261949424761281343178090410983462),(912,38388007003775089754431561),(914,9445872513900344737957),(915,126035018123768025208995866),(916,140204511707358),(920,129202415255684),(921,3252549),(922,1585320401457291293),(923,3252551),(924,3285317),(926,128658364154028),(928,633901773896676369865131942062),(929,3449161),(930,3481929),(931,15503605929),(932,15237542081323005001798),(933,1139548159779504309),(934,14610298737421724516418),(935,80273342496875),(936,756685010740740136),(937,900800198816596040),(938,954843394345042004),(939,12433582936723997425730),(941,1153060609002791125),(942,37783433354950489835978772),(944,1117012568181407864),(946,1482927),(948,1148550411835990193),(950,314474553264290115618882584624),(952,1134987379439861884),(953,1143994578694602878),(956,1080944183911415920),(961,3514721),(962,963850593599782998),(964,1035908187637710950),(965,684627416702812184),(966,3481959),(968,6641539505101927538740),(969,138555176222832),(972,37480722203628425615786028),(975,14610325770565971460142),(976,1008886589873487968),(977,810728206269186100),(981,3481969),(982,792726454291046533),(984,16040575151),(985,13023932792477858832406),(986,77380587633871627382128813),(989,563016480049487932),(990,12544348966810663952413),(994,31058303747766390983575673440235903327308032933894),(995,140203437473964),(997,37783433390982036238073916),(998,1585320401322975249),(1003,314471832295657678928018063380),(1004,8486403092793753395252),(1013,1148538315999994054),(1015,14020097521897922011165),(1016,8052963399303364416785811996065796),(1022,1657386790648406055),(1029,7379269648765816537155),(1032,633902378470284644474674446456),(1033,8855473082259450224692),(1046,140754603008175),(1047,990910679573217428),(1049,139102516584601),(1050,959366238378991749),(1061,1535796200531001404),(1062,73752777004220180550230217),(1064,15237506057473788264470),(1065,711649014467035166),(1076,14021056788617746849869),(1077,5172564151737207329654103410704422),(1078,990909030104334484),(1079,12618117933655130808342),(1080,314474553264218049226603929629),(1081,900803498021822473),(1082,136354877857879),(1083,108203214782563297027350601),(1084,1148556455592296478),(1085,990909030104375444),(1086,1134976383651840030),(1087,126035128930346450769559629),(1088,140203236147369),(1089,1144031963700273247),(1090,7464233777429770583498205906436162),(1092,11946811561),(1093,12752216230),(1098,8117540287063193264261),(1101,1585336894333091871),(1106,1098981675319574661),(1119,262468981064678267941168398340),(1121,3579082725450735714312),(1123,633901773675270397285614624942),(1125,140754200223957),(1127,1153061709319749822),(1128,140754603040958),(1129,1585320401255964703),(1130,12544276913065118244884),(1131,38387896287281850679541840),(1132,117110606307481),(1134,1116972980930379896),(1135,8523409192380991725769),(1136,38388006990260992337477694),(1137,9187437930889862357145),(1138,1458335),(1193,12618036868861838114889),(1194,14093884498194169839678),(1195,12618104422856248696854),(1196,940937193163764747767149928516),(1197,1720444882952806462),(1198,9408812373322977894601),(1199,3383639),(1200,115465033918161135172050969),(1201,1153061709118161071),(1202,3416445),(1203,3121505),(1204,309521886338974382107604516944),(1205,103366241099924),(1206,9445881522748195840181),(1207,115457101809206640602046526),(1208,1148557008301703327),(1209,16711950489),(1210,1540282755446104086),(1211,102763306875732796166021140),(1212,3383679),(1213,3137917),(1214,314474553190408551085338230815),(1215,123709488226505),(1216,4464643554371925950556),(1217,314474553190503138225136828496),(1218,119858781192347),(1219,134702322122872),(1220,138546787385374),(1221,3137913),(1222,1148557009576755388),(1223,4612231007314922668092),(1224,9445872513900345000109),(1225,136354542321694),(1226,136347495694366),(1227,2352987313126665153439487945244684),(1228,141295700902008),(1229,2271904730338006202848682145497134),(1230,10268442654),(1231,9408979022453115945148),(1232,140204712886453),(1233,193520556818509),(1234,262470492037476332793191841836),(1235,132505513427030),(1236,67103426624814251013980302),(1237,9445881521099398504638),(1238,9445872513900344737965),(1239,968391031363379333),(1240,17114218655),(1241,3416405),(1242,2892117),(1243,110511120121880),(1244,83570937364504),(1245,1544788004811014224),(1246,35666890770370808653692998),(1247,977398225181523992),(1248,139104932864216),(1249,3449173),(1250,16980025513),(1251,1535780805556273232),(1252,1121515609998917656),(1253,9445881522748867313852),(1254,36574359997423613681320009),(1255,86871686496284),(1256,689132662241525788),(1257,1433769),(1258,8006697660043565269044),(1259,14093884498192559169598),(1260,1144045712428294318),(1261,136905640345652),(1262,1153060609002799292),(1263,1153060608666992819),(1264,139104663568468),(1265,139104663273524),(1266,9371635122109512581172),(1267,2039848),(1268,139104663568436),(1269,11946762375),(1270,9371954918371362455710),(1271,1153060609606779061),(1272,2089138),(1273,12752068743),(1274,11342700679),(1275,1556627),(1276,968391031027835033),(1277,12544308441011691626564),(1278,9335025395928627650708),(1279,134153036538004),(1280,977365239832690760),(1281,3514709),(1282,12752117929),(1283,9297843613625530097688),(1284,98966314942516),(1285,116558500986964),(1286,117658012614742),(1287,118761685827763),(1288,9335178535359395651772),(1289,3449209),(1290,262463237744553761983627837444),(1291,3383655),(1292,1728678),(1293,42208120870465346206040787860703559838),(1294,2105522),(1295,1153060608667254963),(1296,945889557857612051978509598742),(1297,572025880273715260),(1298,1116985624374288465),(1299,972894631594893460),(1300,1139548710138904745),(1301,13577312605487772540976),(1302,9335043411976606335181),(1303,9335151498367663227085),(1304,3449175),(1305,3137879),(1306,14130737436900431904838),(1307,29319919527915765965029384),(1308,1589814653826416648),(1309,3579091732649990471688),(1310,1153061709319880926),(1311,35062427847049946270941204),(1312,1585336894333083733),(1313,262470492258846274375257702404),(1314,1139539361270243502),(1315,37783433390982036103757884),(1316,134153036538020),(1317,12618144956902162448454),(1318,1153061708312854694),(1319,1932097572764876880),(1320,1724931989905834064),(1321,3514711),(1322,262470492037476336092465086468),(1323,1148546560592019625),(1324,14020097521899197530204),(1325,118211795820692),(1326,1126034062429536437),(1327,12544222866021097578525),(1328,14093884496544566927454),(1329,990909029500231833),(1330,14093884489946423287870),(1331,1585329197751697481),(1332,140204578291884),(1333,3514697),(1334,1585329197751713809),(1335,810733700538114069),(1336,309521886338902317915691253780),(1337,940937193163764738970586939412),(1338,12101573072442572193800),(1339,99136086609449551411879961),(1340,1153058408234393753),(1341,12101573072442572193860),(1342,128655545508014),(1343,14020088509750529646652),(1344,3023201),(1345,4169450602750603296816),(1346,1098977826827509908),(1347,900799097895395409),(1348,9335178535359059820717),(1349,1008926177124515936),(1350,102762974748764479068282900),(1351,6896643234174050055772321172045844),(1352,140754603163886),(1353,1482815),(1354,140754200305865),(1355,1482911),(1356,262470492037476332790507159556),(1357,1148555360644874430),(1358,1153061709319880894),(1359,9002984002601855197205),(1360,1148555359906676895),(1361,2007230),(1362,3579091736498750930966),(1363,990910679572709509),(1364,1148557005348339736),(1365,9445881505702812721327),(1366,1126034062429560979),(1367,1139528917520195737),(1368,122060287959187),(1369,4612235510914549719069),(1370,117658012532766),(1371,122060287959253),(1372,114852565098911132782338093),(1373,314473646569925403547489656873),(1374,9002984003701568995476),(1375,9445881521099398504670),(1376,126457998540934),(1377,4464643554371925950544),(1378,4686017978111598256153),(1379,1040455769877504071),(1380,13208400242012121096262),(1381,1855527031841275912),(1382,5071206586985648889196275609280536),(1383,8855337954475728314409),(1384,5192923329947888899567644306800796),(1386,12101573059248230899720),(1387,38388006841633956014825492),(1388,9445872506202488479932),(1389,12752167078),(1390,12544348966810663755796),(1391,139104932782293),(1392,73752444949314401467441285),(1393,107764153352301),(1394,1130537659506532500),(1395,103915996954748),(1396,127006345150639),(1397,140754200305877),(1398,16711950549),(1399,16443228326),(1400,136351522816152),(1401,123705258901528),(1402,136905574064343),(1403,136904298913973),(1404,1360031),(1405,15975096563157124284424),(1406,139653412757623),(1407,118761685827731),(1408,140204511600855),(1409,123709488251078),(1410,103367843595028905834700873),(1411,36574359997413167649669190),(1412,36574286151890077655572502),(1413,210564597858420),(1414,163423802254450953630540414980),(1415,1302567),(1416,1013431976781865170),(1417,123709958054101),(1418,1099002567047020653),(1419,1153060609606951100),(1420,8855473099851636269140),(1421,4612231001816760033300),(1422,7969952822025031950489),(1423,544987237797502998),(1424,119687567288493311217205314),(1425,12818825246),(1426,9408965508356302946476),(1427,140754603122926),(1428,15503605895),(1429,9372026932528314458153),(1430,108203214782563296289038374),(1431,1139548710138978476),(1432,1148541614534877394),(1433,1359935),(1434,516135),(1435,11946737727),(1436,17614096571487847391846150224063021060),(1437,140203437498540),(1438,8855121781692070961176),(1439,14295670941),(1440,4686035992510107918365),(1441,9298239956233342033961),(1442,8855391997672062066729),(1443,1153060609606951132),(1444,136351522684969),(1445,136349642825769),(1446,314471832406347153318309511188),(1447,77078171589914098054824056),(1448,633902378470284645574051872888),(1449,1153061709319749791),(1450,140204712845471),(1451,990909029500002437),(1452,66498890031625530464845957),(1453,1139528917520589001),(1454,1144034165945630846),(1455,140204712902846),(1456,1585329197751640141),(1457,115457101795695840444506143),(1458,1711436585663029340),(1459,9003002018100078518420),(1460,14020088509750529458235),(1461,14093884496544902029359),(1462,9445881514501254799550),(1463,1148557009576886460),(1464,959382182840967316),(1465,1040453574143418569),(1466,122060220833993),(1467,14020088509750529368109),(1468,13208400238163494363143),(1469,16980025492),(1470,16980025508),(1471,140754602655920),(1472,1720444884563615838),(1473,9445881516150925017278),(1474,9003002018100078477460),(1475,108312969494662),(1476,12101501001654058819601),(1477,127008023158985),(1478,4686036011202610970655),(1479,1153060608667254941),(1480,12618144951404268347417),(1481,14094172729670101811294),(1482,118761685827679),(1483,1071983720075411625),(1484,5111771402567281864138860839272596),(1485,129203891544117),(1486,15772147838),(1487,981902380337037398),(1488,140750106263727),(1489,140750106263711),(1490,3579091732649990455304),(1491,972888031773270164),(1492,972895731106521223),(1493,118761685950662),(1494,122060220833990),(1495,3579082725450735730696),(1498,2150187984958800258232302042628102),(1499,9372080983420290474079),(1500,77380587633871627650302125),(1501,38388006981253792948256799),(1502,9445872513900345000093),(1503,119688342092277903713206338),(1504,314471832406347149468475039769),(1505,1153060608599883957),(1506,1153060609539793084),(1507,9408965499558397796542),(1508,1585335794821480533),(1509,132506856145073),(1510,7822068058931142991945),(1511,1040450275608510599),(1512,1873550777609060432),(1513,1010265461698437987236408148034),(1514,1661881595122647120),(1515,34156139337734042524713008),(1516,140750240481341),(1517,73752444949314404689027219),(1518,35062427860563493932122132),(1519,77380661420845722727334094),(1520,134705074331846),(1521,38387896309803697107091548),(1522,38387896287281850679541852),(1523,14093884498194169970782),(1524,1148557009979408541),(1525,13208400238163494838351),(1526,36574359997423613681303569),(1527,1585320400517718047),(1528,104465551450281),(1529,129205435031655),(1531,231455318786164),(1532,9445872513900345131181),(1533,131405062922374),(1534,1153058410180829337),(1535,12987016787982040137801),(1537,139100368904345),(1538,1585320401457192977),(1539,4686035998008270037021),(1541,1728702),(1542,139104932864153),(1543,118761685926095),(1544,7748766872051073424494466798641225),(1545,314471832406347149468475039764),(1546,1035941177416278153),(1547,16711950551),(1548,136904097587413),(1549,130870499888153826834022420),(1550,140204444647640),(1551,31133418946813199999639560),(1552,1715924790651093072),(1553,309521886338924840862301683772),(1554,314471832406347149468475236381),(1555,972875386315767943),(1556,4686035998005518393373),(1558,35666890770370808653692950),(1559,1153060607593250989),(1560,194071923441780),(1561,4612122919273994035229),(1562,131404995559591),(1563,17114800344),(1564,140204713033918),(1566,139104932765849),(1567,7785431306752970793092),(1568,99517748977817),(1569,1035950523265114246),(1570,69521204589670402100879494),(1571,8486475169637500256390),(1572,140754200223897),(1573,108203214796074095909396553),(1574,14093884491596093440062),(1575,4169459609949858037808),(1576,140204444410009),(1577,36574359997414817386897437),(1579,6973432276342595633244),(1580,1121499673456427156),(1582,4464643554371925934160),(1583,36574359997414817252581393),(1584,139100369002644),(1586,9003002018649833898131),(1589,9445872510601273245907),(1590,122060489294039),(1595,4685968444013859700798),(1596,534855084371945943980223701127),(1597,122060220833945),(1599,1585320401323089951),(1600,990910679573217476),(1603,1360019),(1606,206716307161173),(1610,2105510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514247,get4 s2514247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f12146c0d50e61 0x2b9c5e2456f8d4a 0x2bea2e9c1c51282 0xb5446846b180ce) (w 0x96445942d58592 0x15fc3368ae70e63 0x1e9e4a08579038a 0x18e428686090295)) (q (w 0x1ea43d78a130f06 0x1aac54583bf0b96 0x15e42bf820105a2 0xd8c1af821d0dc2) (w 0x24e42d0863106b2 0xb544a28191043e 0x52c30f87a68297 0xb3c336414b9282))) (q (q (w 0x25042bc857f0c3e 0x240c41988b285a3 0x284c31c860d0c1e 0x2a2c1df85cb0f52) (w 0x52c41082d10d56 0xd7c10e86e10402 0x1684318835906c6 0x87c49c82d5128a)) (q (w 0x15ba0a5c9410322 0x25040a5893d059e 0xb3e188833a8297 0x181a168c15910bd) (w 0x8b42be857f07d6 0x15a40c8456f8c52 0x172c5fb87a88f4f 0x182c3d388f1077a)))) (q (q (q (w 0x1b841008567127a 0xd641b1835f043a 0x24e40a585a10c62 0xb544a28191043e) (w 0x52c2a8892c8297 0x9440ce8b9a8323 0x52c49682491166 0x52e0c8893d0592)) (q (w 0x25040e28ae71785 0xb5603180308323 0x9cc57386410471 0x188c25c86728dc3) (w 0x15fc4a081910d56 0x1e9e2bc836306b2 0x10b23d4c0d50225 0x15ec5cb47af9432))) (q (q (w 0x394146457d8afa 0x15fc274868e851b 0xc4438f48d18af6 0x6940288baa8e3f) (w 0x2bee028842e95a7 0x1c7e4af8a170e3d 0x26925d8c0510661 0x10e45694bb38b4a)) (q (w 0x916073824495a7 0x1dec2f28a1710ed 0x18c41dc850b11ae 0x293a5e1c4cb0b42) (w 0x21da527c4cb0772 0x28c40d989530bd6 0x18c426583dd0fba 0x2fd626988d69463))))) (q (q (q (q (w 0x24e2600c4911081 0x115c4104c098abe 0xa6c45984b904aa 0x174c30b8bc50cd6) (w 0xd8c1ac857f1282 0x159c16a88990af2 0x251415c81c686b3 0x244a2e9c57b0afe)) (q (w 0x15945fe88f11462 0x24b42e985a10c32 0xb544908c090aa2 0x21022e9c3590ace) (w 0xb042488903167e 0x168432084d317c6 0xae415b894510be 0x954459824917e6))) (q (q (w 0x24841ac85d31042 0x24b42b3889905aa 0x13f2160cc090aa2 0xd8c1af835982aa) (w 0x174e160869d0d5e 0x10b421880511581 0x244c2e98ac18f5e 0x18ec2b288f11462)) (q (w 0x1a944a086af1242 0x24b434e89450b42 0x154460482c10ace 0x23c41dc8bf48ba7) (w 0x92415b885f0aca 0x174c41082551166 0x250432085671132 0x1abc35289451242)))) (q (q (q (w 0x24b460482c10d3a 0x132c28142c18aa2 0x10b231dc3b90ba7 0x28d453048f18982) (w 0x6cc43b4a318c62 0x298451887dd0bd6 0x28c618885a10c62 0x2a42027c04f0661)) (q (w 0xb5251ac57b0afe 0x132c3904a918ac6 0xa4c6008a228e43 0x2f16160893d04e6) (w 0x2264160825b1279 0x208449c856317e7 0x1e5e36e87969803 0x2d9a1e1c7570785))) (q (q (w 0x3fc36147578c42 0x9dc3304b6781f6 0xec44d246618c8a 0x2fcc4104c0988fe) (w 0x24b4185857c97e7 0x1aac0c887308afb 0x248441082c1127a 0x155449641919282)) (q (w 0x30ae2d487088e63 0x28d261dc64114c1 0x24b461d89450d42 0x18e43db89790ab6) (w 0x644305892117e6 0xb0449e862f1802 0x2e7262ac2a7146b 0x24f40c88a350dd2)))))) (q (q (q (q (q (w 0x1cc251acc550582 0x18e43db897914c2 0x18ac600860b17e6 0x251432082c1127a) (w 0x244c49082a711a2 0x2512398c191146a 0x24842bf86e91602 0x244c160893d0322)) (q (w 0x171a0c8c731146a 0x22ca398c5cb039e 0x2fcc4a08259138a 0x234641082c1127a) (w 0x210451ac4910a0d 0x1e0c5e48903167e 0x182c31786390f82 0x2b259fc2c1127a))) (q (q (w 0x240c244898f04e6 0x2cfc489856f13d6 0x234412c88b3045a 0x2084160893d0322) (w 0x121c286419197e6 0x197c1b585c6967f 0x1eac3dc89650b06 0x1b844204b9d8f7e)) (q (w 0x234430581c50526 0x240c05682c1127a 0x2fcc116856f13d6 0x15ec2bf8728815b) (w 0x251426f82d0838b 0xb460c884c1038a 0x18e43dc89650159 0x96445988d10c16)))) (q (q (q (w 0x20840e289450c56 0xb0449e81910982 0x2b41688912815b 0x2f145d1885e815b) (w 0x2b449086b309a6 0x96445981c5128a 0x64426088d10cae 0x52c4108c010b86)) (q (w 0x21fa056c2c1127a 0x3a4553419187c2 0x15be0c7854285a3 0x15fe49081690159) (w 0xa5441986750f4d 0x8b405686570c46 0x1b862f2853e8d67 0x24b4394c5a114c2))) (q (q (w 0x18bc128855b031e 0x15fc26582c1127a 0x292a2adc979142e 0xa9c4ad8c4d0afa) (w 0x257c2bf84cb0ab6 0x1aa44a0455b92f2 0x156c3db457d8baa 0x183c12b86391132)) (q (w 0xb0449e89450c5e 0x1ba435989408ab7 0x132c160893d1526 0x22cc3d3c57f128a) (w 0x1fbc2be455b8ab6 0x57428588410756 0x15e42bd855b1272 0x259426580ad0296))))) (q (q (q (q (w 0x18e43e087830f72 0x18bc3d388b30c1e 0xb0449e857f128a 0x7140aa84fa8297) (w 0x13fc056836306be 0x52e0a5857f0836 0x2e9a2adc0e50225 0x1ba44a04579888a)) (q (w 0x1cd4420457b928a 0x15f62bf80ad02ba 0x24b23d3cb9b1165 0x18ac31689450d02) (w 0x24f431c82c1127a 0x2442bd46818582 0x24f412482a70d66 0x74c2e6457b8582))) (q (q (w 0xae415b84fc8d67 0xd8c1af8ab704a2 0x2b421d857f09fe 0xa3614680ac86c7) (w 0xb0449e857b0f4d 0x1f043c1857c8f4f 0x15ec459860f0d02 0xb06160893d0f4e)) (q (w 0x67414685790661 0xd7c1b1842f0336 0x240c056843b07d6 0x1e9c0a589130582) (w 0xa3630284328297 0x2514269815510bd 0x15fc0a584c1038a 0x32c35d40ad815a)))) (q (q (q (w 0x7160228b0c8297 0x2122160c4ef12e1 0x99c115435f8122 0xd8e31f8a608457) (w 0x24da2bcc5a11109 0x58c42d457b8b8e 0x96c018457d82a2 0x22b416088ba8aff)) (q (w 0x1caa160c84f1172 0xd420dec283037a 0x2d9c35a8283861a 0x1a0616e80ff01f6) (w 0x22940d180d30f41 0x1cae11689ff049e 0x1e9e178830d1531 0x20a2410cc031091))) (q (q (w 0x210640788271552 0x1f9a42fc22d0ce9 0x22660ae887f82ca 0x20c4459c64b17d1) (w 0xd8c49148d19176 0x24a414a89dd13de 0x2cd462643639342 0x1aa449189038e52)) (q (w 0x1edc50b897906c6 0x24a4395891d0c72 0x125c49382951342 0x20f4317860d08f6) (w 0x1afc11686270cea 0xd8e2bf88ad1036 0x2b32395c0ad165d 0x3e45be872b0a5a))))))) (q (q (q (q (q (q (w 0xe5441388070c4e 0x19ca489c4890916 0x2df40c3872b0a5a 0x217c42349218c46) (w 0x15fc48989210c4e 0x1224245839508f6 0x93242fc06306c6 0x722489c63f1726)) (q (w 0x2b412682af056a 0x24b60ae88309243 0x18dc245885f15e2 0xd8e35f806306c6) (w 0x31c24184951531 0x20864108828818f 0x217e1ca862713fd 0x24e61c483910b8d))) (q (q (w 0x1ba2101c2030e11 0x2dec493893d9526 0x8dc1b180b300c6 0x25163248b629283) (w 0x14a4b8c5970a69 0x95c4564053812e 0x25064a08063012f 0x1c4a549cb7b101d)) (q (w 0x178c33c822b0722 0x142a115cb810bd2 0x98c33e45e38712 0x178c1d742638c92) (w 0xeba566cb811553 0x19e408283910dca 0x2e040018649128a 0xc55443af808a)))) (q (q (q (w 0x217c45c4aa99702 0x7ac0f781b490bf 0x25604a814683df 0x81c18e853b0369) (w 0x7bc3868095180a 0x2a4a04acb810cfe 0x81c04e41479132 0x25415581450e1a)) (q (w 0xc38987070e76 0x51c2f180451702 0x1b9408e810510be 0xebc55486d90dde) (w 0xffc4fd84870912 0x7c01680250056 0x1cd405980a7019a 0x107c022825706c6))) (q (q (w 0x26cc4af89790f06 0x1f0438186f90db6 0x2c7c3e187b90f6e 0x18bc30689410c72) (w 0x7e2bf800307c2 0x1c1439c830d05e5 0xdbc24c87750eee 0xc3418880ce804b)) (q (w 0x25615c8a9c8057 0x27610482050e11 0x33624984810e99 0x22b2067c2070405) (w 0x95c03189290122 0x26844934105803e 0x208208ec929115a 0x217c46881459342))))) (q (q (q (q (w 0x15fc23d84890916 0xd8c0598105003e 0xd7c418401f84ae 0x107c01681c4828f) (w 0x1edc4d9895f07fe 0x183431c8b1f0f72 0x6d600183e10c5e 0x314a0e2cb7b1175)) (q (w 0x80e31781ef8c1a 0xd8c00f81b5836a 0x7e082857f04ae 0x1e9a082c1c512a1) (w 0xc220e2c2ed0626 0xae45af42078b1a 0xc262ff89f085e7 0xd7e34b86ab1251))) (q (q (w 0x2d7a184c3090d1d 0xae434543639646 0x249c5be88ac875f 0x5141b188ba8933) (w 0x1334265848b10fa 0x95c00f84c10afe 0x137c4ce414588f6 0x22b44d0892906c7)) (q (w 0x11ec0a2881b124e 0x18c12b801f0afe 0x192c1d741458d7e 0x2e4063453b9176) (w 0x249c5bd88ac8173 0x514059825700c6 0x22ec34b853a818f 0x132c43e8b7b0a77)))) (q (q (q (w 0x51405980c7099a 0x31e12b801f0982 0xaca0a2c1691251 0x2b40e442b3815a) (w 0xac605682b08393 0xa3a36cc0ad0e79 0x2b4145428f815a 0x1b960568a7c8517)) (q (w 0x112a143c0ad050d 0x2b4522444b815a 0x1be6056896c8ddf 0x1f1a381c0ad1675) (w 0x2b40084739815a 0x1cf605688c68023 0x5a00ac0ad0029 0x2b40d84017815a))) (q (q (w 0x174605685d08363 0x1da23bbc0ad1795 0x2b43a04769815a 0x48605681208e83) (w 0x2c92298c0ad0a61 0x2b40b747a7815a 0x1f1e0568a5682df 0x31a056c0ad1451)) (q (w 0x24fa42fc1a70cae 0xda4286487d96ca 0x18e43e0878307fa 0x14321b4c62f0c1a) (w 0x1b0c0538425066e 0x1e0c3db895f07c2 0xd440168a550f82 0x1ee44b2887d06d2)))))) (q (q (q (q (q (w 0x217c1fe862f0c72 0x7c26484c30c1a 0x29e0d3857f0006 0x203c44cc1650fd9) (w 0x23465918248918f 0x16c19f83bb118e 0xda452a80a70626 0x1f044b28a6b10fa)) (q (w 0xff401686390f72 0xc12b862f0c1a 0x1324266885f0afe 0x69c00f84c30996) (w 0x31c30683f4803f 0x69c31783e1003e 0x29e5428920803f 0x18c456822d0c4e))) (q (q (w 0x7e00f80b304ae 0x267440d81591011 0x212414989fe8627 0x5740b4883c86d3) (w 0xff624486be87eb 0x8b458d86751079 0x15fc40d88ad0c4e 0x7c1fe81a704ae)) (q (w 0x1e8a00fc1a705aa 0x7c063485f8022 0x1b74140401f834e 0xa0629d88b8818f) (w 0x203205cc0b90809 0x2a22bfc01f0afe 0x96441440a9822a 0x58c45641159176)))) (q (q (q (w 0x231e0618a6f10fb 0x199a49fc155109d 0x189c139824715c6 0xe524a0c96b0306) (w 0x25b6413896b017e 0x15f441e81591055 0x31e32280c68afb 0x25941ff82eb1281)) (q (w 0xf8431c87b91366 0x2cc2bf862f0c1a 0x1afc2bf80b312da 0x25b60a888069283) (w 0x27ee40788090192 0x30c514c151109d 0x27ee26689fb14de 0x206c40780c915e5))) (q (q (w 0x217a522c94113f6 0x291242fc017002a 0x1afc4a089fb118e 0x250600f8030918f) (w 0x17fc15982d30d15 0x189c4b582470522 0x91e05984c10306 0x273a4fdc15d1085)) (q (w 0x554266893f0192 0x295e06483f4948b 0x25041238a451412 0x5544414247918e) (w 0x5160a2841b148b 0x91e35f8247118e 0x91c463c4c105e5 0x29f44e2811494fb))))) (q (q (q (q (w 0x273a08ac2470afe 0x29f40a2424782aa 0x2de41174115822a 0x2cc0028940845f) (w 0x201c064880e939f 0x60c5244a6f94de 0x2aa615987c694fb 0xa02571c2b317e1)) (q (w 0x24408a84c10912 0x125c418887d161b 0x1f62591c091022a 0x187c3a04b258aaa) (w 0x192c34a868b0586 0x2c344568b231172 0x45423d84c10122 0x2c3612c881a8d2b))) (q (q (w 0x57408a84890d2a 0x4542448497107a 0x2cbe2aa891c9647 0x1a3c411859f1109) (w 0x2d4c162864b0d26 0x130412c88271012 0x1eac38b84c9099a 0x18bc30686390f7e)) (q (w 0x4542338501090e 0x2c8c34a8b0d0d2a 0x45424582469677 0x249a59dcb3b099a) (w 0x2c8e5918b3b118e 0x207259dc2590d29 0x2cec5794b5f8aaa 0xbcc4134b3b9646)))) (q (q (q (w 0x130459d849704b2 0x2c8a34ac695022a 0x29f234ac69502d2 0x2c8e1498a7d8c4e) (w 0x24a259dc5551269 0x125c424848902c6 0x1dca5b1c695022a 0x122c4fa884901ae)) (q (w 0x8b414a88a51106 0x2b43a540d78c46 0x22ec0bd80d71252 0x106c12c895108f6) (w 0x2d8c00f88a1022a 0x1a540a286951052 0x18346188bc8815b 0x3f458f40d78c5e))) (q (q (w 0x18bc3068980822b 0x268408a8878828b 0x16fa34ac48908f6 0x17e4108821f1102) (w 0x30e44c682d7074e 0x20c415c86970536 0x15fc34a82811172 0x1224420848b08f6)) (q (w 0x1f1a34ac0ad028a 0x1d2e15c82d7042e 0x1a5c3a582990f8d 0x96441387c78572) (w 0x2b434a857f01ae 0x87c0b782d68d2b 0x6d435f48798572 0x211c43c8842836b)))))))) (q (q (q (q (q (q (q (w 0x2a741d384fa914b 0x57442344fb919e 0x22941df87e696c7 0x1a5c0ae81650a16) (w 0x18e43e0878316c6 0x7c150862f0c1a 0x1a540a284890916 0x5400c42a1815a)) (q (w 0x22b234ac011002e 0x24443e48a5800a 0x1afc0488a6e90fb 0xb025b1c2a110fa) (w 0x24424b880f01fa 0x2d8c58f887d028e 0x28220a3c2a1015a 0x51e15081470122))) (q (q (w 0x2e2160c22d13d5 0x18341f0830d038a 0x2c340a340b98906 0x8a4054487d8542) (w 0x2d8e0648b1a8153 0x249c34b829905ad 0x2aa410b83f516c6 0x21f400f88930572)) (q (w 0xe12150c1470542 0xc4428a881505f6 0x144c27684e50a1e 0x1e2c40e81e103be) (w 0x66c0ce82d7075e 0x94410b85ff046a 0x1a8415c8aa9049a 0x51c150857f04b2)))) (q (q (q (w 0x18bc30683e1160e 0x51e1508169015a 0x26420f0c2350e8d 0xabc0e442a18c3e) (w 0x2c7c07e88d085f7 0x20a412c88291176 0x6d21c2c147015a 0x6d645d88210916)) (q (w 0x2542289c48b1091 0x2b449480d7036a 0x5a40a38385020e 0x57c42441b5870a) (w 0x6d449483e102ba 0x2b61c28147015a 0x2b20a3c3111675 0x172a056c38502d2))) (q (q (w 0x132c06b41b58b4a 0x120401586ce870b 0x208654988268aff 0x268c5b3838906a1) (w 0x132c060850b1482 0xe14410487d85ba 0x132c58f80b310fa 0x257c52587c10f06)) (q (w 0x18bc30686390f6e 0x29f21c2c3e1015a 0x100c24583fd072a 0x1ee44d983e1070a) (w 0x2504317860d0c72 0x20c407e8a28872b 0x132c58f8395101e 0xf841c284030916))))) (q (q (q (q (w 0x2b431c87b91366 0x25021c2c62f0c1a 0x65c57c43959646 0xe544158a7d0dca) (w 0x273c58d84df1282 0x180c1254395815a 0x22b40ac884e87fb 0x137c1c2839510fb)) (q (w 0x8b44904395815a 0xad40cb8ada91a3 0x26224b5c96b15ce 0x137c1ca8989938a) (w 0x21f44a08385015a 0xe5605684df070a 0x211a43ec93d0159 0x2cc4b5499196f6))) (q (q (w 0x21f64a0839510fa 0x99c3678539000d 0x99e32089790cf2 0x71436785391769) (w 0x183415681010456 0x1c4c39781f1008a 0x25e433c839105b6 0xf84317895f083e)) (q (w 0xb6c1c8871304ce 0x25e4202841f0cf2 0x124c24089b312be 0x1afc58f87b90f6e) (w 0xf8432086e90c72 0x8ae056862f0c1a 0x8ac4a083851311 0x27ba133c39510fa)))) (q (q (q (w 0x1cbe311829515ca 0x99c08a89c5104d 0xe5443e822b1282 0x99e0b18a6e822b) (w 0x203c0ac8ac5109d 0x2b41c28115115a 0x137c265899d022b 0x122c4c84385815a)) (q (w 0x35e0ae814501ae 0x35c49e8c61124d 0x15ac42140d782d2 0x1e0c6028a6d106e) (w 0x18e424587c10fce 0x594317860d028a 0xad417d439582ba 0x249c0bd89f305f7))) (q (q (w 0x38c11583950f42 0x5a406b80b301a6 0xe1408a8941015a 0x574101883081af) (w 0x158c45a42039412 0xe1406b82028457 0xbc459c40d7822a 0x2d406086c2822b)) (q (w 0x80e16d8a54816b 0x15fa1c2c5a90cf5 0x18bc30683e10c82 0x132c4ce439585ba) (w 0xe522bfc0ad09be 0x8a616d81c50452 0x20221cac2590f15 0x15fc26f815904b2)))))) (q (q (q (q (q (w 0x132c58680d7015a 0x15fe05680d70afe 0x2ec06586bb0199 0x9323d0c40507fe) (w 0xc7429c85f1044a 0x120406682290e6e 0x1e843208191054e 0x1144bc8be70722)) (q (w 0x1c5c4d9895f083e 0x3361f0860d0c5e 0x98c05d80cb1429 0x334511840304f6) (w 0x107c5f3804503e2 0x26cc4b2895f12f2 0x1c5c58f87b90f6e 0xf8432086e90c72))) (q (q (w 0x35c056862f0c1a 0x58c41f40cd8afe 0x57441e4191833a 0x1143618acd0453) (w 0x107c05d80c90196 0x257c4bc8783080a 0x1ee43db87c11366 0x18341f08639163e)) (q (w 0x15fc06b80ad0c5e 0x9ee0b481070006 0x1ee44d982670809 0x18bc30683e10c72) (w 0xc7613d80d7046e 0x2b3229cc23704cd 0x2ec06580450d86 0x25e43c18405083e)))) (q (q (q (w 0x1edc3e089b312be 0x18e438b8b1f0f72 0x2b4317860d07c2 0x2c32065c57f01ae) (w 0x35c13d80cb063a 0x644323834e8197 0x9627f82db004a 0x2e400081010625)) (q (w 0x2c1418880250906 0x13fc1b782db05e2 0xf84317841f008a 0x15f407e8806804b) (w 0x2e658f84ff02c6 0x964411856b1029 0xab407e881c8323 0x1b7c128872d033a))) (q (q (w 0x7ac0e78649054e 0x24e42e586790cfe 0x240c5da83890722 0x9405c84830322) (w 0x25e43d5841f008a 0x1efc4d9895f142e 0x18e458f87b90f6e 0x2b4317860d07c2)) (q (w 0xb6c066857f01ae 0x960b480cb06de 0x122c0e28101048d 0xb6c1888b2f08fa) (w 0x257c20f80250196 0x18bc30686390f6e 0x2e62bf8b1f07c2 0x15740c8c15d107d))))) (q (q (q (q (w 0x7ae0ae8836838b 0x9ee0f5856b13f5 0x297c491856b11d5 0x7aa13dc3e104f6) (w 0x157448e41c5838a 0x240c0e28a5f11d6 0x285c4bc80b904f6 0x18e43dc87b71366)) (q (w 0x2b4317860d07c2 0x2e6012857f01ae 0x2cbc23e800116bd 0xf8420f8b050622) (w 0xdbc16d82f10c5e 0x87c35482d68003 0x2814481844b1246 0x216c2ae82b7123a))) (q (q (w 0x206c49388eb01fa 0x201c1038822838b 0x122c23d8259104e 0x25e450b886f038a) (w 0x1edc4af8001019a 0x183431780ad0c72 0x15fc06580b9004a 0x178c5da427b81ae)) (q (w 0x71423e827b1206 0x285c1b782db019a 0x1143e0878312f2 0x443783e1083e) (w 0x18bc31c87b712be 0x32c01280b90c1a 0x1d32000c0ad0afe 0x32411440258df6)))) (q (q (q (w 0x5a406b86bf028a 0x206a056c0010afe 0x1f043c185390a0e 0x15fc30686390d7e) (w 0x18bc06b800104b2 0x600f8031015a 0x24aa056c36b0675 0x15cc0c7819d0a7e)) (q (w 0x89412740b98aea 0x15dc3dc85f10172 0x1edc50b857507c2 0x7c44b860d0c72) (w 0x2092000c62f0002 0x172a00fc845017e 0x8b405340b99502 0x2fe2b388b6814f))) (q (q (w 0x2812065c1150809 0x33614886e505f6 0x154445740d794fa 0x2fa0e2ca61028b) (w 0xca114c00101ae 0x1752019c1c914d2 0x1cc46e427b8b72 0x8f62d0823c855b)) (q (w 0x18ea18ec5970391 0x160c109434f936a 0xafe15f8a9a8427 0x1334616436b909e) (w 0x120e14d88308713 0xdaa29cc46f0971 0x217a1b5c4c1099a 0x1f2a256c49f095a))))))) (q (q (q (q (q (q (w 0x149c17245778bbe 0x15fe2aa89308afb 0x21122dcc1691249 0x55441245e382c6) (w 0x57442245f18002 0x133437dc15f0d7f 0xf8441285f110c6 0x16263cb85888be3)) (q (w 0x1c5e1dc89bb12a5 0xc444a985e50b4d 0x169e2d084cb1462 0x2012396c3bf0a19) (w 0xec452a479782ae 0x1e343f089028f43 0x271a437c76b14a6 0x21144008a5f0776))) (q (q (w 0x209243ec15d02ca 0x30a435f48978b72 0x24e64e384029257 0x225a49ec0c90d7d) (w 0x17c600082290be2 0x200424b8065052d 0x3f40b1816b108a 0x41f0815910c6)) (q (w 0xcfa44bc0c30c2a 0x20c234810d0d02 0x1941dd8b89010e 0x200413e8137026a) (w 0x1bac0a88157108a 0x1d7c3a287630dea 0x30c20189b30efa 0x225c492848907c2)))) (q (q (q (w 0x20e00082290c2a 0x19c414b83390a09 0x20c43180fd099a 0x1d644d9895f0efa) (w 0x225c49284890806 0x30c30a800107c2 0x15ac47a40838452 0x17c4000894d0106)) (q (w 0x76c2ae88748107 0x21c08c835109ba 0x4dc09a88f50d86 0x2a4032805700ba) (w 0x9f43b182970dea 0x211440087bd092e 0x218c07e816302d6 0x236c30a83e102b2))) (q (q (w 0x17c40618001129a 0x55c40041198452 0x31fc14bc72d10c6 0x122420189b30efa) (w 0x20c4a38119124a 0x18541f085f10186 0x159c000894d0452 0x4663d98a6c8107)) (q (w 0xce618c83171531 0x11a6188886f083d 0x251c4a7818b0afe 0x15fe626893089bb) (w 0x19dc1f086a909b9 0x23d435589250996 0x432b89990002 0x25e448144dd8106))))) (q (q (q (q (w 0x16543b04681942e 0x13762b484dc8f67 0x266435584cb1249 0xee43d047bd8cae) (w 0x1014086850b0046 0x257c37589b30ef6 0x121c23e876f0ece 0x18cc3eb894712ae)) (q (w 0x195c30a89990d52 0x1e861f080c311b6 0x1eca437c15110c5 0x1ece33584ed09ca) (w 0x132c4318b53129d 0x141244bc4c1099a 0x253a481c77d144a 0x130426f894185e6))) (q (q (w 0x17403286b492d7 0x26cc086840500ae 0x1dbc3b386eb0152 0x18cc3eb8957092a) (w 0x3f4061861507c2 0x192c3d982f280af 0x8a430f8057129e 0x58c42285f111b6)) (q (w 0x25ac26e816b1002 0x4041815910c6 0x143c3eb894080bb 0x3f44b5805d08f6) (w 0x20c30a815910c6 0x411485f10186 0x240a02ec001124a 0x211452f848b1366)))) (q (q (q (w 0x2a644b83e102a2 0x87c2c982fb05ad 0x46631981188d6b 0x11ec4a386b5084d) (w 0x62c4a781db0232 0xa6c0b088010e96 0x20b42254119912e 0x76c4a788750e96)) (q (w 0x464422848b0fae 0x225c054886301fa 0x174054c0c30c2a 0x8a400084dd0be2) (w 0xd94065405d8106 0x1df43bd89b30732 0xf8451f83b90a16 0x303448e40838c2a))) (q (q (w 0x46631984688197 0x76e2e38a810a15 0x117a1b2c551107d 0x11a61fc84ff136e) (w 0x11a226ec6330d01 0x11a620d819f0c6e 0x11a42f8c0631035 0x5741b24469901a)) (q (w 0x159c23480c906cb 0x20dc2458bdc8d03 0xf840cf845b02ba 0x24ba3a5c4cb0c2a) (w 0xd3c201476f8aa2 0x157c3b7434f87c2 0x1d2c1b2848b069e 0x1544065434f8c2a)))))) (q (q (q (q (q (w 0x159c2348681069e 0xd3e2b281ea8197 0x23ca1b2c55f13f5 0x67c22d855f09ba) (w 0xf841a78a5f0eb2 0x1b241b2434f8996 0xf841a783110b4e 0x32c2b384690c66)) (q (w 0x18dc227819e869f 0x150c59a868286cb 0x1dac529878d0fc2 0x113e31983e1083e) (w 0x113c340c4df0625 0x30342af89230b42 0x32c1a783650622 0xaca065c56708d2))) (q (q (w 0xd96345834f8706 0x26e2227c29b1319 0x18c22f44698c6e 0x20a42348335183a) (w 0x185c20d83f9101a 0x7aa364c0cb0ace 0x233a3a5c19f08b6 0x57425c82b308de)) (q (w 0x185c07b898d0706 0x19c53a476f981a 0x116c2a888ec8f67 0x173c5ef47d7833e) (w 0x12e41ae846f0d0e 0x185c4e580f7131a 0xacc4b140f78c96 0x3dc14c85cf8896)))) (q (q (q (w 0x23e432587d70a6e 0xfe40cf8c0d08b6 0x220a22dc74b025e 0x1d144a987b30f2e) (w 0x297c3ac875f12be 0xf8420d815d1092 0x24d42af894b0622 0x116c45089290aa2)) (q (w 0x154407b445b981a 0x173e32585ce81ef 0x116c1fc876f0532 0x32e06586c90ace) (w 0x192c34483a7119d 0x31642ff872488b7 0x275414a82418482 0x43c30b8637033e))) (q (q (w 0x11a60658469033e 0x1cbc0cf851908bd 0x185c12046c9901e 0x22b42d388b48483) (w 0x157c2a88241115e 0x1c9660683e10c66 0x90639282411175 0x154445a85a7115d)) (q (w 0x22ec45686330abe 0xf846068241052a 0xcd420d83f90d92 0xc4e27f83128483) (w 0x1a0c0c782a715b5 0x294c3c687e10a86 0xc4c26f841f0ed6 0x208c40e85a10622))))) (q (q (q (q (w 0x67c22f855f0aa2 0x203c31983350836 0x67a189c6571082 0x11a41208313021e) (w 0x90606583e107f2 0x2754097829501ed 0x67c22c86370e96 0xc4e1fc876e81ef)) (q (w 0x16ec45a8717115d 0xdac24586890ba2 0x22b4418844b0566 0xc4c14c829b052a) (w 0x21040cf845901ee 0xfe412086770c96 0x32c30b865707c2 0x95401840cb8d4a))) (q (q (w 0x9062b2845e81ef 0xb6c08a43138c7a 0x1a9430b8312822b 0xc4e0c382fa85b7) (w 0x106c1fc82d505b5 0x32e06581070ace 0x21da16dc5ff1225 0x7ec2df436b8c6a)) (q (w 0x11a62b382d488bf 0x63231ec64d0cdd 0x11bc3b041d983b2 0x112c4e5898d06fe) (w 0x233c61c845b0b76 0x1a0e30f83830566 0x2112364c2fb0db1 0x1c9643e815d0916)))) (q (q (q (w 0x2094397c3e10df5 0x24c42a988f48e97 0x1c923afc0010196 0x1a0c4a784cb07c2) (w 0x2df40c389208d07 0x1a0c45b876f845a 0x449888250ebe 0x18c49246838196)) (q (w 0x402e889d0d06 0x1ef43a546838196 0x32c34186ab124a 0xb34124475f8002) (w 0x4341875f116e 0xb5449246838196 0x26cc1df8bd08ebf 0x95c018478d899a))) (q (q (w 0x1ece38d87768f2f 0x1f5e09082c91115 0xd3c22585bb1871 0x1a0c000893a8b77) (w 0x158447a46838196 0x25ac39785b8901b 0x1cbe412815510c6 0x88a43ac1f50b7d)) (q (w 0xb5c128816503e6 0x21de5be818705f6 0x12e4111846f1555 0x88e0b4816505ae) (w 0x20343978877116d 0x32c412893b00ba 0x1aac3a58924901b 0x285c4bc87288e97))))))))) (q (q (q (q (q (q (q (q (w 0x21143bd873490ef 0x1d2c45b8c0309ba 0x24943548947104a 0x20344cc87bd0d56) (w 0x434180cb0cae 0x137c0af875e8e97 0x20941f0815510c6 0x252406c93b00ba)) (q (w 0x20344a782b30f62 0xa6c422844b0532 0x32c3a58295116e 0x2123a5c74b05a6) (w 0x1d2a042c137010e 0x1334392474b8002 0x5a40aa892510c6 0x32c397472587c2))) (q (q (w 0xb5c18982428e5f 0x1c6c58b87770bfe 0x251c2d3875e8627 0x69c31a83e10626) (w 0x2c5c1bf82228627 0x272c4c68383069e 0x69c189894f0c96 0x2272111c15d07f2)) (q (w 0x27a445b82230452 0x20943a586830e5e 0x1c9445b42238196 0x20943a58223052a) (w 0x169c49242238196 0x1aa43558999128e 0x32c32b83e10446 0x43a586830c6a)))) (q (q (q (w 0x211402b88008447 0x26540b1816b09be 0x92a02bc0a9124a 0x6740bd80a985f6) (w 0x41c5a4417b845a 0xc4e06582230453 0x15a444e43838ede 0x32c47a80cb0706)) (q (w 0x1a0e2b088b48707 0x5c00880150ea5 0xe0e00083828e4b 0x22dc18980571139) (w 0x411180cb11b6 0x3fc07d808280af 0x251c49280c30f42 0x32c49d88b70f7a))) (q (q (w 0x1aac35483830446 0x234202bc00100ae 0x1dbc02b4083830e 0x8a402e889c80af) (w 0x32c4a780911276 0x15e00080570446 0x2a72065c5930391 0x193c18e42238b7e)) (q (w 0x165425a866a8453 0x5c62cb81708627 0xa3c3378229084d 0x88e22d82228453) (w 0x22b202dc05b14e9 0x168c5d9428f85aa 0xd601a808e863b 0x237a047c0e101a1))))) (q (q (q (q (w 0x8b441a40d1887a 0x12d609782468707 0x2f9a397c43b0f51 0x182c52c474b8c56) (w 0xc4e30f83128ebf 0x135a3d0c2df117d 0x182c31c44d787ce 0x1ef6318896e8f53)) (q (w 0xca406c6131571 0x134c53640338516 0x8a630f82288517 0xaa38fc6350e3d) (w 0x15c4109402b85c2 0xb8616e83388427 0x21da19cc6a90d69 0x15cc18e46b58c62))) (q (q (w 0x1ca63188728863b 0x1f122d3c6350b4d 0x1a8c575465b8cb6 0xae2ba802a8d47) (w 0xe222bac62b0e29 0x15c432d438981fa 0x115622a89c08cb7 0x93437c81710565)) (q (w 0x19b20b8c22d0d22 0x18454c47c583ba 0x109c32780ca906b 0x17fc12940cb8cde) (w 0x21de57481c88c9f 0x21f61168a850e05 0x222e41b80c9114d 0x9322cdc59b0021)))) (q (q (q (w 0xfb43b048978c06 0x2e605c850a917f 0x234606c83ef13f9 0x22b246fc2b908b5) (w 0x20a2481c8a90d46 0x244e26084cb05e6 0x26324b1c4b3171d 0xdc208496f8b76)) (q (w 0x26462a88af09313 0x10624dac4cb05b5 0x1ed6310864b0f6a 0x104a4dbc1a10391) (w 0xfb4556829d01de 0x2bc24dcc6210c9a 0x12bc3b049bb8c6e 0xb1c50249c18942))) (q (q (w 0x15544c849c78896 0x14e03880529323 0x167c15383fd0a99 0x1084379895b0616) (w 0xff64af89790846 0x17f41f78bbd01dd 0x112425481f90822 0x1e8a4e7c2fd0d56)) (q (w 0x36446e49d581b2 0x5400b82e293d3 0x1e7a50ac3070602 0x108437987f10722) (w 0x7c44ad43918c66 0x18cc1c886f30846 0x1bce3198a208723 0xe464af89790721)))))) (q (q (q (q (q (w 0x1e7e25084af10bd 0x288626a83e70845 0x17342e585871855 0x2763a6809d076a) (w 0x161e35d81030fe1 0x256c33f8ac7083d 0xadc42d84df144b 0x93c1288603054e)) (q (w 0x292e2aa82d4947f 0x1edc4af8979147d 0x1e5c0ce89290c72 0x62c52589250c1e) (w 0x28fc52588ac947f 0xab603d82ac947f 0x28fa529c1691321 0x103a51fc991187a))) (q (q (w 0x295631084a107da 0x2bc252cca050445 0x18141254a81846e 0x200403288f49527) (w 0xa64159816e9533 0xb9c077841682df 0x285400b8011002a 0x2ef2555c6210b2a)) (q (w 0x103a55cc6210966 0x1e5c4924ac58bfa 0xe9c2ea4ac7915a 0x112c3bb827a959b) (w 0x20cc40d427b8512 0x2b6e12d881a8513 0xa5458b85ff048a 0x112c06542458c42)))) (q (q (q (w 0x12842578a8a8197 0x2b9e15e8b6c95cb 0x188452a810f082d 0x96440d852b07da) (w 0x47420c85951516 0x43e494865715ca 0x2b9a08ec8df1251 0x13941794a558b7a)) (q (w 0x8ec4d081691556 0x90a37ec4a90dfa 0xa544f781830bfe 0x267c52a844a8487) (w 0x14824cfc4a90c42 0x1a3252ac449078a 0x295445f4ae58b7e 0x31ac37148bf83f2))) (q (q (w 0x12a43108a151556 0xc4c00a82e694ab 0x1b8c46882d10bfa 0xb462548a1514aa) (w 0x2df45d081870391 0x1b8e14a871b0f66 0x9ee14a827b10bd 0x277450f82991241)) (q (w 0x19c5d747b38b1a 0xf1c3f688a70fb2 0x2bc42a7885f02ca 0x18dc13d82950756) (w 0x9ee01887970b1a 0xa8a371c6e31175 0x1ddc16b8507054e 0x272c31f86e30996))))) (q (q (q (q (w 0x188413d8b170e36 0x128423d858d0c5e 0x9ee3cb87b3095e 0x224c31b8245158d) (w 0x16f4346424584f6 0x9ee14c844b0566 0xa8e16e82df083d 0x173a16ec2950905)) (q (w 0x279408242df8f6a 0x96c42082df020b 0xc402b86570f2e 0xa5413d885e85bf) (w 0x217c1d3809484f7 0x2104082829504f6 0x1284257879704b6 0x15c32b803105be))) (q (q (w 0xd3c0aa84fa812b 0x106c32b825b1082 0x1884325866f0942 0x25604a80310f2e) (w 0x1e5c12d81051081 0x25401880570cae 0x204c0d08250812b 0x1fb41df820d0172)) (q (w 0x22d417d844b02ca 0x132c31b879715e2 0x25414a82990062 0x39c053427b848a) (w 0x28c42f3811885bf 0x120e3c18a6c8233 0x13ee17e8451081d 0x163645a88331045)))) (q (q (q (w 0xa9c4da89ad0db1 0x22bc3bd89790cfa 0x27345e1850b0bb2 0x16f6265862f0772) (w 0x2e42e7c5531025 0x5943f683bf041a 0x132c31085bd114e 0x2f5a2c6c25b0b1a)) (q (w 0x16f62c083bf041a 0x92a2c6c8330b19 0x1dbc57846e38346 0x18dc3cb80310b1a) (w 0x25613d8095048a 0x9163108ac50cdd 0x1e5c12d82891159 0x161a04ac0951126))) (q (q (w 0x126a13dc7f10202 0x2e044a142898e16 0x16364ad89528b0f 0x1c2e27f86a90129) (w 0x226238dc833115d 0x1a5c082476f94da 0x15c32b84cb1082 0xc1c0c485348f67)) (q (w 0x2ab42cb81a30f46 0xa9c4da86d904a2 0x17643bd89790cfa 0x18bc31089cd0a16) (w 0x13fc04a825b0f66 0x1c2c3cb88b50772 0x46438d80310a4a 0x1c2c45a825b0f66))))))) (q (q (q (q (q (q (w 0x13fc04a8697020a 0x195c02b80310f2e 0x29842a9871a8db3 0x25e450986390bb2) (w 0x1dbc317877b0efe 0x1a5c08286d9114e 0x1c2c02b8657116a 0x1e5c018825b0f66)) (q (w 0x41641984ff012a 0x11ec28384dd0ef5 0x2074395852d0ce6 0x1e2c0c382fb0dc6) (w 0x3b406d822d16fa 0x21044108823052a 0x188432b810515e2 0x96c3d9870b0c6e))) (q (q (w 0x13fc04a87970062 0x3b6155867e812b 0xbea082c451174d 0x14b64f981bb02fe) (w 0x158c14281650fe5 0x158c04a46d98ad2 0x30140b287fe8dc7 0x183c31c87c10f06)) (q (w 0x1d22385c62f116a 0x183c285877b164a 0x1c2c4e683b90bba 0x25427f862f0302) (w 0x1632385c6e3066a 0x21822c6c95f12f2 0x2cd42c6471b82aa 0x604453472b8e3e)))) (q (q (q (w 0x1c2c04a84ff0ad2 0x1e0c36c850a8e93 0x1d2430786390f82 0x1b6638580950c5e) (w 0x15ee2b885730af5 0xcfc19d802305e9 0x1c2e46386d885eb 0x29123a4c48f1109)) (q (w 0x1b6620d86d90e16 0x14342e383730511 0x1efc3d587c10f06 0xdce3e380948513) (w 0x20742b184dd1045 0x8dc2ba89910f6e 0x2541b988291226 0x271440743738db2))) (q (q (w 0xdce1b986d9012a 0x8b414f8ae30ddd 0x1c2e12c83728ddf 0x1a5c15c887914b1) (w 0x1dbe36c8991012a 0x2f0c3d9c569114d 0x1c2c45d86e3116a 0x22ba371c0950ede)) (q (w 0xdcc371870b84b2 0x150a1b9c6d91322 0x271404a46d98616 0xac44f9409586e6) (w 0xdce26e87b68563 0x224a26ec01105cd 0x2b6a04bc095012e 0x224c04b829511b2))))) (q (q (q (q (w 0x1b8e16a8097812a 0x20a23b7c5e514c1 0xb1c5f847c793ca 0x43a410c6050896) (w 0x43e04a835f023a 0x20a208ec99f0df9 0xd7c087811d02d2 0x2be442d410f812a)) (q (w 0x4642a184df031e 0x18bc2b189230b42 0x285c04a88eb0622 0x18bc2b486390f6e) (w 0x1bf6087860f0dc6 0xdce31783730c71 0x208c0ac880909be 0x158c087860f02d2))) (q (q (w 0x229237ec6e30dfa 0x1bf440d88ad01ce 0x20ce0b480950dc6 0x2022420c6ab0485) (w 0x20a408c84df0562 0x36c14f86ef0f16 0x2054002838314fa 0x20cc411880f0ad2)) (q (w 0x36e37186fd0ac6 0x96445681830931 0x22ea14fc0950cae 0x12a4310811d1082) (w 0x96414f809506be 0x1e4208ec6e301b6 0x210445a811902b2 0xa7c2b184a90c42)))) (q (q (q (w 0x21043d942b184b2 0x188412c811d0562 0x1b8c06d829f0952 0x2540b4891c81b7) (w 0x1c2a08ec0db103a 0x47425486211082 0x1b8c04a80db123a 0x41c33b810e81b7)) (q (w 0x36c0bd8991147e 0x294c04ac097012a 0x12a4420409781b6 0x25437180970c42) (w 0x25e36e8710812b 0x10aa06dc3a30b7d 0x2c042fe84e9087a 0x24dc1dc857a821f))) (q (q (w 0x5ee5d88250823b 0x3da14fc07d0ab5 0x17dc21642b18ace 0xfac21a842a86bf) (w 0x12660ce87968707 0x19fa2adcc0b0859 0x9443d782a70982 0x1b76223819e8af7)) (q (w 0x103a0dbc1b705ad 0x1d6c1eb46e3942a 0x127c0fc835706ba 0x1bf648386ef87da) (w 0xd5c1ae86a707ad 0x28321ebc64d093e 0x22aa353c4ff18da 0x20644f7870b84b2)))))) (q (q (q (q (q (w 0x31b402b849f0c9a 0x245a353c0570d4e 0x1a9c02b8c6d08d2 0x14840b583d68d4f) (w 0x96440b43d7893e 0x1e4612c88a88e23 0x1bf4505881713de 0x1bbc27f864d152a)) (q (w 0x127c29083d707a2 0x14412943d18d4e 0x1934136812887af 0xa8417d88768253) (w 0x49c05784330662 0x5640b181290026 0x1934297849f06ba 0x138c1e8843d07e2))) (q (q (w 0xa6421340af8d56 0x188423041278b26 0xf444e3866f0c2e 0x127c32686ab08ee) (w 0x4a616a8169015e 0x9b62fb88210cdd 0xa8645480571155 0xf4640c8259122d)) (q (w 0xf4402b8711120d 0x185c230c6210542 0x5a405789ef1422 0x1aac16a826d08f2) (w 0x271c094849f0c9a 0x271c337412985aa 0xb54094845508c2 0x1aac326849f13de)))) (q (q (q (w 0xa82057c169015e 0x4a602b80950e22 0x1d52136c4e5075d 0x22da22ac09500ae) (w 0x11864548903012a 0x251c4c881191261 0x25435585630486 0x90e16a86210952)) (q (w 0x112417988f5129e 0x13fc4ca896b0a22 0x91223bc6a3012a 0x2df414a8ad90a66) (w 0x2d62122c4a90d56 0x22fc4e783c50742 0xd4c31084a90d56 0x11e412188f488f3))) (q (q (w 0x91416888df129e 0x25435180af0d56 0x1a8c4ca896b08ee 0x1182121c4ff012a) (w 0x159c48389c504b2 0xb54121881709fe 0x10b427382d08487 0x245c122c3eb086a)) (q (w 0x20644e2870a85a3 0x1aac4e282d1048a 0x1a8c16a8243015e 0x1b443c88906848b) (w 0x91447d8817138a 0x4aa121c24305aa 0xfcc12680b1055e 0x166c213412b846a))))) (q (q (q (q (w 0x10b4217850f05ca 0x30ba122c43d12fe 0x2ec4273842d0a32 0x1aac05782451606) (w 0x17f42fb89ac848b 0x248412782c7048a 0x4ac4f58747049a 0x2bc355816302b2)) (q (w 0x2844588866e815f 0x17fc2fc8605138e 0x3232057c6ab015e 0x3cc057412b8c56) (w 0x90c1fc8163138a 0x9161d185d4815f 0x15c1e889c51155 0x2be05782430ace))) (q (q (w 0x92a121c62b1235 0xb5c2ff873d03e6 0x26dc2a642af8cde 0x2bc16a42d18a4a) (w 0x2e7c02b800888c3 0x11860b484608013 0x11de306860f1151 0x199a23cc56905a9)) (q (w 0x103a24fc6650bb2 0x139650a84a9894e 0x2c61f982350161 0xfce17282e70855) (w 0x12443aa86b90031 0x197a288c47b0912 0x162a063c49f018e 0x1dda28cc70f0f36)))) (q (q (q (w 0xeec51d452f8466 0x162e32182128a67 0x166e24882790cc6 0x23ea2c5c6450b15) (w 0x17de26084df1582 0x199651582d511f9 0x239c33281651689 0x30ec3ef87ab0aca)) (q (w 0x2c6447f8905111e 0x30dc48585f70abe 0x24222fbc5510ace 0x215a2fbc5f7033e) (w 0x17de2fb866582aa 0x117a333c71f0ef5 0x17fc54d81c7074e 0x242c15c89f104a2))) (q (q (w 0xaec4e488fd1786 0x41c31b85f708b2 0x157c482855111fe 0xf9c26a8952838f) (w 0x15c04a88fc88b3 0x13d4278885e89ab 0x22ac04a82a08bef 0xc441dc8aa48d4f)) (q (w 0x2b61b780ac8d73 0xfac63d8c43085d 0xc3c19d46ef8876 0x183454646fd97d6) (w 0x2ee05d814a8e17 0x10ca0a5c27d0031 0x17f42da870f8662 0x1ef239ec68b0d1a)))))))) (q (q (q (q (q (q (w 0x100a3c8c9791666 0x25c107479b8f76 0x83e3d58884812f 0x1ece176858312b1) (w 0x1eee3478bfb0865 0x2f8c3bf85d917ed 0x14f2410c62b0a0e 0x197a18dc53f0636)) (q (w 0x96c3a84833962a 0x21de25584109083 0x1e2a43cc4e91625 0x18343cd488f84b6) (w 0x224e53e87508f37 0x2e5a452c8d317a5 0x313433f87890b3e 0x1eca45fc2e505d2))) (q (q (w 0xb9421747b38926 0xb9421948c785ce 0x11041ac48d185ce 0x231c33b836106b6) (w 0xd6617382e50866 0x15442aa884111b9 0xfca420c3590f16 0x25e43a584c10a3e)) (q (w 0x18c42d086390f6e 0x1dc430588410f12 0x147e57b88dd0d56 0x33412581b71491) (w 0xb5428f8627045a 0x32343aa41b7854e 0x110c21b88dd0a3f 0x1f741dc8a130e4a)))) (q (q (q (w 0xfcc31f8a6117ea 0x214c27e860709a6 0xb9c1748a97045a 0x21043c486310cee) (w 0xd541ad81b71516 0xc6a0dbc62706c2 0x23721f9c74d0e6e 0xd641ca444384b2)) (q (w 0x1d421cac1b70f46 0x9543c546ab8ace 0x1aac0db87a306b2 0xd541ad83950ec2) (w 0x54434a41b786c2 0x2a5c3d186151782 0x130427e878b0eaa 0x10bc21984470872))) (q (q (w 0x19dc17382e509fe 0xd541b0835b036e 0xd6460b8a8a86b3 0xd661aa836106b6) (w 0x23721cac59d0a69 0x103a2cec3591446 0x2a2c3aa8629086a 0x167423d8511092e)) (q (w 0xa5414987710032 0xd6c17382e304e6 0x2342288c35506c2 0xd6446e86e90982) (w 0x11842cec1b70ee2 0x19f431f8a5c8d57 0x167431182e705d2 0xd6446e862b036e))))) (q (q (q (q (w 0x134c54b88528b3b 0xd6c3558a8b0b3a 0x224a2cec36106aa 0x1d544fc878b04b6) (w 0x144431586390c1a 0x284c171835911ba 0x2732288c59d0fba 0x262c45f459d89a6)) (q (w 0x1e5c21984c10c72 0x18ac28887a30c1e 0xb940db835911ba 0x27e428f41b785ce) (w 0x1e8a1acc7150f46 0xae412482510932 0x12663b9862d0f12 0x1dc4288c4890a05))) (q (q (w 0x1d4c3aa8c390772 0x674222843b0b7e 0xae41288a05085e 0xb9c17285c30f2e) (w 0x1dcc2748a8b0982 0xd841aa835b036e 0x1aae04887a28a3f 0x147e0db87730a3e)) (q (w 0x147c3bf8a1306b1 0xd660db82e30932 0xd6c1ac8c510ec1 0x6dc3b9835506c2) (w 0xd6617382e50866 0x9643a880d70f45 0x3dc355449984b6 0xd6c24c87610ace)))) (q (q (q (w 0x6dc3b9835506c2 0x1a620dbc3590f16 0x15943b043598572 0x159412b88dc8933) (w 0xd541ad83610e4a 0xd842b487248a3f 0x1d4434cc35506b6 0x3ac20b451f8a3e)) (q (w 0x3ae314847b0922 0xb9c1718b1d111d 0x1aae00087550ea2 0xd843928451111d) (w 0x1a643a8835506b6 0x1a6428f87a30d56 0x6dc5cf80010eaa 0x12641b0835506b6))) (q (q (w 0xd541ad83610e4a 0x159c03187508933 0x1dc40758a668a3f 0x1dcc3a281710f02) (w 0x1e241888bc3067e 0x147c54583b90aa2 0xb8c471878b00d2 0xd6c0db8b9f05ce)) (q (w 0x1d4424c836106aa 0x26c442940eb8ace 0x169c38b8773099a 0x126411683e10912) (w 0xd541ad81b7173e 0x9bc126417186c2 0x3e40788a8484df 0x9bc32a869b0e06)))))) (q (q (q (q (q (w 0x1d543c481711516 0x6dc07580090ee2 0x181c1ad835506c2 0x187417482e7045a) (w 0x6341ca40098aa2 0xd6c2348a8a81d7 0x2a82078c36106aa 0x16fc0d282c50c9e)) (q (w 0x18642b380eb037e 0x2417182e90b86 0x13042d387730a6e 0x122438b84cd10a6) (w 0xf8424c80570ee2 0xd541ad81b7173e 0x1e22075c0f106c2 0x3ae07580f18aa2))) (q (q (w 0x2e7c3b98bc301e1 0xd6c2348a8b036e 0x3c624c836106aa 0x95428a869d02cd) (w 0x159c3a880f10c36 0x243d180eb0eaa 0x261b0835506b6 0x3042075c78b0886)) (q (w 0x1ea43db8979142e 0x11543b884990c5e 0x6dc5cf800911ba 0x3c61b0835506b6) (w 0x3c607885550f11 0x1e8c07880910ee5 0x237412d875101d6 0x1042075c78b0012)))) (q (q (q (w 0x2a2c34a844d011e 0x3c623d847f090a 0x2c74255814b0f45 0x140a07cc44d081e) (w 0x2a2c0b8c3b90986 0x3c4331862501f2 0x182c17382e30c86 0x1ee44b280010eaa)) (q (w 0x1dc43d487c10f06 0x6dc5cf862f08aa 0x23741b0835506b6 0x3c607584990012) (w 0x7240c387970f45 0x181c109865303ce 0x1b3c2aa822504ca 0xc4420e802b0f12))) (q (q (w 0x189429a873305ea 0x160c3b984c91642 0x197c31d85030b02 0xb643a782e90cc6) (w 0x1d5430582e705c6 0x1ee44b287b70002 0x1ea43e0878314d6 0x2e7c31784550ee2)) (q (w 0xd841aa835b036e 0xee4078800911ba 0x23c436402b8932 0xac23d84910d2a) (w 0x43aa82e705c6 0x6dc5cf84550ee2 0x23741b0835506b6 0x3202015c0eb0012))))) (q (q (q (q (w 0xb9c0158a8b089a 0x2374000875501d6 0xd6c0db8b9f0012 0x3c6171836106aa) (w 0x11ec255814b0cc5 0x113458e87a301e2 0xb9c171802b1516 0x259400087550c16)) (q (w 0x11543b887a90f72 0xd6c0db8b9f0c5e 0x2446e836106aa 0x5a425e402b81d6) (w 0x5dc11f80b3082e 0x127c2c086250a6a 0xb8c174801904fa 0x43aa860b05ce))) (q (q (w 0x1ee44b287c30d9a 0x18bc22a87710f52 0xd541ad81b7173e 0x3ac00488dd06c2) (w 0x299a078c02b0bd2 0x18bc3d487c10f06 0x237422a87710932 0xd6c0db8b9f0012)) (q (w 0x21da07cc36106aa 0x23c07c8a8b089a 0x43aa82e301e2 0x6dc5cf800911ba) (w 0x3ac1b0835506b6 0x2ddc0f680c6811f 0x31e32c85c70b9a 0x79c29a81870065)))) (q (q (q (w 0x31c24f85810b16 0x4bc26484cd10a6 0x2a2c25e83b90a06 0x2c740738417089a) (w 0xba404787a30c52 0xb9c17182d90e9e 0x259400087550c16 0x1eac3e087830f72)) (q (w 0x126431787a90f7e 0xac320877301d6 0x2446e84550ee2 0xd541ad81b7173e) (w 0x11ec436402b86c2 0x237400087550056 0xd6c0db8b9f0012 0xb8c173836106aa))) (q (w 0x12440b48a8a8067 0xac01980e10032 0x1dc4000875501d6 0x2e7c00488dd08aa) (w 0xd841ad8355036e 0x662fc89ea8013 0xae2ef85e70849 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,548888),(2,12148088980),(3,27112816739),(4,80273342496881),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,16443056263),(15,9150287705672744869909),(18,10884056434532395089986),(21,1540298698364862486),(24,1376296),(26,108313439338637),(28,118761685328007),(38,851250156950986844),(39,1035941177416278159),(41,7305671852796144656519),(43,16979255381),(45,99136086609449551411879943),(46,1116985623434682453),(49,1843241),(53,1040453574210543748),(54,178283314408939000453610389508),(55,37783211994024354570174524),(65,1482917),(66,386578382959305066761281567924922548912145),(72,2089141),(74,139102516093015),(75,32038674262801896899411984),(78,539068416266718458408634578121970246172713),(83,16376045716),(84,11946786982),(86,1477231810236194886),(87,139103321792664),(88,118207835963539),(90,15089819494548301324294),(91,124824616379946375282081811),(92,4169459609949992255536),(93,14647097636781151133702),(95,98967388880948),(101,9445872510601608790190),(102,12685058217),(103,14610298719827592028177),(104,1040455223679312073),(107,1482921),(109,1080995317645107374),(110,138554573168781),(118,14093884489946221633567),(121,954862087519273109),(123,11274723353),(130,959377232891158676),(132,38387896287284599861264464),(135,1148541614467653830),(138,262470492295739760873408970758),(140,4685981958111276752969),(142,1657456611449118793),(144,12483698857),(145,1139531116677685405),(146,9224371956933029240979),(147,1153060609002799277),(148,9335016370583538442327),(149,206716709838933),(153,29319845686868234897358860),(161,703178657696796512912113115156),(162,136901278089268),(163,9371707167056549453895),(164,2150128559605231334346751075393563),(175,3579091735399373381661),(179,1153058410180812953),(183,140204713058493),(184,106389641527147773230243913),(185,17114833134),(186,1585320400853270557),(189,1035941177416278206),(192,1008923426667438233),(197,139654620700759),(200,126454105686044),(202,1324083581899038726),(204,623986463087110181094920208444),(207,16980582616),(216,140203907596460),(217,3449191),(218,13577312601638340788271),(222,37480611392548597035008028),(226,945861452287701431454964367412),(227,136903425990740),(228,12483674284),(234,38387896309796550080167998),(235,77380661434358717948068013),(236,851279296895164548),(237,4169459615997507649616),(240,15503532179),(245,109961431023644),(247,4464643543926364086301),(249,140750106255527),(251,8486475169637500076200),(252,1013430876733325513),(255,131957436235919),(257,32039854985043498058162180),(259,139104395952285),(263,8620331124837915797663199229739074),(265,309519165997544756919495245870),(268,123314603042287727034376258),(273,77380661434356521609183406),(276,1153060607593136285),(277,98967388815412),(279,886453928529969478109954899991),(280,77077544414117043620905126),(284,114852565098911130903347229),(285,140204712829085),(286,108203546882511666299068486),(288,9187487474335262343320),(289,1144031961217425494),(290,77380144848943670346965168),(291,10267901980),(292,1556661),(303,37783212016542351700336700),(304,36574286124867380379779103),(305,14093884494344268259387),(307,1013408882406105109),(309,124826092160020613624643610),(310,1153061709118447835),(312,17114218662),(316,14020088509750529450013),(317,8052963399303364416785811996139524),(320,999898081779482676),(321,1010191111911895880212456988738),(322,1080973868241920017),(323,12685000861),(324,4203859268754592015648307217130963883231035420),(325,12987079847173117173777),(326,122060220711091),(327,98967321575476),(331,106394622251642011513487390),(334,9003002018649834406021),(335,972894630990520453),(336,1139528367697461300),(337,1540295950055694403),(338,1135011022027219100),(342,9150346253019401756792),(343,9445872510600199258300),(344,16710541337),(345,17114325164),(349,977347095474798616),(351,1148555360644874399),(352,12148088967),(359,12101528030949210136644),(360,1071983718196265132),(362,1843368),(365,1720513054888607838),(366,139100904914972),(367,134154714259609),(368,262474421489161483201370275844),(370,109411205955716),(371,116008275722372),(377,17114833118),(381,1564844),(386,9003029034197599944837),(388,140203706269886),(393,1153060609606656157),(397,7261909810680282505964770405498952),(398,279808000370424893023302664236),(399,12027736550504854511622),(407,963883583378350214),(408,1035941177416278150),(409,1035945575865442438),(412,1139543212782223529),(417,1121517267924459668),(421,2056382),(423,17114833087),(424,15053020595190753755202),(428,17181958366),(429,113809252466820),(431,134705074340055),(433,689120568419278935),(434,1153061709319979230),(436,9372044967269266079772),(437,13208364209366475923529),(440,12101555048698482335814),(441,38387859407310000103342167),(444,9002984002601856114836),(446,65289669037080275546341511),(449,1013431976379195590),(450,115457101795695841719599151),(452,35666890761360860283920409),(455,108211847894818590116552783),(456,68623971425745345577507974570825662468),(457,68629144009654251201440942259461283910),(459,968384434159108228),(460,15237582624165011775561),(468,1148557009375518910),(471,140754603163870),(480,2271892346101135253292025345753104),(481,2271892347914856037619194541916176),(488,1117010365533306933),(491,109414159106183),(493,1080987069898621072),(494,14093884498193632993367),(505,3991994022093203357795498709281230757384749122),(506,10268442652),(507,2941257),(510,1022608294040697906403258064918),(512,1531274456545656852),(515,2352987320683521518265182873354252),(516,35062427851552446051024916),(520,990910679573102740),(524,9445881522748330311893),(528,1540282755446259734),(531,1153060608667254972),(549,16980091054),(551,1148557009576755357),(555,140754200207513),(556,12618144960200965808201),(557,1153061709319626942),(558,959370086871089300),(559,1080995317645164711),(560,2072801),(564,2040033),(566,129661795582611912733114394),(571,116560313131125),(572,1843401),(577,1932106369059242001),(591,1711436585126035516),(594,9335047910074916995096),(596,73752777004220180550230212),(598,9335065932723052249140),(602,10537345054),(605,1135030266232471708),(607,9187469459386929922181),(618,1139533859148005463),(619,12618104421206980812825),(622,8043730788922128744582),(626,604182749292372207810809282765),(637,9003002017000365564057),(648,12987070831177568526416),(649,9371648620262064889941),(650,981897982155882520),(652,37480722275684918933962796),(657,120960709206217),(659,13356122247),(660,14093884494345812033598),(662,792726454290940039),(663,16174702769),(664,1013429776953188487),(665,3579091728801498013704),(668,8265145769249046364316),(669,1139532763596046388),(674,4612231007314922348573),(683,81304430810679363213336642),(685,122060287959230),(695,13208620922792378687558),(698,206716709838901),(699,37783322710517593980764220),(700,61147063979169079613332034659308634178),(701,14094285368042250559598),(702,109413353537668),(703,945861151900920934069114224702),(707,1720514703551979614),(708,33853944816841031409844268),(710,124826276812127629019258942),(712,9445881522748665798861),(716,9003029034199143522468),(717,517249969260299925194123394567616422330397),(718,314473344338484013438058700831),(727,13503521126143398363182),(728,2089126),(729,117111478493331),(732,136349710483552),(733,140204712976573),(734,71633024213228284035801105),(735,1080995317645164718),(736,1144045712428351662),(740,348491185511900002340614545343300781195326),(743,8855342477870256480308),(744,1148557009576927422),(745,12987079838376689066064),(753,136354542321692),(760,83569326497816),(762,1022438075987951764),(763,9408843898519966613556),(765,1130537662727880868),(797,106390158108042179981795401),(798,9445872510600199495868),(807,16845881510),(813,462804790492092631454458246583918480490502),(816,14020088509751603191861),(818,116558500888606),(819,13023865238483448176678),(820,2535593389368158013301776670228502),(824,12618009843414641926169),(826,1098977826827378841),(831,1720444884026638398),(832,572009935610241048),(833,110512999104564),(834,1040449724912705683),(849,139104932864213),(851,1139528365549494324),(856,130868913414113694409064465),(857,13577312588992682000429),(858,15237582624166085640230),(859,32038674249289998237229062),(860,34155954870293305093595158),(861,1787965337157812228),(862,11400650838089163833364),(863,136349710483484),(864,1823994134176776196),(865,1842008532686258180),(866,1126034062429536443),(867,15385147574505182036028),(868,1892524),(869,114852565098911131373248581),(870,3547445),(871,124826092412252981700476978),(872,139104932864215),(873,1040449725517078681),(874,14315015698960621871108),(875,118761685827750),(876,13208765037980454543398),(877,3547409),(878,139104932782233),(879,1769972931565568044),(880,13208422764408774385702),(881,73752592545788292178264270),(882,12685058222),(884,572025880273731646),(885,3547417),(887,8486470664937689784454),(888,2892061),(889,115465033918152339079282710),(890,3547421),(891,38387564232372776082063408),(892,1153061709319479477),(893,614064505325804354452796882997),(894,886464204399436202458544152644),(895,3350823),(896,139654687866952),(898,14352044320389790793794),(899,14499618272979467206722),(900,1783483730447679532),(901,102763159216205216163799060),(902,1819512527466643500),(903,69521425950599287018160262),(904,954846692007116853),(905,14942340130748496445506),(907,279805582297442758076450619465),(908,277331515939624790701357154348),(909,131951663906846),(910,134153036538029),(911,15237474527328594370598),(912,38388007003775089955758153),(915,126035018123768025208995866),(916,115465624213973144219402278),(917,15237582618667923464265),(918,1585329197751697425),(919,968391028141875336),(920,1657386792661942317),(922,1585320401457291293),(923,3252551),(924,17114218668),(926,5192928280801130306443337251930246),(928,77380587633871626241040558),(929,3449161),(930,3481929),(931,15503605929),(932,500916249433740745755281598135933981966365),(933,14093884498194371297374),(934,14610298737421724516418),(937,900800198816596040),(939,9335043411426850447508),(941,1153060609002791125),(942,37783433354950489835978772),(943,14020097521899533074524),(944,1117012568181407864),(946,1482927),(948,140203907670193),(950,314474553264290115618882584624),(951,14093884491596093481054),(952,1134987379439861884),(953,1143994578694602878),(955,16174760113),(956,1080944183911415920),(961,3514721),(962,963850593599782998),(966,103065095523207542730907665),(968,15237758272249611034727),(969,138555176222832),(971,11275280437),(972,37480722203628425615786028),(973,102763306898248045389381652),(975,9335047913926496256052),(976,32039670540121858879045636),(977,810728206269186100),(979,1148555359906676908),(980,206716575621238),(981,3481969),(982,792726454291046533),(983,122060287959206),(984,16040575151),(985,940937193163764750515459170377),(986,9445881522747256512685),(989,631424986090592612631042310278),(990,14093884498193834369086),(994,77380587633871624093409445),(995,9371617095063800545304),(997,37783433390982036238073916),(998,1585320401322975249),(1003,11879653542),(1004,8486403092793753395252),(1013,1148538315999994054),(1015,14020097521897922011165),(1016,8052963399303364416785811996065796),(1022,1657386790648406055),(1029,7379269648765816537155),(1030,14020088513050473570349),(1032,633902378470284644474674446456),(1033,8855473082259450224692),(1040,4686017990756787798108),(1046,140754603008175),(1047,990910679573217428),(1049,7707919832438346697236615330168924),(1050,17614096554156082378927494518110494726),(1061,1535796200531001404),(1062,73752777004220180550230217),(1064,15237506057473788264470),(1071,981897982156111924),(1076,14021056788617746849869),(1077,5172564151737207329654103410704422),(1079,136349978918942),(1080,314474553264218049226603929629),(1081,900803498021822473),(1082,1080995317645164721),(1084,140202833797333),(1085,990909030104375444),(1086,140204108587156),(1087,85772174852112),(1088,140203236147369),(1089,1144031963700273247),(1090,7464233777429770583498205906436162),(1092,11946811561),(1093,7379508363184359145493),(1098,8117540287063193264261),(1099,1859774),(1100,98966314582032),(1101,1585336894333091871),(1106,8276094662233603991440655213150239),(1113,140204712886429),(1121,3579082725450735714312),(1123,972895726811005060),(1125,140754200223957),(1127,1153061709319749822),(1130,12544276913065118244884),(1131,38387896287281850679541840),(1134,1116972980930379896),(1135,140754603188431),(1136,38388006990260992337477694),(1138,1458335),(1144,118761685925983),(1168,1458348),(1173,614064505584184886568753209375),(1174,98966314582044),(1180,287231409033736142291944996884),(1182,9150274177279327641621),(1183,98966314582046),(1184,1139547060065779832),(1186,14093884494344268242975),(1193,12618036868861838114889),(1194,14093884498194169839678),(1195,12618104422856248696854),(1198,9408812373322977894601),(1199,3383639),(1200,115465033918161135172050969),(1201,1153060608667197597),(1202,3416445),(1203,3121505),(1204,309521886338974382107604516944),(1206,87421375184920),(1207,1148557009576845532),(1208,9335151503864080212132),(1209,16711950489),(1210,1540282755446104086),(1211,102763306875732796166021140),(1212,3383679),(1213,3137917),(1214,314474553190408551085338230815),(1216,4464643554371925950556),(1217,314474553190503138225136828496),(1218,119858781192347),(1219,134702322122872),(1220,8117540287062857785477),(1222,1148557009576755388),(1223,4612231007314922668092),(1224,15503622296),(1225,136354542321694),(1226,136347495694366),(1227,2352987313126665153439487945244684),(1228,141295700902008),(1229,2271904730338006202848682145497134),(1230,10268442654),(1232,140204712886453),(1233,193520556818509),(1234,262470492037476332793191841836),(1235,132505513427030),(1236,67103426624814251013980302),(1237,9445881521099398504638),(1239,968391031363379333),(1241,3416405),(1244,5132009245120630334746427953217688),(1245,98967322034297),(1246,35666890770370808653692998),(1247,977398225181523992),(1248,9335169515514951745656),(1249,3449173),(1251,16980091049),(1252,1121515609998917656),(1254,36574359997423613681320009),(1256,689132662241525788),(1257,1433769),(1258,64381941429492603098791988),(1259,14093884498192559169598),(1260,1144045712428294318),(1261,136905640345652),(1262,1153060609002799292),(1263,1153060608666992819),(1264,139104663568468),(1265,139104663273524),(1266,9371635122109512581172),(1267,2039848),(1268,74961259836229473207877752),(1269,11946762375),(1270,9371954918371362455710),(1272,2089138),(1273,12752068743),(1274,11342700679),(1275,1556627),(1277,131951663906844),(1278,9335025395928627650708),(1279,134153036538004),(1280,977365239832690760),(1281,3514709),(1283,9297843613625530097688),(1284,98966314942516),(1285,116558500986964),(1286,117658012614742),(1287,118761685827763),(1289,3449209),(1290,119861063303365),(1291,3383655),(1292,1728678),(1293,42208120870465346206040787860703559838),(1294,2105522),(1295,1153060608667254963),(1296,12618144968447303016470),(1297,572025880273715260),(1298,63477573954810790385986745141834735678),(1299,972894631594893460),(1300,98966583017502),(1301,13577312605487772540976),(1302,9335043411976606335181),(1303,9335151498367663227085),(1305,3137879),(1306,1585335794821480477),(1307,29319919527915765965029384),(1308,1589814653826416648),(1309,3579091732649990471688),(1310,1153061709319880926),(1312,1585336894333083733),(1313,262470492258846274375257702404),(1315,37783433390982036103757884),(1317,1892577),(1318,1153061708312854694),(1319,129661980135623791594889289),(1320,1724931989905834064),(1323,689103525250506773),(1325,118211795820692),(1327,12544222866021097578525),(1328,14093884496544566927454),(1329,990909029500231833),(1330,14093884489946423287870),(1331,1585329197751697481),(1332,140204578291884),(1333,3514697),(1334,1585329197751713809),(1335,810733705034899477),(1336,309521886338902317915691253780),(1337,940937193163764738970586939412),(1338,12101573072442572193800),(1339,99136086609449551411879961),(1340,1153058408234393753),(1341,12101573072442572193860),(1342,12617949353),(1343,14020088509750529646652),(1344,136350717378613),(1345,4169450602750603296816),(1347,900799097895395409),(1348,9335178535359059820717),(1349,1008926177124515936),(1351,6896643234174050055772321172045844),(1352,1974497),(1353,14161526950),(1355,1482911),(1356,9150485859658302169097),(1358,1153061709319880894),(1359,9002984002601855197205),(1360,1148555359906676895),(1361,2007230),(1362,3579091736498750930966),(1363,990910679572709509),(1364,17114169513),(1365,5132036479801457706109681142038680),(1366,1126034062429560979),(1367,1139528917520195737),(1368,122060287959187),(1369,4612235510914549719069),(1370,117658012532766),(1371,122060287959253),(1372,1153060609606721693),(1373,314473646569925403547489656873),(1374,9002984003701568995476),(1375,9445881521099398504670),(1376,1035949974583173288),(1377,4464643554371925950544),(1380,13208400242012121096262),(1381,1855527031841275912),(1382,77380144848951916751347888),(1383,8855337954475728314409),(1384,5192923329947888899567644306800796),(1385,75264118741675602070536359),(1386,12101573059248230899720),(1387,38388006841633956014825492),(1390,12544348966810663755796),(1391,139104932782293),(1392,73752444949314401467441285),(1394,633902377990588238712735776942),(1396,127006345150639),(1398,16711950549),(1399,16443228326),(1400,136351522816152),(1401,123705258901528),(1402,136905574064343),(1404,1360031),(1405,972895731106242695),(1406,139653412757623),(1407,118761685827731),(1408,140204511600855),(1412,36574286151890077655572502),(1413,210564597858420),(1414,1008889887535661109),(1415,1302567),(1417,123709958054101),(1419,1153060609606951100),(1420,8855473099851636269140),(1422,7969952822025031950489),(1427,140754603122926),(1428,15503605895),(1429,9372026932528314458153),(1430,108203214782563296289038374),(1432,1148541614534877394),(1434,516135),(1435,11946737727),(1438,8855121781692070961176),(1439,1585320400853270605),(1440,4686035992510107918365),(1441,9298239956233342033961),(1443,1153060609606951132),(1445,136349642825769),(1446,314471832406347153318309511188),(1447,77078171589914098054824056),(1448,633902378470284645574051872888),(1450,140204712845471),(1451,990909029500002437),(1453,1139528917520589001),(1454,1144034165945630846),(1456,1585329197751640141),(1460,14020088509750529458235),(1461,14093884496544902029359),(1463,1148557009576886460),(1464,959382182840967316),(1465,1040453574143418569),(1466,122060220833993),(1467,14020088509750529368109),(1469,16980025492),(1471,140754602655920),(1473,9445881516150925017278),(1474,9003002018100078477460),(1475,108312969494662),(1476,12101501001654058819601),(1477,127008023158985),(1478,4686036011202610970655),(1480,12618144951404268347417),(1482,118761685827679),(1484,5111771402567281864138860839272596),(1486,113945870734200160901775437),(1488,140750106263727),(1490,3579091732649990455304),(1492,972895731106521223),(1493,118761685950662),(1494,122060220833990),(1495,3579082725450735730696),(1496,1035941177416278183),(1499,9372080983420290474079),(1500,77380587633871627650302125),(1501,38388006981253792948256799),(1503,119688342092277903713206338),(1505,4685981958111478079561),(1507,9408965499558397796542),(1508,1585335794821480533),(1510,7822068058931142991945),(1511,1040450275608510599),(1512,1873550777609060432),(1514,1661881595122647120),(1515,34156139337734042524713008),(1516,140750240481341),(1517,73752444949314404689027219),(1518,35062427860563493932122132),(1519,77380661420845722727334094),(1520,134705074331846),(1521,38387896309803697107091548),(1522,38387896287281850679541852),(1523,14093884498194169970782),(1526,36574359997423613681303569),(1527,1585320400517718047),(1530,38387896287281850679427103),(1532,9445872513900345131181),(1534,1153058410180829337),(1535,12987016787982040137801),(1538,1585320401457192977),(1539,4686035998008270037021),(1540,170159960956085300133604519592278347857964),(1541,1728702),(1543,118761685926095),(1545,314471832406347149468475039764),(1546,1035941177416278153),(1547,16711950551),(1548,136904097587413),(1549,130870499888153826834022420),(1550,140204444647640),(1551,31133418946813199999639560),(1552,1715924790651093072),(1553,309521886338924840862301683772),(1554,314471832406347149468475236381),(1555,972875386315767943),(1556,4686035998005518393373),(1558,35666890770370808653692950),(1561,4612122919273994035229),(1562,131404995559591),(1563,17114800344),(1565,14093884498193834369118),(1566,139104932765849),(1567,7785431306752970793092),(1568,99517748977817),(1570,69521204589670402100879494),(1571,8486475169637500256390),(1572,140754200223897),(1573,108203214796074095909396553),(1574,14093884491596093440062),(1575,4169459609949858037808),(1577,36574359997414817386897437),(1579,6973432276342595633244),(1582,4464643554371925934160),(1583,36574359997414817252581393),(1586,9003002018649833898131),(1590,122060489294039),(1595,4685968444013859700798),(1596,534855084371945943980223701127),(1597,122060220833945),(1599,1585320401323089951),(1603,1360019),(1606,206716307161173),(1610,2105510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514247 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce02b86111299 0x1172047c0e50829 0x17bc53840c781ce 0x184435e823f0bd2) (w 0x4140a388f881d7 0x2acc2f389bd0f2e 0x18dc0c5841b1106 0x1432078c1550922)) (q (w 0x22ea07cc3b3091a 0xec4c440838106 0x51e07b8828820b 0x307a0a5c6af08ad) (w 0x19c569891b1106 0x594166880504a2 0x1c044a583b902aa 0x6fc49a81670abe))) (q (q (w 0x228430d818d0aa2 0x59e11b814b1252 0x14243c386b10e01 0x2cac12583bf031e) (w 0x201435682cd1296 0x5540b284571106 0x105423d860507d6 0x59c072803b020a)) (q (w 0x186c0bb814b1252 0x31b201dc4531142 0xdd41ec410589e6 0x253c01d814682cf) (w 0x51e26686b88077 0x2a9201dc5670075 0x20a0c6c4c9075a 0xee485894f0076)))) (q (q (q (w 0x20e49082330391 0x2d720dbcbcf15f9 0x139c2718a150952 0x1dca0f3c62507d6) (w 0x10dc1f585b31752 0x60c45042659216 0x60e12c825b1176 0xdc132826f9052)) (q (w 0x996485803b14b6 0x254216cc26f0075 0xb1c237866f0a8a 0x94464a84fd0bfe) (w 0xcac49481550a4e 0x2eac57d84c103ce 0xfac21d862518f6 0x279407087731092))) (q (q (w 0x242c01b82d901aa 0x79c63d42d98076 0x23e20f3c90b0876 0x20141dd80551186) (w 0xbac0b2811311f2 0x10ec20a841308f6 0x99416c862507d6 0x79e0f389291216)) (q (w 0x10bc23783a11429 0x9ba035c3eb00d6 0x420f3c03b03ce 0x2f6a132c4b10946) (w 0x220c4c7426f8c52 0x60e0c1803a85b3 0x127a137c3ef04dd 0x317a13fc27f0b0a))))) (q (q (q (q (w 0x1e1a171c60b0922 0x141c05985e91836 0x9f424880f11566 0x2544305815d1092) (w 0x24a40bb84cd012a 0x219a078c1811176 0x5a4078817782aa 0x79c48d803b1216)) (q (w 0xb62078c1831052 0x27fc1b482730922 0x25443cb88bb0c52 0x242c078891b012a) (w 0x22ea0c0c1e70076 0x3c40c08797152e 0x1f1a0c0c03b1252 0x22840c1803b04ae))) (q (q (w 0x3c416a818101e2 0x23e17f808e8077 0x1e8a078c5511265 0xbc57880d500ea) (w 0xd4c1ae84bc805f 0xe741ba885e8303 0x12bc207418388de 0xb6646f879e83cf)) (q (w 0x88a174c565114d 0x2a742a887b10abe 0xbd645c834f0d22 0x1c1c5df864714c1) (w 0x94a195c73b0e6e 0x14f40c7830b141e 0xe3c1f9434f8a7e 0x2f0c0a2435596c2)))) (q (q (q (w 0x22ec0a2c55f116a 0x1c9a1b0c2e905ea 0x146426286470236 0x1e844428209040a) (w 0x204c1878a2b0b8e 0x4340228551115e 0xbc417686eb0f56 0x2ebc3c3877d0f02)) (q (w 0x22d41dc8a671186 0x228c537848b0abe 0x41c17a88bb1162 0x159c44382e900d2) (w 0x2b7c45540459062 0x3ba08dc8b906c2 0x46c4544209801a 0x1b744074045808a))) (q (q (w 0xd8445588b9008a 0x80423d8c4e808b 0x165c17d82d7055e 0xbd445d881313b6) (w 0x157c45a83b90aa2 0x22e4022829b0d4a 0x2fd4514411b85d2 0xee408d866d0c7e)) (q (w 0xbd445d855f116a 0x11414d8551115e 0xba44ed88b90d4a 0x46e2958962808b) (w 0x806394818f0af5 0xc2c2a1818f0f5d 0x25e410084c10862 0x134c4274201942e)))))) (q (q (q (q (q (w 0x22e435182a0855f 0x22e43688045115a 0x1ef2022c045115a 0xdcc45a42a19616) (w 0x1a9c45c860b115e 0x229c2b584df0836 0x213c26f80fd1612 0xb540b48159101e)) (q (w 0x1a9c45c860b115e 0xbd623488b70836 0xd862a1818f0f21 0x7121b4c25b101d) (w 0x114320877b12f2 0xd2c344438f8a16 0xd621a5c69d0572 0x1ec42df43598d3a))) (q (q (w 0xae42a883a7072b 0x157c1a5c34b06b2 0xfbe1fb854286b3 0x29440e243f394ee) (w 0xfcc18584330982 0x23941288605031e 0xee45fa884f056e 0x2ff445a8813101e)) (q (w 0x22bc31886190abe 0xd6445d8641110e 0x22b446588a90912 0x7162a8804508d2) (w 0xe3e45a83b9071d 0x22ec0e281451155 0x51623488ad06b2 0x22ec0a286ad071d)))) (q (q (q (w 0x71623488ad06b2 0xfca196c32d1755 0x152445788130c62 0x18140c784330616) (w 0x203c15b824d04a2 0x51435688b5110e 0x22ac269884f0982 0xd6445d81c50996)) (q (w 0x213c0aa8469115a 0xd6445d81c509a6 0x22dc23488ad017e 0xb5a05fc8b705d2) (w 0x308a0a2c68910ea 0xb5a0e2c6110912 0xee42e342e98a5e 0x213c15b855a871f))) (q (q (w 0x2fa1f9c4c109a6 0x122462b43f78002 0x130445688b905ae 0x1a2c58085d10eee) (w 0x9342ff85f90466 0x22ac45d80bf0572 0x139442f43f787ee 0x11d4303441d8c4a)) (q (w 0x1052055c0ab085a 0xfac055841300d6 0x1072035c5250c4a 0x3c03540ab89c6) (w 0x155412d888680d7 0xc1c20a80e5101e 0xfac035832d0f46 0x2f3c3d1432d8c4a))))) (q (q (q (q (w 0x105406a8368882b 0x14d42aa8037110e 0x28541bc840f06fe 0x18941f5832d10be) (w 0xcb61f58c0f0a4a 0x1554196843b1375 0xda603188ac865b 0x1fb2221c5f70859)) (q (w 0x16435d444d85c6 0x10ec215405980be 0x192c550445587d6 0x11ec1d58c5c88bb) (w 0x18ac22e88ba890b 0x126628b843088bb 0x60c22e8485115a 0x1176353839f0736))) (q (q (w 0x1a9c1cd81830931 0xf2c63d816c8933 0x12cc33c832d1026 0x323431c88a90bb2) (w 0x1dec3bf89791426 0x11ec1d584d30a06 0x1a9c24c88ad0282 0x1a5c51e44998306)) (q (w 0x60c1cf84991176 0x1264315853a8933 0x2eb423b44998306 0xe6c24c884f08ba) (w 0xf5222ec6a70306 0x31b4219834502ca 0x217c23886a70306 0xf5622e84ad06ea)))) (q (q (q (w 0x10b224cc4450859 0xdd442f84710306 0x1e7c353863708c6 0xf5622e84ad07aa) (w 0xf54219834518d9 0x1a9c22e885f08e2 0x217a1a2c3750306 0x22b2068c3c501a2)) (q (w 0x217c1e283d598ba 0x182c1ba847b0756 0x22ac31783451172 0xf5222ec18316e6) (w 0x22ac317845d093a 0x60c23d83ab16e6 0xf561a288b90c16 0x18dc22ec55515e1))) (q (q (w 0x12dc238842b088a 0x445580d1064a 0xdd40c183d51152 0xcb425b40d1868a) (w 0x146c0ab83da87ab 0xf5445543db81a2 0x22b41e9826106ba 0x182c1ba847b0756)) (q (w 0x213c06883451172 0x2afa068c51b07b6 0x18ac45d83d38d3e 0xeac25b847318ba) (w 0x182c1ba818308f6 0x22e452588ad01a2 0x18ac62e43d5868a 0x22b4305847b0756))))))) (q (q (q (q (q (q (w 0xf6e1a288b91496 0xe6c22a855915e1 0x3441ea86370306 0xf4e23983d287ab) (w 0xf6c45d83d510be 0xf5606883750306 0x22ec1e981510979 0x1f043c185030996)) (q (w 0x18bc1308639109e 0x11ec1d583d51156 0x34430583750306 0xd1445c8a4b115a) (w 0x22e4305848481a3 0x344457862d068a 0x34428d88ac81a3 0xc54187811481a3))) (q (q (w 0x34606880be8307 0x1e6a130c1f91159 0xefc28443459096 0x13cc27b885e87a7) (w 0xb6016820287ab 0x113c44288131175 0x122c3df88310f56 0x317431c848708fa)) (q (w 0x154c45688af0c5a 0x228c42f8387078a 0xeac2b088b50c3e 0x34429184771152) (w 0x195c02288b70d4e 0x22ec4b788ae81a3 0x11445b862b0c5a 0x58441842038cae)))) (q (q (q (w 0x10ae0ab884e87b7 0x19bc31f867909a6 0xabc28342038406 0x80c16e848b02ae) (w 0x290410587988407 0xefc2e585c716c2 0x15842e788b51146 0x134c410420b8cae)) (q (w 0xd9634b836488ab 0x100a238c1610fd9 0xaba016c3ff005a 0xfe425c882102a2) (w 0x11ec1ae8353115a 0xbf4017834c855f 0x15a415788a914b6 0xd74068832108f2))) (q (q (w 0x1a9c2b085cf06a6 0xbe32b8045116e 0x1eac10582030fd9 0x1f043df89790f06) (w 0x22a423b86390f6e 0x22ec2e7802f0a46 0x22bc316861f11be 0x158423c88ad0aa6)) (q (w 0x11445b86a7070e 0x17941aa40d18cae 0x25e43c186791482 0x1edc3e083f3142e) (w 0x148c45484770c72 0x1a5c45d85cf005e 0x106c45888a301a2 0x154c457862d066a))))) (q (q (q (q (w 0x158445a8479115a 0x195c02288b70d4e 0x34634b88de805f 0x22a423b8c531061) (w 0x13042fb8b5b0626 0x1a9c34b864b06ca 0x22b42a988af0c5a 0x195c02288b708f2)) (q (w 0x1794153834e8407 0x285c4bc8a610cfe 0x1a9c23b86390f6e 0x195c02288b70c5a) (w 0x1a9c3cf85228417 0xabe32b8045116e 0x22142f585010059 0x1eac016cb6106aa))) (q (q (w 0x1efc4d98a170f06 0x18e43dc87b70f82 0x11dc10584c5099e 0x228c01782af1152) (w 0x18b419a841b1162 0x11e44568553115e 0x80c45d85cf116a 0x11445b86a70ac2)) (q (w 0x134c285402f8cae 0x1fb40ab884f0417 0xabe44385cb041a 0x179433c84c50059) (w 0xedc1d8832b0636 0x25e43c187ab055e 0x1f043df89b3142e 0x11dc31c87b90f6e)))) (q (q (q (w 0x173c01784371152 0x11e445682031176 0x154c2b488af0c5a 0x1a9c20d88b11146) (w 0xcd432b8045116e 0x1c2a016c561116a 0x30fa017c83114de 0x29041aa420380fa)) (q (w 0xc4e3a38bb0855f 0xcec1a08041063d 0x133c1d685028083 0x18ac2d888ba8637) (w 0x18bc17188b8863f 0x14b2195c8ab0d4e 0xd3e039819b0fae 0x2fa1d8c17f0375))) (q (q (w 0x1e841ff431f863e 0xd45c240c18182 0x264051816101de 0xeac23d80cb037e) (w 0x34009850b0a0e 0x10ca01ac6210d52 0x29ac19f80998616 0x10dc45383bb00ca)) (q (w 0x182c31c87c107d6 0xdec2fb88ce87ff 0x1ed420c8b850566 0xb6431080bf0d4e) (w 0x213a077c23b01de 0x22bc16cc9f517ea 0x2fc62e85d9065a 0xa243d5874886f7)))))) (q (q (q (q (q (w 0x27d442742898f7e 0x229c1dc82d888e7 0x133c14442d9805a 0x176432389cd0c72) (w 0xcb4457881305b2 0x195c1fc88b11146 0xb445383b906f6 0xa2645a80bf0d4e)) (q (w 0xa2445d869701dd 0xd3c0068013063e 0xffc238883081df 0x273462e84c10922) (w 0x22e4453860b0772 0xd3c40780ef086e 0x2fc2b188b5063e 0x100c05a88a481df))) (q (q (w 0x10cc02983df109e 0x1cb45e487ed0982 0x22e44d987830912 0xb419387b90f82) (w 0x22a423b84630c72 0x228c2b188b501de 0x13fc01f86371162 0xc7c1a7880f017e)) (q (w 0x2d6269847280a7 0x124445480351171 0x141c0b088310916 0x87c05a8c050fda) (w 0x11ca01ac04b020e 0xd445a83b90416 0xd631b810715e2 0x41c05ac56315e1)))) (q (q (q (w 0x82c1dc88b50c6e 0x122c5c288a881df 0x58417d883115de 0x1eb40dd817d170e) (w 0x11ec64387a300f2 0x1aa44f180ca8513 0x11ec24584911172 0x2bc4144819707b6)) (q (w 0x8861108637020e 0x1e0c602856b114d 0x2fc31786390f82 0xe22144c163115a) (w 0x22a216cc48907c2 0x17fc5098ab9191a 0x229c07789eb0efe 0x134c37488b9005a))) (q (q (w 0x16c415382cd1176 0x22b40a8884f04a2 0x120c45a434f82c6 0x182c31c82890f82) (w 0x1a9c31784cd1172 0x134c14042899156 0x10dc5d442818982 0x2b821bdc3eb114e)) (q (w 0x139c055438981ca 0x2ae21d83eb18f6 0x1b4c3d1823503ed 0x229c1bd807f00fa) (w 0x13f21edc43b07d6 0x2bfc194846f13e2 0x10ec3778c7b046a 0xf6c19a84ff0282))))) (q (q (q (q (w 0x11ce602889887ff 0x130419e87450f02 0xbac217842d0616 0x1e8c06a83ff0822) (w 0xf6c02a843b07d6 0x10ec0258baa87ff 0xc2c2608a3a8097 0x1fb41dd842f085a)) (q (w 0xf6c02583ff00ee 0x12e02a843b07d6 0x24fc02580ab1159 0x5942268a088097) (w 0x103c23d850680ab 0x1f043c18625142a 0x130459888ad181e 0xfac21d842d09e2))) (q (q (w 0x22bc072841480ef 0x18e4316872f0226 0x1dc025843b07d6 0x22e450a81e680ef) (w 0x13c403b86090c16 0xfac2168443181e 0x1aa45a340778876 0x972055c4551026)) (q (w 0xcf40d687130e46 0x285c3a185410dfa 0x228c239877b0efe 0x176c31581071162) (w 0x229c23282eb115e 0x213c055848f005a 0x1934260830107aa 0x22b403b88bb065a)))) (q (q (q (w 0x1e7c2078a1509c6 0x20c4304843b07d6 0x2ae30588b9155e 0x2ac0d6c30b1755) (w 0xfac6078c7b0876 0x188451740ab8876 0x217c354875a83cf 0x79e21d83eb03ce)) (q (w 0x2744172805506f5 0xfe4397811301ca 0xfac21d842f0096 0x303c0f388b90097) (w 0x22ec315843b07d6 0x18ac025405580ee 0x1672025c0771176 0x22b449f81e78c56))) (q (q (w 0x2ac03b88bb08c2 0xb44538055116a 0x12e05f804b1172 0x275202ac637017d) (w 0xcb445b407781d2 0x2d440940ab80aa 0x15445b804b1042 0x2ae055847b0982)) (q (w 0x139c05ac4a710bd 0x20bc23780ab115a 0x141a055cab707d6 0x18e43e0878311e2) (w 0x12bc45688b90c16 0x18ac1f5847b094e 0x260212ec055116e 0xdea180c62b0c16)))))))) (q (q (q (q (q (q (q (w 0x12444188077006a 0x10b421784c10602 0x1f043c180ab07d6 0x12c407860b0c72) (w 0x15445b88ad0c56 0xd451688b8806b 0xfac20e825d07d6 0xc0201ac35706a6)) (q (w 0xc4c127425d8922 0x217c3cf89b90c06 0x22e40168c0f085e 0xd41f5812f04ba) (w 0x15445b83f315e2 0x66c1a743018096 0x2bc4180883100ee 0x12c40780ab0c56))) (q (q (w 0x822055c055116e 0x139c42f42098026 0x2ac4568b1309c6 0x27642ea4035806a) (w 0xb5c19c8559056a 0x97445c86a9138e 0xee445a81611062 0x2ae10e86770756)) (q (w 0x204c35489c705ad 0x19e445c832d054e 0x18e42ec860b0cfa 0x1dec3bf89791426) (w 0x10dc45380ab0416 0x10d445684d30c56 0x10e445b8af1043a 0x22d2055c04b006a)))) (q (q (q (w 0x82c44d83b90442 0xfac0558432843b 0x26451d40ab909e 0x2ac3f680650776) (w 0x229c1f5884f09a6 0xd421a88ad086e 0x26a204cc04b101e 0x8d4198835d074a)) (q (w 0x27d4472819d0466 0x2642198af9056e 0x10dc02583eb15e2 0x2e1204cc0350872) (w 0x170c11540ab8c4a 0x2bc433c832d1026 0x25e450986390bb2 0x18ac025877b0efe))) (q (q (w 0x130401a8439116e 0x2cd439442218132 0x874427422b989a 0x876128819b02ae) (w 0x87415b80ef109d 0x203c60287ed15e2 0x2642608221116e 0x10dc21a88a7115a)) (q (w 0xd602580350872 0x233c22d84f11555 0x1a5c33582990566 0x22e4310864b131a) (w 0xd445d804b0922 0x2f7a04cc83108f6 0x21e445d40ef8ca2 0xc1c5c2421d806a))))) (q (q (q (q (w 0x9763d182218c4a 0x22d42f9869f0d0d 0xcfc17583b9170a 0x18e43e08a6b067a) (w 0x1d3445780590c5a 0x228c1c383290746 0x22b401a88bb1162 0x2fc025880f043a)) (q (w 0x194409240598616 0x182c052805910be 0x229c05f823b1172 0x22ec219807716ea) (w 0x1dc12e83eb006a 0x1440298af080b3 0x164029c42d0866 0x2fc025863707d6))) (q (q (w 0x14a02cc21d115a 0x2fc025863707d6 0x2960ce831e80a7 0xcc212ec69f1705) (w 0x10cc1a980bf065a 0xfac5ba805900a6 0x11c2029c21d115a 0x18e43e08783180a)) (q (w 0x2fc11d88b90c16 0x18dc0528af080b3 0x130402c862d115e 0xd445d821d115a) (w 0x104202cc0bf0096 0xdec21b82f700ee 0x14c2fb8059114e 0x8ec45c848d08fe)))) (q (q (q (w 0x22ec10e88ad0132 0x1642029c47b006a 0x7f451e40598d26 0x1de325868b0e82) (w 0x1da04cc3ad17dd 0x2d203bc6210d26 0x10a434740a5893a 0x7f64df8412816b)) (q (w 0x3052180c64f0d1d 0xc4e607842f0692 0x94a121c18b0485 0x10c4302830b0ade) (w 0x17ac1174253885a 0x285c4af8421083e 0xcbc1d08bc6845f 0x260048778863f))) (q (q (w 0x1c7219cc4af0ce5 0x1d9431382fb0dca 0x20621a7c2490693 0x25c21abc81700ae) (w 0x16c20c3c627030e 0x22aa1bdc0090346 0xf5645488b70002 0xf6e4838057122d)) (q (w 0xfce06a80e506b5 0xa7a16fc62905bd 0x13a4572429f88a2 0x222415c88810d42) (w 0x306060840087ff 0x125c209c1631061 0x22b416a80af1172 0x118445c44158772)))))) (q (q (q (q (q (w 0x1054060441d8f52 0x183445883b5066e 0x3061878315101e 0x101420084930f41) (w 0x26cc1a0805f0216 0x17e3e08a6b0f72 0x26cc4568add0825 0xbc43d082670f72)) (q (w 0xc3c060805f05da 0x26cc30688b1062a 0x22e4316841d0f72 0x22b416a880f015e) (w 0x1d7c1b6837080bf 0x29ac3dc8965015a 0x182c31586390f82 0x275c0f88be6815f))) (q (q (w 0xce30680328183 0x2c4a085c6370485 0x189427d41f189d6 0x99e224884c8487) (w 0x1982136c65104d9 0x188419c43378c26 0x32e35480ca8673 0x42a1a0c5710a31)) (q (w 0x189c43e41b7836e 0x4a620d812886db 0x1fc20c6c30d0319 0xa8c13d430d8546) (w 0xa8e31983fc84f7 0xdc6009800d06f5 0x229a1bdc0110011 0x12444be43b5869e)))) (q (q (q (w 0x10161d98b3e87fb 0x23fa209c0d918c9 0x207220ac057012a 0xe2c3a5441d84b2) (w 0x1334561438d871a 0x30ea214c62f077e 0x2394432444392f2 0x18c2b3889e889b)) (q (w 0x113607e844c88ab 0x7e61f6849d03f1 0x211c53681611005 0x116e4af848b0ef6) (w 0x1154238c0011299 0x11f63cb88b888e7 0xb0407180d30ee1 0x2cc06f8a8e81a7))) (q (q (w 0x122c3c68a5e81bf 0x59442388651006 0x249c1f0815d02aa 0x8cc4f840e388e6) (w 0x24407188b88583 0x90460e44839292 0xfe420d84830c32 0x255a120c47108e6)) (q (w 0x8b42268c2d08b6 0x11c41f08255008a 0x25442658633113e 0x11cc49389490482) (w 0xa9c29480de889b 0x92405389b312f2 0x122c283877d0ef6 0x276c1168675108e))))) (q (q (q (q (w 0x18cc23883e1008a 0x11cc49389510996 0x904226882701c6 0x116238855f1292) (w 0x116022856708e1 0x1caa053c34f08f9 0x34c00240df8996 0xf8c1f28114800b)) (q (w 0x3c2069c4010806 0x1e043d585cb0b42 0x211c1df848b07a6 0x2edc4018b431292) (w 0x594356815d1332 0x24642238c1d02aa 0x11544938909008a 0x25344c38a79129a))) (q (q (w 0xb7c48480451232 0x140538005113e 0x175c2658422800b 0xa640eb40a78bba) (w 0x120424983c281c7 0x2d661a80b481e3 0x197a08ac4c10a0d 0x18e43dc89650e32)) (q (w 0x1a2c457863f0c5a 0x22c426382b904ba 0x1a7c05f860b1146 0x75e45a81b10396) (w 0xecc1dd87ed0856 0xd445d811514ce 0x14c28685070716 0x9045ba88a68483)))) (q (q (q (w 0x22ba029c053022a 0x284c31c832d0c5a 0x2fc30580530efe 0x1e7c555866a80a7) (w 0x12c1b288df09e2 0x192c1fc89e30476 0x22e401a88bb0d2e 0x18b431c405380a6)) (q (w 0xdaa120c8af017f 0x17943218583063a 0x217a196c663093e 0x13a427683d504ce) (w 0x2c9c344868d0bfa 0x99e15c86a104da 0x1b1a136c3030821 0xf9c4de43038bce))) (q (q (w 0x15422e43658986 0x1e8a1e1c1070717 0xa9c60543d38346 0x22dc1ea86e90da6) (w 0xf0c40788bb00aa 0x2e52215c02d1172 0xf542158445064a 0xc9602a83c3101e)) (q (w 0xb74215c61f1511 0x11ec244848b1172 0x22dc31582db0a06 0x134c49f42dd80aa) (w 0x11361e1880f1176 0x113416e83bb1131 0x1f044bc87830d92 0xc944538c8d0f6e))))))) (q (q (q (q (q (q (w 0xf0c407862b1152 0x22ec02a88b706d2 0x163c31d88b485bb 0x229c20b853508f6) (w 0xa7c07283070312 0x94430281a30f46 0xb6c1538aad049a 0x22ac265862b13ae)) (q (w 0x1a9c45c88bb06d2 0x22dc1e1880f0096 0xb74312852500aa 0x1edc3e089790f06) (w 0x182c45d862b0c72 0xb7402586a71172 0x15445b83c3101e 0x1554443404b8d92))) (q (q (w 0x166442f404b8096 0x1b1216ec625142a 0xc02192c1c914d2 0xc0602585490742) (w 0x153c1808371065d 0x1e8a180c5530096 0x15340d1832f93ee 0xb721b4c5250602)) (q (w 0x194453482dd8312 0xb7416082d086e3 0x1541ea830106d2 0x105a160c04b0a4a) (w 0x1a3c16083ed08de 0xda4072830706e2 0xf54312838b0096 0xc042a681a100aa)))) (q (q (q (w 0x273445642c18a4a 0x15445b84c109da 0x62423d883285a3 0x17f431f8a69082e) (w 0x182c18382d10d1e 0x1ea43dc89650c4a 0xfcc1978055116e 0x15340d081a30582)) (q (w 0x12c2a788b50602 0x149435388b90c5e 0xf5445588a70716 0x68602a88b70aa6) (w 0x12c0d085470b61 0x10cc2a5868e8343 0xb0418285f68583 0x1b242ff85f90312))) (q (q (w 0x12c4f88c0b0b62 0xfda0d0c1a10a4a 0xf4a168c6770d3e 0x12c4f885b1046a) (w 0x12e02582b90342 0x94a05fc60d017d 0x17e433941a1854e 0x1f641c188aa84a7)) (q (w 0x124449642dd8616 0x22dc20d86a71172 0xc06266850700aa 0x20c40b082890fd9) (w 0xc045788c7f0922 0x22dc20d86a71172 0x284c120428980aa 0x182c14483018efe))))) (q (q (q (q (w 0x12c20d86a71172 0x22ea144c055116e 0x141c45a84d305a2 0x301445342d18e5a) (w 0xc1645c8281005a 0x10cc21685ff0169 0xae460589f10b62 0x18b41408980816b)) (q (w 0x14c23b804b115e 0x15445b82891156 0x12c18085068503 0x122c02a88b708ee) (w 0x14c45481611062 0x902180c2891156 0x15445b82418096 0xf042e283548617))) (q (q (w 0x179c2f588690cbe 0x285c3c1802f0a1a 0x1edc3e089b312ca 0x228c458830b0f72) (w 0x11dc02588af0c5a 0xa040b28055116e 0x1fb40b088310916 0xa2445580531152)) (q (w 0x75a017c4c709a2 0xbc62e83b90766 0x130426884d31176 0x11dc02588af0c5a) (w 0x122c1408055116e 0x22a43f681611062 0xc0414488ab00a6 0x11dc120402f8fda)))) (q (q (q (w 0x22dc14488ab00a6 0x122416841d780aa 0x75c3e08783060a 0x22ac02988a9005e) (w 0x1cb4341402f8512 0x1e0c01688b90922 0x20c40ab87ed0f82 0xb6017884f02a2)) (q (w 0x1434029848b1151 0xb445383bb0656 0x55c0a887ed1062 0xbc4278055116e) (w 0x1262016c7c10f06 0x2fc454402f9816 0x15445b86a700a6 0x14e016804b115e))) (q (q (w 0xb402987a91171 0x22dc02588af0c5a 0x2a44456402d80aa 0x63c1384053805a) (w 0xb742cf85ff0a86 0x285c15c868d075e 0x22bc31686390f6e 0x118445c860b0096)) (q (w 0x15445b802d115a 0x213c587854283af 0x204c45589610fb2 0x25e450b895f006a) (w 0x18b402986390f6e 0x22e4305804b115e 0x22dc01688ad08c2 0x3f4210403580aa)))))) (q (q (q (q (q (w 0x22ac42787d90483 0xa0626084e909de 0x22ec14086a103ad 0x18e43db895f006a) (w 0x22e430588af0c5a 0x12c01688ad08c2 0x282201ac055116e 0xd440781d7805a)) (q (w 0xef402f833e806b 0x22b40b587ed00ca 0x29ac02988b5005a 0xd445480bf0f82) (w 0x22dc02588af114e 0xd60eb880f00aa 0x18b440981a10f79 0x22d423088b9115e))) (q (q (w 0x15445b804b00a6 0xd401688ad087a 0x13043db8979142e 0x17fc19083fe80bf) (w 0x110a087cb01021e 0x22ec31c87b700be 0xfe41ea82d5021e 0x22e430588af0c5a)) (q (w 0x22d401688ad08c2 0x15445b804b00a6 0x874456405f806a 0x43e02f88a9005a) (w 0x22a401a802d04c1 0xbd445d41a180be 0x14c44485bf04ce 0x22ac01a80550096)))) (q (q (q (w 0x2940d08605021e 0x17c454802d115a 0x294016828e814b 0x148435088ba814b) (w 0x3f421184c109be 0x6841ef8159109e 0xf1402f88a90892 0x1edc4af8035014a)) (q (w 0x18b408788ab0c72 0x22e4305804b115e 0x22dc01688ad08c2 0x4845ec403580aa) (w 0xebc31f86530cc6 0x137c61d405f8572 0x1474427805f1176 0x259445a81590a1e))) (q (q (w 0x18e43db89790f72 0x18b4029810f1156 0x22e4305804b115e 0x22dc01688ad08c2) (w 0x203c01a847b00aa 0xb445682d503ae 0xd60e78340805b 0x25a025c35d01dd)) (q (w 0x14e2e385cb039e 0xb2027c3a5009d 0xa5401640558dca 0x25e1b786ca80bf) (w 0x2f42052c48b1211 0x100c3ae89b30b8a 0x25447440ef8912 0x13d45a7410f91ea))))) (q (q (q (q (w 0x56631786388243 0x29820d0c34f0059 0x179c52341cf847a 0x26cc308827d14be) (w 0x75e244850d0efa 0x8762b2855f11e5 0x8f648c80451211 0x100a025c4f10095)) (q (w 0x36400442618912 0x4941cb40d981d2 0x31b2092c65109e2 0x22133cb9909e2) (w 0x7dc5d48281846a 0x11141f58b8b053e 0x8743cb894683ef 0xa2647985690342))) (q (q (w 0xb2140c2810499 0x1241a6428f84b2 0xba4126404980a2 0x18bc316890e80a3) (w 0xb76000890a85a3 0x441c42e99236 0x96440a42f59076 0x336066828e8603)) (q (w 0x12147ca910511 0x2cc445864116f6 0x18ac2698b4d03aa 0x215415382b911f2) (w 0x122c306815505ae 0x222c1a24305906e 0x9cc14c829111ee 0x20dc245821b060a)))) (q (q (q (w 0x134c55488f8860b 0x1e5c0aa8c3310aa 0xc2e1828837005a 0x21545dd89f111f1) (w 0x1834185822d02aa 0xc2e13988370916 0x112c01689d30f2d 0x14418588f7052a)) (q (w 0xed2182c30505f6 0xd12185c5590f2e 0x134c4aa432b84fa 0x2a5c4bc82a710aa) (w 0x18e401687b70492 0x18b430685630f2e 0x23dc47c830b11da 0x92618286a90d3e))) (q (q (w 0x18e43e087831135 0xc16244862b0c1a 0x23ac144815d0491 0x2ee447b4249851e) (w 0x17e415382c710e2 0x68c59482510bfe 0x57441b87530d92 0xc2e0aa885509a6)) (q (w 0x10ec1f583890225 0xcbe0728621021e 0xcbe1978c2911ed 0x1d4c18581a31929) (w 0x55442a862b065e 0x1512185c15d106e 0xea412e88f70982 0x20dc18588f90572))))))))) (q (q (q (q (q (q (q (q (w 0xb1c574430b82ba 0x31e11680c70dca 0x42c441887111ed 0x1cbc47c82a7021e) (w 0x78404089f1049a 0xc2c0078013046a 0x59441b80c7005a 0xa2410e815502ba)) (q (w 0x924473828f11d6 0xfac50d8c7a8103 0x188408780cb0876 0x23e4269887111ee) (w 0x23ac15382b9056a 0x57441b815510aa 0x1d4c4f98796818f 0x2154197824d046a))) (q (q (w 0x42e0ae883702aa 0x78647484cd0a89 0x1bbc185cafb0b61 0x23da197c43b07d6) (w 0x23e4197810f03c2 0x18b447580c70216 0x20dc0aa885511da 0xb7c01640c782ba)) (q (w 0x2692063c8e7018e 0x204063410b866e 0xa3c144821d0492 0x2232063c3010103) (w 0x31c016825b01ae 0x2692040c081102a 0x209a063c2a90556 0x124441c4005800a)))) (q (q (q (w 0x158404040d78912 0x105448740818512 0x78626a890c821f 0x92630980c312ed) (w 0x3de1a780f70059 0x249a147c97907b9 0x2eec00242df88aa 0x38a002c273052a)) (q (w 0x3bc14740e38572 0x185412480c30eb2 0x3be32084cb07c2 0x186c1f58439081d) (w 0x44132826c851f 0x11fc3218c2284db 0x42e406810a852b 0xf341e2853109b9))) (q (q (w 0x5c00a837a8603 0xa1614287fe865f 0xcba1a0c01509b9 0xb21a2c4a1095e) (w 0x294461d42938526 0xd562378c18869f 0x2af21b4c5e717c5 0x3a4110436f860e)) (q (w 0xdee0708b7086e3 0x9aa1c1c32118f1 0x11fc1b24117822e 0x190c23f87ca84d7) (w 0x30ec4bd87ee86cb 0xe2e2f985fa8713 0xe962d48b6b0b95 0x29ca093c6a9024d))))) (q (q (q (q (w 0xed630887630faa 0x125c1da86f5026d 0xa46148802c8783 0xb2073c0e70059) (w 0x8dc07a43c38c4e 0xf16311802c81eb 0xb21e6c6290059 0x244016422d845a)) (q (w 0xf4e58e802c8123 0xa921eac6f90059 0x27fc01642a5846e 0xfce4d0802c87bf) (w 0xb21fbca630059 0x8dc07943ff935e 0x1056620802c81e7 0xb220bc23714dd))) (q (q (w 0xdb4016442194fa 0x108e11b899086db 0x762094c2370251 0x9bc01641d9846e) (w 0xd261a4802c84df 0xb2104c2370411 0x140164187830e 0xba40268420800b)) (q (w 0x125c16a83d10122 0x18dc0b4816305ea 0xb6230823d11f6 0x31a026c4970655) (w 0xcba063c4e109b2 0x14fa11bc4a30962 0x25cc48b42e98bd6 0xfac31286e285eb)))) (q (q (q (w 0x177c370432b886a 0x10f626586b4886b 0x110e23783750ec1 0x11262488c210fdd) (w 0x2572226c89513d1 0x14d222ac3eb086e 0x104430080e503b2 0x39455341d9881e)) (q (w 0x10464a988e6881f 0x8e2022c0570089 0x209211cc61104fa 0x57c061884502ba) (w 0x251c1dc89390342 0x114244803307c2 0x153c498415f899a 0xf0c1ef415f82be))) (q (q (w 0x209400f82490526 0x253a00fc0b3008a 0xf0c1b683df000a 0x2cc00f893d020e) (w 0x254c3b389b312ee 0xf84266848902be 0x172002c033008a 0x1449282d51276)) (q (w 0x309442240058002 0x5a449284d302ba 0x27c4126894f054e 0x7e30a88dd046a) (w 0x33c1548275022d 0xbc404986bb013e 0x34c2f785e707ca 0x1b6c4d98a5f0802)))))) (q (q (q (q (q (w 0x14143c3877d0ef6 0x3241dd861509a6 0x34a019c0670916 0x26cc3a1833f061e) (w 0x1414498877d0efe 0x2d42d884c10346 0x22740338033129e 0xeec01f861511b6)) (q (w 0x122c06481651002 0x5a4492815d108a 0x774336894c80bb 0xb3416381bb1852) (w 0x17fc04187d7129e 0xab42d889f30032 0x1744f589d30336 0x5a40ae8925108a))) (q (q (w 0x225a00cc01f0026 0xe2c3368535059a 0xbac30f81890b2e 0x25343be89b30802) (w 0x3242698c290a0a 0x1a5c071401f8916 0x24e0eb894c80bb 0x253c4f885f900ba)) (q (w 0xeec0ae8845003e 0x5a449281651002 0x7c14c8092803f 0x21140b288010776) (w 0x7e0b4892502ba 0x253c34481d71331 0x141418a8a388127 0x19c04984d30066)))) (q (q (q (w 0x274c0fd85ff113a 0x20c49082511262 0x122c00f82fb0d92 0x249440088450776) (w 0x640b4816502ba 0x24ec002891711b6 0x87c34f8b7e800b 0x1a7c10a82d68033)) (q (w 0x2834171883a803f 0x18941ef403382ba 0x288c48d409381ce 0x245c1698456813f) (w 0x27c2488a0c816b 0x20ec1398091016a 0x24c02f89190526 0x14341dd87f68127))) (q (q (w 0x159c48b409f82ca 0xefc10686f6816b 0x83405c40cf8b42 0x67c3fb8a010776) (w 0x269c48a85a102ca 0x245c2a8890f09a6 0x2d444882f5121a 0x245c1a5891a81c7)) (q (w 0x245c2af891901c6 0x284098865a81c7 0x26cc4b2859b062a 0x16942d18baf0db6) (w 0x2a0c03387870efa 0x1844500850d189e 0x245461b820d077e 0x1fdc47d80d70abe))))) (q (q (q (q (w 0x59434e84571076 0x154448788c502ba 0x2d444882f5121a 0x2452050c0e3122e) (w 0x1fdc22483bf0abe 0x245c0ae81651076 0x284441891b01c6 0x68417a890d0282)) (q (w 0x57441d40a1956a 0xb5c1398198816b 0x1da41d484c102ba 0x2834050869f04ba) (w 0x158447440e38572 0xb440b789190066 0x1fdc050891501c6 0x1a7c15c805102ca))) (q (q (w 0x96c4484033922a 0x62071c0331032 0x206448a80e3019a 0x6648a89a70066) (w 0x62429a81e30079 0xc8c14f82e48067 0x16cc1018451069a 0x12412740cd85fa)) (q (w 0xd342a980cd0666 0xfac302845105fa 0x253a066c5b30406 0x38e309898313e2) (w 0xec43182a707f9 0x14d44f88155049a 0x9f424880e30b02 0x211449889470c26)))) (q (q (q (w 0x15942b0894d124a 0x181417e862507f2 0x33418083ab0c02 0xfac05085b307da) (w 0x38e1ba84bc8077 0xee0ae85530075 0x200c493842910c9 0x6d208bc9191292)) (q (w 0x1e5c01d4131840a 0xddc0ec83388077 0x17f43128341068a 0x764339415f87da) (w 0x309c17341998c4a 0x2f542e541b58c0a 0x253a0ecc5a10996 0xcc0ec81dd8f4e))) (q (q (w 0x24c4400820d036a 0x28444e8925128e 0x180431283eb0f2e 0x17f40cc840b08f6) (w 0x200410681d88333 0x227449289471262 0x63c59b41b58142 0x18142d0843d14ca)) (q (w 0x17343d281dd12f2 0x251c4988801041a 0x1e5c050889d124a 0xe740cc85810b2e) (w 0x154c0af839f0792 0xbf401d85650ac2 0x80c1f585fd08a2 0xfb406683010756))))))) (q (q (q (q (q (q (w 0x77201dc5690b66 0x57e23d8187036a 0x57c0c3c41501c5 0x2540c3415f8756) (w 0xe742a9815f0126 0xd041e3839f0792 0xec1fb83750aca 0xfac06683010ad2)) (q (w 0x17f4302860107da 0xcba01dc5b305fa 0x7e4253853106fa 0x2403a824305fa) (w 0x114401d808f0b66 0x11bc07140938c4a 0xe0c218834d068a 0x33603a8451064e))) (q (q (w 0x11441e985690f2d 0xf62071c2fd0076 0x2dba0afc37502ca 0x1eac098808504e6) (w 0x1e1c3c085810dea 0x24ec266850917ae 0x2a844314131841a 0x6d44a7864b0262)) (q (w 0xe740c0839f1002 0x22740af83870792 0x24944a38931108a 0x41c00183ab0aca) (w 0x154c23d8a270166 0x24c06680e30142 0x114404785b30012 0xec1bd82430c4a)))) (q (q (q (w 0x253a059c56905fa 0x21144a684490b62 0x4c64928863099a 0x57e1df81651001) (w 0x251c1a281550262 0x1242b28323124a 0x38c05080b3069a 0x2403a8093019a)) (q (w 0xdec17e83d30b66 0x90c2288625011e 0x197a01dc5610076 0x15a454040498c16) (w 0x107a047c1a10076 0xc5c4af8a171592 0x4d2049c4c90b46 0x2512059c5070de2))) (q (q (w 0x13d450a40cd89a6 0x4c602386b681c7 0x10d20c3c3b90a21 0x18c41d281998ffa) (w 0x1edc4bc8a170b42 0x10d20dac7bf0f56 0x7663188b6b03d2 0x1f0450b8783055d)) (q (w 0x77631885a10f6e 0xe4a0f1c595065d 0x257c1c685ab09b6 0x79c40a41e992f2) (w 0x17f4412887b0c1e 0x109c33988230d4a 0x7e630f844b0196 0x79c40c8a5b1029))))) (q (q (q (q (w 0xaea101c60f012a 0x67c40e89c90232 0x134c10188250aa2 0x80e1fc84611036) (w 0x18fc0eac62b03a9 0x1aa42af8b17104a 0x7e423d82031046 0x118440d84d30896)) (q (w 0x202415c8829054e 0x165c1a482b5056e 0xb3421341f985f6 0x175441142038b2e) (w 0x20741ce83a7019e 0xd6c2be8b290866 0x7940bf81890062 0x4f40b082c90fca))) (q (q (w 0x206c26982a70162 0x202415c882908c2 0xadc1ab8203094a 0xb3433685ff0bfa) (w 0x112c30f82fb0b2e 0x112c1018139056a 0x304a0c4c2fb056a 0x18540c48807082e)) (q (w 0x206c26982a7102e 0x202415c882908c2 0x6260fc8349056e 0x18ac31f8b0b0cf9) (w 0x7940bf8a8083f3 0x183c0fc8673027e 0xa9c35282cb104a 0x206c26982b50896)))) (q (q (q (w 0x202415c882908c2 0x165c30f8349056e 0x8a209fc18905f6 0x62415a813f0276) (w 0x4a46078818827f 0x103428a819f104a 0x109c2fe864d095e 0x3cc2cb861f0cda)) (q (w 0x148c60783448253 0x206440a83eb086e 0x208c307809503ce 0x4a435286a9104a) (w 0xd240c4813f01e6 0x202415c882905f6 0x206c15a844b056e 0x2e3441240f388c2))) (q (q (w 0x4fe2aa8a808253 0x209454882a11045 0x2074318861315da 0x3cc41383490846) (w 0x5fe15c8829054e 0x20a44138b8d1035 0x6242b388248313 0x2aec1db8c088313)) (q (w 0x1904084865f066e 0x1f92084c6310c26 0xc406781e782c2 0x21c440388230312) (w 0x18c4413881b09a6 0x4a2067c829103a 0x5fc40d80cf0abe 0x20a415383490846)))))) (q (q (q (q (q (w 0x209c15b88090572 0x75441240cf81e6 0x122426986410abe 0xc1440b4129902e) (w 0x20240798827019e 0x5fe15c8829056e 0x159440b81871029 0x207462687e10f06)) (q (w 0x208c0bf88250aa2 0x202415384d30252 0x33c15c8829056e 0x1e5a094c0f3104e) (w 0x198a0bfc3490ac6 0x9dc02086cf07f6 0x17140038737044e 0x42c389874d134a))) (q (q (w 0x1ecc3de83850cf6 0x26cc4b2897914d6 0x1edc3e084e109b2 0x208c3d486e90f72) (w 0xc315800102fe 0x72c15b8809103e 0x209c40b86110c82 0x4a440d8479102a)) (q (w 0x20a407980cf0692 0x1e15382fb0572 0x208c40c84df0231 0x157c30c8af5103a) (w 0x205400388250aa2 0x20a4094881b08f2 0x1e15b88090572 0x201a020c4210061)))) (q (q (q (w 0x58428680cf8916 0x35c052884681e7 0x1fd402b87f6814b 0xd4c1ae84b880af) (w 0x28407b88188217 0xda45ee40f78c6e 0x3de2b380f68253 0x17c1f9837f16dd)) (q (w 0x2f3462e405f878a 0xa120bfc60b02ca 0x226c42a4187950e 0x239c24588368313) (w 0x28041cb842e83ab 0x133442b41f991ea 0x285c1b0420391fa 0x16840ac83110f6e))) (q (q (w 0x1ce0398030842b 0x21245e1855f1085 0x5742a8883f106e 0x89e2b283f506b2) (w 0x24a2121c1a11682 0x90e1ac824312e6 0x1fbc124c55f1295 0x297c1ac8a030fa6)) (q (w 0x90c1f081a1044e 0x159419688f884b7 0x24d412d827f04f2 0x280c50b87d30fde) (w 0x125c1218a5f0eb2 0x41c001822704fa 0xf840d086150aa2 0x190411c422786b2))))) (q (q (q (q (w 0x90e26984488473 0x21540c38c3711f2 0x111c0d088eb106e 0x5942b2821d0b86) (w 0x2840b4815d02aa 0x212210ec637044e 0x57430c8c1d03ae 0x28422381a10772)) (q (w 0x96e10e8637044e 0x2842238c370491 0x96e12d8637044e 0x9d6357869d1251) (w 0x89c050825b1892 0x16b42c4425b8c6e 0x2f8c0e9827705da 0x19c4b481c5146e))) (q (q (w 0xcd430a87ff030e 0x122431889370c82 0x96c0d0816509a6 0x159c2a88031125e) (w 0x186457a8923043a 0x157c31b82270142 0x21720e2c55f0e36 0x96c2a8834f02aa)) (q (w 0x8740e283b90912 0x111c2a88ac083a7 0x74c260856704f3 0x74e31b82270142) (w 0x134c614834f0321 0x68424483b903a6 0x71412d821d0aa2 0x154460b891c83a7)))) (q (q (q (w 0x259411c83f484ff 0x96c0d08c3b0fb6 0x2840e9827f038a 0x212142c637044e) (w 0x1bd44bc87ab074a 0xef43ea87c90fa2 0x1fe413e84970472 0x5941fa8a57123e)) (q (w 0xc14284e102d2 0x71432081a1020e 0x74c13f8631043a 0x96c31b82270142) (w 0x4a2042c1d3133a 0x211c0528bb70192 0x18c42d0815d02aa 0x68430a83f90cee))) (q (q (w 0x1b7416f85511266 0x21431b80450142 0x71461b8950838b 0x11405086dd088e) (w 0x1b743c980850c6e 0x18dc04280450142 0x7161f58312810b 0x1bbc0e9cafb1929)) (q (w 0x2424465821d87d6 0x154422386dd010a 0x89c2b681f6844f 0x1b7448488cb0d5a) (w 0xec11e4227810a 0x2f0c3c9425b844e 0x30744a8825b11ee 0x24cc16f861b08a6)))))))) (q (q (q (q (q (q (w 0x89c0508551047a 0x71a113cc3d0c6e 0x71e1138085810a 0x184c3318a9f047d) (w 0x96e63d80a0844f 0x130413c86810141 0x71c31b81071876 0x6a411342798ace)) (q (w 0x57450c883d04fa 0xdac2a185ed031e 0x71c01d88eb0622 0x214229861b0342) (w 0x1b342d0863105aa 0xc43ee81b30fc6 0x9e43ed89650ace 0x8720d9c1c70c82))) (q (q (w 0x2845fe81f783ee 0x186c31b85510366 0x159c2e1808508a6 0x114c2a881f68367) (w 0x7de042861b17fa 0x1db210ec5670b86 0x20dc0ad8187159e 0x1f6c4b287ef0aca)) (q (w 0x2841ee84cb1786 0x159c01881b3043a 0x18dc0d086310b42 0x1f4a0d9c5c3038e) (w 0x20fc3f78491149e 0x6840fb80a102ba 0x24740e385c30c6e 0x1544476808515da)))) (q (q (q (w 0x96a0d9c5670366 0x6ca0fbc4c10996 0x6820d9c0850076 0x218426986411566) (w 0x27ec0e381b30abe 0x8760aa81b30abe 0x21410e814b1245 0x9240a5c1b30abe)) (q (w 0x21430d8453183a 0x114c60e81768367 0x5de0a580850c36 0xee40bb84cd0a15) (w 0x52c042845704ea 0xec47c821d8366 0x186c2298c1d0296 0x20d2124c781010a))) (q (q (w 0xfa41f38193012e 0xcec0498a750bce 0x257c1dc89530e3e 0x1dec13a888312ca) (w 0x87422b81410efa 0x184c083800302ee 0x1d1431a841b1286 0x71c01d88f90622)) (q (w 0x24d40d982490342 0x114c60e85510296 0x159c01880850c36 0x5741aa84bc812f) (w 0x195c072829d06f2 0x2841f58af5038e 0x186c2298637012e 0x74c3b94177810a))))) (q (q (q (q (w 0xfac0e2872f02ee 0x52c04b80a117fa 0x21430d8453183a 0x2542042c5510c6e) (w 0xb8c17d894b024e 0x23e412889ed139a 0x2ea457d8c0f0982 0x24a40db860f18f6)) (q (w 0x6844a78849100a 0x25e0b2815d010a 0x1e5a0a5c30b118d 0x94417d82c90762) (w 0x1d044a641778342 0x32541288449056a 0x7e440089250776 0x27b423a8177108a))) (q (q (w 0x2bec60784c109fa 0x106c04281a1085a 0x5740b2814b012e 0x55439788c702d2) (w 0x52e2be8baa812f 0x25e39780970bf2 0x7920bbcc050fcd 0x164c5fc41b38436)) (q (w 0x7162488a46836f 0x71e2c1848d1305 0x74e27e89ed0c79 0x110a0fcc56b0061) (w 0x3a4136421b873a 0x7e15e801e81d3 0x112060c6330181 0x8b4054421d85b2)))) (q (q (q (w 0x3be07780448153 0x266a116c61104c1 0x18d404942498ae6 0x7660f681d88127) (w 0x73a078c48901e1 0xc5c0f441cf8c62 0x7b631a822e83d3 0xc210bc2170061)) (q (w 0x844018417d82fa 0x87e10f80308423 0xc2117c5630061 0x15a4018425b8aaa) (w 0x9b62ac803084c3 0xc213ac55d0061 0x1ec018407f80fe 0x1e603c803080f7))) (q (q (w 0xc2038c0710061 0x6740184197832e 0x6160c28030833b 0xc20dcc1b90061) (w 0x6ec018419b8336 0x6960d381a48063 0x8bc0d3c2570341 0x242af88dd0377)) (q (w 0x242af88dc84f3 0x14615c805084ff 0x14d2142c19d04a1 0xc440f642938c4a) (w 0x1ec64382788543 0x27c42ff82c08553 0x101a156cc0b0b62 0x8c00e89970bde)))))) (q (q (q (w 0x277200ec6150042 0x1e540e740218d52 0xc4412042af8fc2 0x1132120c8f5122e) (w 0x12cc21b89fd1752 0x67413842bb87d6 0x200454c8ad484e3 0x66c12742bd91ea)) (q (w 0x209c04a88168583 0xa9c3018a248593 0x257c0ce8251049e 0x5643db82cb92f2) (w 0x2bec62342d38c56 0xc216ac2511816 0x39450542d982fa 0xa12171c07b0226))) (q (q (w 0x1cc04b42e5800e 0xbc60cd825085cf 0xfac5d58c0f02f5 0x205a17ac00702f7) (w 0x99444a42fd9416 0x1fac251812484cb 0x692092c45504ca 0x8d4643824d0586)) (w 0x1fc03a82790d0a 0x3ac11300fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,548888),(2,74959046060272253382598687),(3,12819038232),(4,131951194325124),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,140202094755926),(14,227806659116024777021059047429),(15,140203907317935),(16,139104395952316),(18,10884056434532395089986),(21,1540298698364862486),(22,1013427578130604118),(23,999917328266674329),(24,792724804889280552),(25,73752813807614341028053125),(26,4575283464424686755886),(28,118761685328007),(29,14295834777),(32,12616892456),(34,8322211925),(36,14020088513051010891868),(37,9445881515601102069975),(38,4612231000715100921876),(39,126457260597391),(40,140754603090108),(41,7464206541842064321420503518871568),(42,12685000756),(43,1139528367697166352),(44,1148557009375371469),(45,99136086609449551411879943),(46,140204713083053),(47,140204712763444),(49,1843241),(53,8523382169133892935827),(54,178283314408939000453610389508),(55,37783211994024354570174524),(56,79723788034088),(57,84121834545192),(58,9408812373322373472404),(59,9408979020803647176917),(60,79723788017704),(61,84121834528808),(63,110511187370024),(64,8121090120),(65,1425580),(66,2039961),(71,16644743369),(72,2089012),(73,15237519568273341603919),(74,139102516093015),(75,65289927318523850160930948),(76,1585320400450560031),(78,539068416266718458408634578121970246172713),(79,106393368021654990538588233),(80,117658012811350),(82,1135023664799686749),(83,12618144967897949855766),(84,11544084532),(85,990910129817288852),(86,1477231810236194886),(87,4686036011201268883526),(88,118207835963539),(89,29319919527904767895617556),(90,117658012532764),(91,124824616379946375282081811),(92,4169459609949992255536),(93,14647097636781151133702),(95,206716307038293),(96,14093884498192559169583),(99,314468810017930061362114166815),(101,1139544862318362798),(102,14093884494344469569567),(103,5756068751473296187416),(104,17114833103),(105,6896306499370610955911931900362758),(107,954848891298914397),(108,1080981019094589574),(109,1080995317645107374),(110,138554573168781),(111,15237582618668124790857),(113,9408843900169972523205),(115,117108257234996),(116,8043753310768690602117),(117,37782326446705681499455508),(118,14093884489946221633567),(119,38387564173822132971020313),(120,2535578531065224425210870703341584),(121,106391080589361053065412632),(122,7822122130718134927413),(123,16711860310),(124,1585335794821341257),(130,120411020517535),(132,34712080154089011998579407579641958084629661843497),(133,1008927826794635420),(135,1139537163924217958),(138,193529012559964),(139,5111761499046819745897354659569780),(140,4685981958111276752969),(141,1153060607123562653),(142,1657456611449118793),(144,9408956492909435781240),(145,1139531116677685405),(146,77077101647232625978974365),(147,139104395952301),(148,2576158208575940983007486350630932),(149,206716709838933),(152,32039153918680209994088487),(153,29319845686868234897358860),(159,136354945237045),(161,703178657696796512912113115156),(162,633902378359568160581247025340),(163,34155954870289455863029782),(164,2150128559605231334346751075393563),(165,7969961830872345886852),(172,206716307144791),(175,9150274177281207050321),(179,8855446083207178076304),(183,140204713058493),(184,106389641527147773230243913),(185,17114833134),(186,1585320400853270557),(187,106391228158810043718377500),(189,8486475169637701583038),(190,95118829854760),(191,4300249683409571962742024344076361),(192,1135030266232430748),(193,262474421489152474352848510994),(194,11074052136),(195,1080973871396167761),(196,106392851535355417818005576),(197,139654620700759),(198,436896997912944662),(200,126454105686044),(202,1324083581899038726),(203,11745419304),(204,911232072313303401007386591279),(205,11208286248),(206,15503515688),(207,16980582616),(208,52),(211,991273),(214,118761685950535),(216,140203907596460),(217,8892393596405767504012),(218,13909417050858997809199),(219,9445872513900345172141),(220,11208532008),(221,1974393),(222,37480611392548597035008028),(226,37783433390982035298287645),(227,314474553190503135475955007565),(228,12483674284),(231,115465624213973144219402310),(233,5192925808548345712372336549134494),(234,7822320292946741272648),(235,4612122914325856165917),(236,14094924830806597050415),(237,4169459615997507649616),(238,513166913103383048076674368280103303577666),(240,1139533865389334624),(241,1139542663026655438),(243,86321863524368),(244,124826276911221665302241359),(245,109961431023644),(246,124832438024648248009474088),(247,4464643543926364086301),(248,123709488275615),(249,140750106255527),(251,7859002095970298896479),(252,16174882856),(254,604181237950603191449312477208),(255,131957436235919),(256,1022603762376655270768664232039),(257,8265096195010676318292),(259,139104395952285),(260,702645114753835061),(261,1585336894332993567),(263,8620331124837915797663199229739074),(264,11879702568),(265,309519165997544756919495245870),(266,2576175541247943486333639778295881),(267,11879686184),(268,123314603042287727034376258),(269,1117015317967151224),(270,4353868498393769435161),(271,16174686248),(272,990910129816895621),(273,77380661434356521609183406),(275,4237560856142700392419026187034488278933192740),(276,1153060607593136285),(277,14094924830807268581470),(278,12544348973407935283220),(279,1974312),(280,77077544414117043620905126),(283,1080985420899664029),(284,14020097521897116704797),(285,140204712829085),(286,138552828133500),(288,6937198167393267421107041014636569),(289,38388006895676051561898013),(290,77380144848943670346965168),(291,10267901980),(292,277332120254960645426268094510),(297,9335178530961013309619),(301,1892392),(302,1148550411634589886),(303,37783212016542351700336700),(304,1646632),(305,14093884494344268259387),(307,42374254137046760656881509012809678996),(309,4612217496515839189062),(310,16175128616),(311,972894630654926900),(312,140203236147240),(314,15503794216),(316,9798992004),(317,983027758704023976658424029188),(319,80273342496888),(320,131954147115140),(321,1010191111911895880212456988738),(322,15503704104),(323,12685000861),(324,16107044936),(325,12987079847173117173777),(326,122060220711091),(327,1121517267924459716),(328,12684992564),(329,1062973771169169572),(330,37783211944483109334548540),(331,106394622251642011513487390),(334,9003002018649834406021),(335,117111478493317),(336,124832438024648248009498664),(337,124830114018639879542071318),(338,1135011021691519029),(340,747681659978039336),(342,1148544913472413886),(343,15790984946377372188742),(344,16710541337),(345,17114325164),(349,76473708644076886600949880),(350,812163626551371781151100813337),(351,1148555360644874399),(352,11946483752),(356,5608368711287790272536),(357,124830113842994546272297000),(359,12101528030949210136644),(360,126458199482487),(361,69820152100738889960579112),(362,1035946675981058238),(364,6494033127949890265128),(365,1720513054888607838),(366,1144030862041358423),(367,138555176222816),(368,262474421489161483201370275844),(369,7969682563709480370216),(370,127003793883160),(371,534855084593347380518279217192),(372,13208400242012121096230),(376,12751790120),(377,17114833118),(378,69521204589672051367936024),(381,1564844),(382,116554675683352),(385,15385147571205036466236),(388,140203706269886),(390,983027758704023976658423955460),(397,12987079838376689000521),(398,279808000370424893023302664236),(399,77078245336349749439611014),(402,9408938480159857950892),(405,8302025744948517314766),(407,131956026753228),(408,1035941177416278150),(409,1035945575865442438),(417,1121517267924459668),(418,1139542661952872654),(423,314474553079777631738687881296),(424,15053020595190753755202),(431,134705074340055),(433,689120568419278935),(434,4612208489316785807420),(439,9002984003701568602245),(440,990910129816969349),(441,38387859407310000103342167),(444,9002984002601856114836),(452,314474553079777631738687561757),(455,13577312605488510935113),(456,68623971425745345577507974570825662468),(458,1080995317645164734),(459,968384434159108228),(460,15237582624165011775561),(471,140754603163870),(474,15938549880221713530900),(480,4612068857383009550348),(486,16443416628),(488,1117010365533306933),(490,1153061709319479348),(491,109414159106183),(493,1139547059529613432),(503,12138489085736966996006),(506,10268442652),(511,968391031362986036),(514,1585320400853246025),(516,35062427851552446051024916),(519,990910679572750469),(520,846815067318801235305585868882),(521,9003002018649833971859),(523,702645110458195989),(524,9445881522748330311893),(526,1035911485299933237),(529,15503392821),(531,1153060608667254972),(533,1139548159443697837),(538,1612356293946564646),(549,16980091054),(551,1148557009576755357),(554,1148536116775346377),(556,12618144960200965808201),(559,1080995317645164711),(560,2072801),(564,2040033),(566,129661795582611912733114394),(591,1711436585126035516),(602,10537345054),(605,1135030266232471708),(607,9187469459386929922181),(619,12618104421206980812825),(649,9371648620262064889941),(657,120960709206217),(665,3579091728801498013704),(668,8265145769249046364316),(674,4612231007314922348573),(683,81304430810679363213336642),(695,13208620922792378687558),(698,206716709838901),(699,37783322710517593980764220),(700,61147063979169079613332034659308634178),(703,945861151900920934069114224702),(707,1720514703551979614),(710,124826276812127629019258942),(727,13503521126143398363182),(728,2089126),(732,136349710483552),(733,140204712976573),(734,71633024213228284035801105),(735,1080995317645164718),(736,1144045712428351662),(740,348491185511900002340614545343300781195326),(745,12987079838376689066064),(753,136354542321692),(760,83569326497816),(762,1022438075987951764),(797,106390158108042179981795401),(807,16845881510),(818,116558500888606),(819,13023865238483448176678),(820,2535593389368158013301776670228502),(824,12618009843414641926169),(857,13577312588992682000429),(858,15237582624166085640230),(859,32038674249289998237229062),(860,34155954870293305093595158),(863,136349710483484),(864,1823994134176776196),(865,1842008532686258180),(868,1892524),(870,3547445),(874,14315015698960621871108),(875,118761685827750),(876,13208765037980454543398),(879,1769972931565568044),(881,73752592545788292178264270),(885,3547417),(887,8486470664937689784454),(889,115465033918152339079282710),(890,3547421),(893,614064505325804354452796882997),(895,3350823),(898,14352044320389790793794),(900,1783483730447679532),(902,1819512527466643500),(903,69521425950599287018160262),(904,954846692007116853),(907,279805582297442758076450619465),(911,15237474527328594370598),(912,38388007003775089955758153),(918,1585329197751697425),(919,968391028141875336),(920,1657386792661942317),(922,1585320401457291293),(924,17114218668),(926,5192928280801130306443337251930246),(929,3449161),(930,3481929),(939,9335043411426850447508),(951,14093884491596093481054),(961,3514721),(962,963850593599782998),(972,37480722203628425615786028),(979,1148555359906676908),(980,206716575621238),(981,3481969),(983,122060287959206),(984,16040575151),(989,631424986090592612631042310278),(990,14093884498193834369086),(994,77380587633871624093409445),(998,1585320401322975249),(1015,14020097521897922011165),(1022,1657386790648406055),(1029,7379269648765816537155),(1030,14020088513050473570349),(1032,633902378470284644474674446456),(1046,140754603008175),(1064,15237506057473788264470),(1077,5172564151737207329654103410704422),(1079,136349978918942),(1081,900803498021822473),(1084,140202833797333),(1087,85772174852112),(1089,1144031963700273247),(1090,7464233777429770583498205906436162),(1099,1859774),(1101,1585336894333091871),(1113,140204712886429),(1130,12544276913065118244884),(1131,38387896287281850679541840),(1135,140754603188431),(1136,38388006990260992337477694),(1138,1458335),(1173,614064505584184886568753209375),(1184,1139547060065779832),(1186,14093884494344268242975),(1193,12618036868861838114889),(1199,3383639),(1202,3416445),(1203,3121505),(1204,309521886338974382107604516944),(1206,87421375184920),(1207,1148557009576845532),(1210,1540282755446104086),(1212,3383679),(1218,119858781192347),(1225,136354542321694),(1226,136347495694366),(1228,141295700902008),(1233,193520556818509),(1234,262470492037476332793191841836),(1237,9445881521099398504638),(1241,3416405),(1247,977398225181523992),(1248,9335169515514951745656),(1249,3449173),(1254,36574359997423613681320009),(1259,14093884498192559169598),(1263,1153060608666992819),(1264,139104663568468),(1267,2039848),(1270,9371954918371362455710),(1272,2089138),(1275,1556627),(1283,9297843613625530097688),(1286,117658012614742),(1290,119861063303365),(1291,3383655),(1292,1728678),(1294,2105522),(1295,1153060608667254963),(1296,12618144968447303016470),(1301,13577312605487772540976),(1305,3137879),(1306,1585335794821480477),(1307,29319919527915765965029384),(1313,262470492258846274375257702404),(1315,37783433390982036103757884),(1318,1153061708312854694),(1328,14093884496544566927454),(1331,1585329197751697481),(1333,3514697),(1334,1585329197751713809),(1341,12101573072442572193860),(1343,14020088509750529646652),(1349,1008926177124515936),(1353,14161526950),(1356,9150485859658302169097),(1360,1148555359906676895),(1361,2007230),(1362,3579091736498750930966),(1368,122060287959187),(1369,4612235510914549719069),(1381,1855527031841275912),(1382,77380144848951916751347888),(1384,5192923329947888899567644306800796),(1387,38388006841633956014825492),(1399,16443228326),(1401,123705258901528),(1404,1360031),(1406,139653412757623),(1407,118761685827731),(1408,140204511600855),(1414,1008889887535661109),(1417,123709958054101),(1420,8855473099851636269140),(1430,108203214782563296289038374),(1438,8855121781692070961176),(1445,136349642825769),(1448,633902378470284645574051872888),(1450,140204712845471),(1451,990909029500002437),(1460,14020088509750529458235),(1466,122060220833993),(1467,14020088509750529368109),(1474,9003002018100078477460),(1476,12101501001654058819601),(1477,127008023158985),(1480,12618144951404268347417),(1486,113945870734200160901775437),(1488,140750106263727),(1490,3579091732649990455304),(1493,118761685950662),(1494,122060220833990),(1495,3579082725450735730696),(1496,1035941177416278183),(1501,38388006981253792948256799),(1503,119688342092277903713206338),(1505,4685981958111478079561),(1511,1040450275608510599),(1518,35062427860563493932122132),(1520,134705074331846),(1522,38387896287281850679541852),(1523,14093884498194169970782),(1526,36574359997423613681303569),(1530,38387896287281850679427103),(1535,12987016787982040137801),(1538,1585320401457192977),(1539,4686035998008270037021),(1541,1728702),(1543,118761685926095),(1548,136904097587413),(1550,140204444647640),(1551,31133418946813199999639560),(1556,4686035998005518393373),(1561,4612122919273994035229),(1565,14093884498193834369118),(1570,69521204589670402100879494),(1573,108203214796074095909396553),(1575,4169459609949858037808),(1582,4464643554371925934160),(1595,4685968444013859700798),(1610,2105510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514247 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c203ec03b11d5 0x31145d541138336 0xfe41718096834b 0xa409b426587d6) (w 0x8062d0820085c7 0xfac0068039012d 0x341f582e6812f 0xb9e0fc8922801b)) (q (w 0x692180c3a11761 0x65c0e441a587d6 0x1ce4159823304a2 0x1bfc1b182a08567) (w 0xc4422c80af06a2 0x7a44af891f1192 0x182c31786390f6e 0x249420d81e1124e))) (q (q (w 0x30ec17340af810a 0x23ac0aa885b09be 0x18e43db8979015e 0x784493860b0c5e) (w 0x95c04289250836 0x2be04289250342 0xadc42d84df05a5 0x24740ce860b04a2)) (q (w 0x106c0f08927015e 0x24940d38085124a 0x2cb403e40af810a 0x249400088fd0c5e) (w 0x8d44f8407d810a 0x85c03d82d8834f 0x181411a832504f2 0x44c0ce85f90c06)))) (q (q (q (w 0x9d418f41e984e2 0x70c2ff86030462 0x9c4089819d037e 0x249412b82b903d2) (w 0x2bc494841b010a 0x16c449441c38342 0x2b402441e9815e 0x63c0f440498b06)) (q (w 0x401d88fc815b 0x7a6042892511d6 0x254c26082b90611 0x1f42a0859f0bd6) (w 0x1ea43db895f142e 0x106c0f089270c5e 0x249405680af1252 0x24740f48311010a))) (q (q (w 0x344545407d8386 0x784025825900be 0x17e1cd82448097 0x17c1e58acd0865) (w 0x14e41988be080bf 0x674377810b15a2 0x277c1c0824f0336 0xbec09385930366)) (q (w 0x2a2056c21f05ae 0x1561488055032e 0xcc45d684630861 0x16dc0cb8a4c8153) (w 0x7e152801e815f 0x66e57f83011561 0x1ec08882a904f2 0x6e4056411180e6))))) (q (q (q (q (w 0x2b60ae81970896 0x17e417d82c70f89 0x93c12880310bfe 0x20419a8111015a) (w 0x2b62a78031843e 0xd1427881e30831 0x9e2088c0d105e6 0x460088015002e)) (q (w 0x10200ac2b90509 0x1ec13c401780aa 0xf5c054405580e6 0x2a8421886050746) (w 0x1ce27c82c5085a 0x243203dc11d11dd 0xf54020407d80fa 0x2a60e686b28083))) (q (q (w 0x6ce0b982b90729 0x13043dd41b981a2 0x17fc0b28803180a 0xae40898c0b049a) (w 0x1f043c181b9124e 0x23da0e1c60d0c72 0x6e449941cd8372 0x70e0e681c30c5a)) (q (w 0x210c3f384890e59 0x32402641cd907a 0x5740b281cc809b 0x1f043c181a1009a) (w 0x736306862d0c72 0x6420f0c1551055 0x70c0d0804d039a 0x34414d81448323)))) (q (q (q (w 0x51615c86970c96 0x209c0a280f302d9 0x1f043c183b904b2 0x1a5c02540f38282) (w 0x208a025c9271036 0x2192079c25901e6 0x7ba0e1c14502a2 0x219441582f30982)) (q (w 0x23942ff8072839b 0x2fe07980be80e7 0x5c05f81c30399 0x96402040bf8c5a) (w 0x24cc40e80418d2e 0x23dc020881481e7 0x12c03980f3017e 0x10631b819108c6))) (q (q (w 0x208c403872d03cd 0x1f043c1848904b2 0x183431c8b0d009a 0x64400b841d0c5a) (w 0x5bc02840418082 0x10611780408097 0xae402880af050d 0x2fe230882680e7)) (q (w 0x2bca079c16904b2 0x5a4079804d04b2 0x21aa020c041002e 0x2940c7827d022a) (w 0x57412889091072 0x1e0c47e81b90572 0x18b430786390f82 0x104388804111fe)))))) (q (q (q (q (q (w 0x9640bf881681e7 0x5bc1438909014a 0x18b415c8051015e 0x239c079869f11fe) (w 0x29600b804111fa 0x294057c1690e21 0x20ea020c0170082 0x18dc1e8815d02ea)) (q (w 0x183c31c87c10f06 0x23a448a83b905a2 0x448680410002 0x400c40a58082) (w 0x29602080a50b86 0x7b44d183e70049 0x215c10180990822 0x23f4460890102aa))) (q (q (w 0x1c444af88e70622 0x18e43db87c10f06 0xb4405288ff11f6 0x2ba012c60f0082) (w 0x104012802d0002 0x29fc1164017802e 0x9624489b312ca 0x206a00bc261002d)) (q (w 0x5400b402d80fa 0x180c02e83248083 0x9c44168aef1526 0x26634b82b9033a) (w 0x29613885ff1601 0x6fc16187b10f4d 0x1a3c06d828c815f 0x16a057c0af049a)))) (q (q (q (w 0x17fc057405b862a 0x10612b804081b7 0x682079c2b90559 0x3cc05740418082) (w 0x2be4f885ff0572 0x22079c27716d1 0x5ea038c07100f2 0x1cbc1cb41158876)) (q (w 0xfac03f829f085e 0xfac387416f886e 0xc220bac0410226 0xfac0ba84330746) (w 0x9320bac0410572 0x2dd40ba40db81b6 0x4b20bac25b0082 0x13c198814d0026))) (q (q (w 0x1e603c80a28027 0x4b6072862506dd 0x4a0bac25702e9 0x6c40e0843302a2) (w 0x16d412e83af0ca2 0x4e34f82b90d1a 0x4420bac1750121 0x5fe02c817b8d2e)) (q (w 0x102072c0e504f1 0x13d4278801102fe 0x5408a417f82ea 0x5fc41381918572) (w 0x4520bfc04104b2 0x28540554115850a 0x24419a817e8363 0x8dc06c81b082ff))))) (q (q (q (q (w 0x44c0ba84f509e2 0x151440341b18082 0x10415c81150362 0x5fc19a81750982) (w 0x4540c8881a822b 0xcd40ba84e90082 0x5fe5518b84822b 0x5fa0d8c9f704f1)) (q (w 0x4520bfc23701b2 0xde208ac1bb04b2 0xf341f5843b01ce 0x95c08a809081cf) (w 0x64402041158122 0x1cbc14f82788323 0x10ec006819100fe 0x98440a407f8082))) (q (q (w 0x95c08a807f0323 0x9bc1cb8baa80ff 0x205421b83ff05ee 0x44020807f01ce) (w 0x4540ba84f509e2 0x215a03fc09104b2 0x122448584d302a2 0x1e0c1dc89cd0a1a)) (q (w 0x24657e86390f82 0x20fa073c5131215 0x1e0c202848b0af2 0xee43df87ab0f82) (w 0x1cc42478798822b 0x45458c8839071e 0x273462e80e7099e 0x18e43df87ab0772)))) (q (q (q (w 0x1c3a08ac60f15fa 0xc6c06984c1007e 0x210c24580c90e6a 0xfc41ae89051296) (w 0x1f043c187b91366 0x18e43df87ab023a 0xfe307807f15fa 0xee408a80d718b9)) (q (w 0x183c03f8afd007e 0x67457c403f88ca 0x57412d803e823b 0x209c0918806807f) (w 0x134c244848b1012 0x18ac1dc89cd18ba 0xfc40b88291046 0xfe001860f00fe))) (q (q (w 0x1eac233857910b9 0x121c24484d30f7e 0x18e41dc8c5d139a 0x5d6307807f15fa) (w 0x15320dcc4d30969 0x28643018433074e 0x676194819d049e 0xee400185791039)) (q (w 0x205c09587bf0f56 0x121c12d807f1052 0x273462e84670912 0x57440b88290c56) (w 0xe1c307807f0772 0x134c0a788608377 0x70603f894b037f 0x142c0e1c15b030d))))))) (q (q (q (q (q (q (w 0x1f043c181c1039b 0x208c03f894b0256 0x2bf20ddc1bb120a 0x39c1dc8c5d04b6) (w 0x706307807f1296 0x452067c0cf102d 0x317423380d7033a 0xc03f83b9139a)) (q (w 0x21820f1c60f0c56 0x317444d818702a6 0x241441188430916 0x1f043c181e303cf) (w 0x6ec0e0862b0c72 0x46307803f0022 0x134c47b812310a9 0x1e0c62e850b0912))) (q (q (w 0x23e431586390f82 0x183c19781c300fe 0x134c0aa8854807f 0x18e43e087830a16) (w 0x183c03f88f90c56 0x6ee0a988548247 0x70e03f88f909a6 0x1edc4bc876f03b9)) (q (w 0x7740ce88ec83bb 0xfc09181870386 0x18e447988ef0836 0x1fc47c860f0c56) (w 0x6240a987f2807f 0x1e0c01f81d50e5a 0x205431586390f82 0x4447388f911e6)))) (q (q (q (w 0x964307807f0006 0x1fc0ae88288023 0x133c12d8174807f 0x48e307862b139a) (w 0x48a0a9c2b705e1 0x2022091c00302aa 0x134c091817582a2 0xfc307862b139a)) (q (w 0x126c08e80908247 0x1c143ba812310ae 0x131426987ab00f6 0x273462e87bf099e) (w 0xee401f862b0c72 0x441b3860f00fe 0x208a008c003025e 0x73403f894b037e))) (q (q (w 0x252c09587c10f06 0x1fc00889051046 0x6e447c401184b2 0x1f043c181cd00fe) (w 0x96431588150c72 0x183c03f801111f2 0x122c08e882a8023 0x27341dc84d318ba)) (q (w 0x215a048c60f0c56 0x35c08a8091023a 0x273462e84c509a6 0x18ac001807f0772) (w 0x1f043c181e70c1e 0x183c0e0862b0c72 0x61a048c2590022 0x7bc62e84d30376))))) (q (q (q (q (w 0x20dc0ea862b102a 0x24447388f904b2 0x46307807f0022 0xfc26981b902e9) (w 0x57410388268123 0xeec1d6847b01e2 0x2442c3850b0a0e 0xc00885c300fe)) (q (w 0x1f043c187b712f2 0x183c01f862b0c72 0x134c0a788568123 0x56c3fa40d7902e) (w 0x205c06b850b0776 0x18e43e087830122 0x964307803f0c56 0x9640ae8814807f))) (q (q (w 0x1aa4056403f807e 0x20a4424804d12a2 0x2462e184ff00fe 0x143424581e1100d) (w 0x4ac3e0878309a6 0x5540b287e8815b 0x55c3f240d789a6 0x2b41dd80d71012)) (q (w 0x4401f809109a6 0xeec43f8806815b 0x1e0c056850b0e6a 0x44048812b0f82) (w 0x199201fc259007e 0x24603f890b09a6 0x142c1dd81650fe9 0x18e43e087830122)))) (q (q (q (w 0x1fc485860f0c56 0x170c040803f0e22 0x65c22540118022 0x2463548030807f) (w 0x28aa056c2570021 0x233206bc5a9040a 0x17fc12940f19016 0x1dc02c8120822b)) (q (w 0x1de04788f480b3 0xfac06a8bcf04fd 0x82429181a4823b 0x38431281fc8247) (w 0x4ae06c822081c3 0x154421c81230685 0x4bc352811a825f 0xd208dc47b051e))) (q (q (w 0x76c05c86490556 0x134c2d08bf518ee 0x19bc0f9864e806b 0xa6c30b8229056a) (w 0x205c24588070d4a 0x2e608d847b0562 0x279c08dc2551035 0x89a05cc0b9029f)) (q (w 0x6bc32e814b044a 0x20544068a2b0212 0x148c36689650f56 0x30ec3f187db0fbe) (w 0x209c41185a10c82 0x954001881d103e 0x12fc2af80b90aa2 0x186c097841307d6)))))) (q (q (q (q (q (w 0x11ec60c84c10872 0x1a40d6833c8213 0x1f74291874311d6 0x247416f89231876) (w 0x2e42a881091036 0xbac60c84c10872 0x279c23d855f051e 0x426503881680d3)) (q (w 0x4220a5c131055d 0x2e4034814f0562 0x113c09780ce80d3 0x11ec30b82b11052) (w 0xa3c27880e28173 0x154406d40cf9832 0x117c34440e38572 0x4be12682510bfe))) (q (q (w 0x154415c80e309ea 0x33c41440e38d3a 0x11ec05c82b10212 0x48a034c14f00d2) (w 0x2e621b87571716 0x2e82067c0691695 0x11ec11481098422 0x4ac0d841238536)) (q (w 0x15fa095c2b702a6 0x251c178825b054e 0x2ac1758ba4829f 0x1dec4bc814f01b2) (w 0x2a6443184d30416 0x23d41dc81610256 0x1aa44a3847b011e 0x10aa055c9250246)))) (q (q (q (w 0x8cc0cb81c90896 0xadc47282510bfe 0x24c2091c47b01b3 0x48c431825b006a) (w 0x23d411789470772 0x24942478657011e 0x209406780ab108a 0x16408840ab80d2)) (q (w 0x11ec055894f1332 0x23d202cc65700d2 0xee401a40ab84c2 0x96c43189310156) (w 0x121c32b847b01b2 0x24944a38059120e 0x840348b4b00d2 0x122c422829b08f6))) (q (q (w 0x1a44928059120e 0x84459894e8043 0x164483848b108a 0x86034892508f6) (w 0x235c01ac25b1261 0x218c40084d3077e 0x1244422815102c2 0x2d2c4a689470c82)) (q (w 0x16603489250042 0x23d44008a990a65 0x1645a5822e8157 0xdc4422405980d2) (w 0x253424489070922 0x11ec03489250042 0x44c15c81b08043 0x1644a78021019f))))) (q (q (q (q (w 0x860348b4b00d2 0x211424b8b13120d 0x1660108461129a 0x11ec27184e70655) (w 0x11844a68497120e 0x58c010884500b2 0x8403189e70042 0x35404b827e8043)) (q (w 0xfac4df81fd053a 0x11ec20d890713c2 0x1664a68021020e 0x122c422815d0041) (w 0x38202cc92500b2 0x1244483884507d6 0x106c49280590912 0x5a4010810708f6))) (q (q (w 0x8043d240598042 0x21402c40698b96 0x4c40e740218042 0x2fd426980cd086a) (w 0x76439880d910c6 0x1e0450b89790f56 0x18c42d08c4f0ef6 0x23d44a783b914ce)) (q (w 0x24ec01080b902f6 0x118a02cc931128e 0x1814146842d068e 0x1304269886311ca) (w 0x8431885a10252 0x209449280bd128e 0x28a05cc9070c2a 0x22c50f807106ee)))) (q (q (q (w 0x7ec0fa824b02da 0x2d44111800f03fe 0x2d5406781730572 0x16405c894f1332) (w 0x24c442289250cae 0x6644d2405984b6 0x285c3d58c4b063a 0x179432186450b0a)) (q (w 0x1bc3bd87810bbe 0xee4533825f148e 0x22e46d893b11ea 0x24c401089070a46) (w 0x3864a3827d0c26 0x4d4044846b0aad 0xedc1df81d1004e 0xf0461980eb0dea))) (q (q (w 0x9f407083b503ae 0x8412d8059129a 0x24944a388db1276 0x1664128845017a) (w 0x134c066814b0869 0x2262d0863117ea 0x10cc4c2804f0299 0x218c15b88e509ee)) (q (w 0x1eac0ec87310112 0x1e043c18a1712f2 0xee45338c4f0ef6 0x24c42d0893b11ea) (w 0x13c21b8c0e809f 0x12841a2817b129e 0x13e4a3802107d6 0x5b41c080710145)))))))) (q (q (q (q (q (q (q (w 0x3c0ff85bf03ea 0x33c0b9821b0a72 0x2e44a78b5505e6 0x2494498804f0216) (w 0x3e12d8059108a 0x84498808f0115 0x253412d827d0c26 0x211402c800f0976)) (q (w 0x1ada007c947124a 0x33439883150ffa 0x18c42d082af0d6a 0x134c1dc893b1262) (w 0x1e0c3d5825b12f2 0x218c44d877b0f02 0x253c15d88f501b2 0x2494010823b0966))) (q (q (w 0x2984498404f928e 0x1dec12d85e712f2 0x84269889b17ba 0x218c0618615128e) (w 0x2640a2405982a2 0x13c4838059129e 0x13e0078925104a 0x16632084d317c9)) (q (w 0xbac06d84f502fd 0x5843a188011712 0x44c47a8a670efe 0x24c402c894f0572) (w 0x844a3815110c6 0x115409280e880e3 0x253c0678071086e 0x218c4a3802100b2)))) (q (q (q (w 0x60a02cc93102a2 0x100c15e83e507c6 0x1dfc4d9874302c2 0xee453384090efa) (w 0x1c6498893b11ea 0x1c2044c2b901b5 0x16448380c304c2 0x96c4a386130042)) (q (w 0x2094007804f129a 0xfc16b400f924a 0x13e15b803f84a2 0x49c2c9805f1381) (w 0x1aa410f803f05f6 0xf3c568405987d6 0x17044f6835f0baa 0xb1c09385930216))) (q (q (w 0x118c01f82fb056a 0x1aa4027816d00b2 0x1aa40fc804b043e 0x1c1436a8136809f) (w 0x133c37a83b30776 0x301c3ea8a47098a 0x9f430987ef0c82 0x253c27c801280b3)) (q (w 0x24ec01088f500b2 0x6c0e581f911b6 0x8cc0cb827f0392 0x23941288605046a) (w 0x1e2009c153056e 0x13d413f83cf0136 0x1cf411a81df0242 0x7e40b6824d0566))))) (q (q (q (q (w 0x14408982b9003e 0x218c614894f0d3e 0x13c4a6821f0026 0x209442280bd124a) (w 0x4e007826d001e 0x2c40be82c104f1 0x4f409c89df03ca 0xbec09385930276)) (q (w 0x87c14d86a905ae 0x79200fc013001e 0x20c13c808d02fa 0x9441268197046a) (w 0x9b4498404f85e2 0x13c15388e10c62 0x2eec4b482730b02 0x218c10f84d30c82))) (q (q (w 0x1a7c039404f82a2 0x20041dd804e80a3 0x158447a8051129e 0x2534010861302c2) (w 0x24940078013003e 0x50c530400f9696 0x96c43189310f7a 0x1f2437a897903e2)) (q (w 0x253c32086630faa 0x2f44a386130042 0x11844a6827d104a 0x3c4228879001e) (w 0x312c18a80d28027 0x168450b89c30a7a 0x17842f587c90f9e 0x96c56b82391262)))) (q (q (q (w 0x184c49d8021129e 0x22200fc27d128e 0x2f400f84e9014a 0x3c230894d108a) (w 0x23d44128013120e 0x9845a5800f02c6 0x3e5a5822f1696 0x14009c15510c5)) (q (w 0x1b8a027c00f003f 0xfac6078105068a 0x103c035827e80a3 0x303c216834509fa) (w 0x41c4df83eb179e 0x25c02886ef0836 0x241c4df89e10cee 0x14620d800f020e))) (q (q (w 0x13e028804f11e9 0x218c0888005120d 0x13c4a7899916aa 0x1647a800f0cae) (w 0x106c08389bf0349 0x14608e8266809f 0x3a02cc1d7120d 0x2534121886302aa)) (q (w 0x211449288f50772 0x26fc04b804e80bf 0x3c027c41b020e 0x1ac096805080d7) (w 0x41c4df83eb0c4a 0x17c4a7841b001e 0xee4002894d00b2 0x24944a3884511ea)))))) (q (q (q (q (q (w 0x14615c812e800b 0x1a202cc2610009 0x11140b28801041a 0x57c31885a1001e) (w 0x13d4028405f801e 0x17c4a7899905e6 0x16432b89471262 0x142a98925000a)) (q (w 0x1304153802e80a3 0x1f244bc8c3b0f7a 0x14d2017c00f0fde 0xdc40082f90b7a) (w 0x48444b85f901ea 0x27c403a81650982 0xec05781a70572 0x24c4130802f129e))) (q (q (w 0x3c22288450042 0x1444a68553128e 0x3a002c925000a 0x241a002c00502d2) (w 0x3c47a804f003e 0x7c2a78004803f 0xb1c2fc81d2803f 0x94412787af0642)) (q (w 0x12017c4450dae 0x3c0ae801f0ac2 0x133c262820e800b 0x3e09482ed0f02) (w 0x71200fc9e70009 0x205a01bc61304fa 0x3c204404f84aa 0x13c30a83b90a1a)))) (q (q (q (w 0x18c42d083b901e2 0x3e32b8551103a 0xee462781611679 0x13c00784170b42) (w 0x154412a881d0872 0x6a43c782e8801f 0x9f4075802515ae 0x25b431885a10c2a)) (q (w 0xee41a784d31012 0x64c1f74025903a 0x9405d831500b6 0x961a781c7177e) (w 0x1684318800f104e 0x3c412a881f103a 0x13c30a85510772 0x95440a400f8872))) (q (q (w 0x954411400f801e 0x3e21f811b001e 0x3c027c2551051 0x38c0028021003e) (w 0x154417a400f800a 0x18c4012405184aa 0x207440f80030b42 0x20a2012c6150772)) (q (w 0x209c30c8025183a 0x208c0288817033e 0x1544010801f04aa 0x7a007c00f000a) (w 0x3c40a802184aa 0x3c01085f0801f 0x15940028085003e 0x18c4100400f800a))))) (q (q (q (q (w 0x142af800e803f 0x3e54c810c800b 0x11844988bc31249 0x8600289170846) (w 0x964a6808f07b5 0x14624b85e31249 0x137c5c88a331875 0x8403b405987c2)) (q (w 0x251c002894d07b6 0x4fc4984021929e 0x2f0c26f899480b7 0x1448b88f50232) (w 0x3bc02c899480bf 0x17c412808f120e 0x1448b802100b6 0x76a010c947129e))) (q (q (w 0xbcc0b984c10b3e 0xf6c23d84190b02 0x118449283b9000a 0x55c431405991ea) (w 0x1dec54c895f0ce2 0xee402c8a67175e 0x118449889250622 0x245c4a689990846)) (q (w 0x23d40108677128e 0x5202cc825000a 0x5649880211696 0x21ba02dc4910115) (w 0x1448b8925099a 0x184c13e805a80bf 0x24940b080aa80b7 0x1447a89170622)))) (q (q (q (w 0x16c422805f104a 0x3a02dc947124a 0x3f442886e702d6 0xc4442280bd1326) (w 0x167c47a8005122e 0x58c15c86a10d1a 0x16400a805b104a 0x5ac15e400f8042)) (q (w 0x218c120876b0e8a 0x16c00784c109de 0x245c1888059104a 0x23d44a38015000a) (w 0x86047800f8042 0x84483848900a1 0x96002800f004a 0x18d44a3821d052d))) (q (q (w 0x100c4d9877d002a 0x185401288250186 0x245c010890707c2 0x5044c94051800a) (w 0x1b404382e080b3 0x43409b8319003a 0x135c05b8255084a 0x9f402c886301fa)) (q (w 0x18d449d88db108a 0x1d8c37a86eb008a 0x30c201875912be 0x1448b83e10c2a) (w 0x241c028892502c6 0xcd400a80250042 0xfa007c825001e 0x3a00ac21f0d52))))))) (q (q (q (q (q (q (w 0x2702007cb4b045e 0x76498896f11be 0x24c428582cb0ef5 0x62c5e184cb0043) (w 0x245c4a383b9129e 0x72012c8f5000a 0x1a5c0aa8863028e 0x27841ed800f004a)) (q (w 0x1448b8045129a 0x250200ec94711ea 0xa02012c4c103ee 0x251404e830d0036) (w 0x68c153815510c6 0x62c1518a210de6 0x251c49d88db129e 0xfe4bc895f11ea))) (q (q (w 0x1a5c06885bb1021 0x1dec3c087ab007e 0x9435c850b1262 0xf6c007818d003a) (w 0xee40028917129a 0x4a00ec94711ea 0x23c00e403f899a 0x76002894d07b6)) (q (w 0x25d40bc80c5047d 0x1b344af8391014e 0x2a943c3877b0622 0x200442283bb180a) (w 0x236c47a816502ba 0x245c26585c3001e 0x253a028c561000a 0x1aa411780510096)))) (q (q (q (w 0x2ffa00ec94d003a 0x1afc24887ef12ce 0xfc48b404b8996 0x3a028c00f000a) (w 0x15dc334405982aa 0x3c025894e80b7 0x251c47a8005122e 0x17e24886be8097)) (q (w 0x574422849100b5 0x218c2668613001e 0x1a6002891700b2 0x1ae188871f1595) (w 0xaca00ec0690039 0x1144a689e100ba 0xee45e1802080d3 0x253c01f88f5128e))) (q (q (w 0x245c00780690316 0x16344984021800a 0x543bd82a70596 0x840b28801180a) (w 0xfc034894f0316 0x245c47a800f129a 0xc0c3be4015800a 0x861dc85030e2e)) (q (w 0x245c309800f00be 0x23d44a38035000a 0x1a6495800e807f 0x12441dd86670a09) (w 0x594422818f1002 0x1a44a7815d0b62 0x245c266800f1262 0x133401f826d000a))))) (q (q (q (q (w 0x23d400a805910c6 0x561308005122e 0x160c3618283083d 0x45450e403f8bce) (w 0xa642cb8059884e 0x253c5e189310d92 0x23d44a38005122e 0x3141718a3680d3)) (q (w 0x251438686c100c2 0x55443181010206 0x1bd44bc87ab01ae 0x21143c3877b0f02) (w 0x1a423d84b317fe 0x2f0c49886c90396 0x24ec46d894f0316 0x23d44a383b9122e))) (q (q (w 0x3c00283db004a 0x34436481b2804b 0x1144f0802500ba 0x740028917129a) (w 0x177c01f4025802a 0x24331849f0036 0x1dec0d1896512be 0x845ff89310efa)) (q (w 0x13340808103052a 0x251c1dc893b11b6 0x16c402f801311ea 0x94309804b034e) (w 0x740078005122e 0x24c40db86c88013 0x1dec4bc82db183e 0x200403383bb180a)))) (q (q (q (w 0x1144f086a902ca 0x253c265818b129a 0x6e1dd806a8027 0x23d4004805f0025) (w 0x1448b800f002a 0x72c13486de803b 0x1b241f3846d0f3a 0x1c7c49882490b5e)) (q (w 0xa9c1d98251031e 0x2f9c06085d30636 0x1f4c4bc878313ae 0x190400e86630f92) (w 0x62c26580130c26 0x3c49d88db129e 0x170c002891711ea 0x6a00ec0150012))) (q (q (w 0x2004260893100ce 0x17fc0c7868b1356 0x27c42d882b902ca 0x23d4004801d0d3e) (w 0x540078005122e 0xf8402886fa8013 0x1448b808f120e 0xa2a004c009001e)) (q (w 0x2f0c01a40158ef6 0x245c4a788f5128e 0x32c2c985c88037 0xb5c08482a705f6) (w 0x253402289e10d52 0x1afa00ec21f0996 0x6c00e802584fa 0x62c0048273001e)))))) (q (q (q (q (q (w 0x6e0028917129e 0x764a6847b00d1 0xbbc01481490265 0x9ec03080c5146e) (w 0x1c240de815510c6 0x1eac13180d70152 0x1e044af89790732 0x236c00e863b0ef6)) (q (w 0x62c004800f1276 0x251c00d83b90996 0x23d44a78005122e 0x76004800f004a) (w 0x74012801311e9 0x245c004800f0036 0x3444084013800a 0x144a6899907b6))) (q (q (w 0x4c33b800904e6 0x23c004800f004a 0x94002894d07b6 0x392004c009001e) (w 0xeec60f401381aa 0x374149401b80ce 0x3c00485b8803b 0x1fe45e187f28013)) (q (w 0x1fdc3ff87fb100a 0x207460f8814801f 0x132c027402584aa 0x3dc4f38873004a) (w 0x61c0048551000a 0x94450b856e804b 0xc44319833f0e7e 0x243403283bd0b42)))) (q (q (q (w 0x248c4758929123a 0x5b415b8025005a 0x140048551001e 0x208c5e18814801f) (w 0x962a882b1103a 0x23e443380fd0d71 0x9441489351296 0x3dc2a881571106)) (q (w 0x960078009000a 0x46426f815710b5 0x248c4758929123a 0x154400280f7004a) (w 0x24042800f0012 0xae4068812e801f 0x2400786910aa2 0xa61588008804b))) (q (q (w 0x312c109831d0331 0x19142c28a170f56 0x1e042ef85e50c86 0xdc037825f0ef6) (w 0x184c13e84910a1a 0x231448789190772 0x242a88005122a 0x1544158881c806b)) (q (w 0x1eac3fe853e807f 0x1324109831d142e 0x16142c1877b0f02 0x143401085e50c8a) (w 0x124401b826b00de 0xc413861304fa 0xfc31a83110562 0xa441140218772))))) (q (q (q (q (w 0x9401a80090042 0x201a010c009010a 0x240108029010a 0x55c0c380368043) (w 0x133442a82bf0c7e 0x9c00540358982 0x1bd4376823f026e 0x3fc07e811f0d9a)) (q (w 0x1e1c2f4864501f6 0xd94559805b0166 0x205405e8035146a 0x1447488bd0012) (w 0x214248827d0c26 0x2401088f7106e 0xb2005c025001e 0x2c00480050562))) (q (q (w 0x285c4bc822a8017 0x862b28008801f 0x11a4004400b8016 0x9e4f38008804b) (w 0x2062005c0250015 0x13340ba40258142 0x58400d87e4806b 0x205401a8551103a)) (q (w 0xa401680250016 0x2140048027000a 0x9c03180210012 0xa32002c0090abe) (w 0x944260818f0db2 0x285c15b88e5001e 0x96400240098b42 0x2c40e82e50017)))) (q (q (q (w 0xa2c06680528037 0x25e440f80091012 0x2f0c0da88190b42 0x1efc3c187ab0036) (w 0xee431587b70f82 0x208c40d88290aea 0x1412b80050016 0x9608789328043)) (q (w 0x9e00584231039 0x290a014c47f02e1 0x1ada011c33f0046 0x2ddc2a080430356) (w 0x17342f2802b0b4a 0x160c02480f30b8e 0xb3c19f8023091a 0xa401380930622))) (q (q (w 0x285c53587830f56 0x1f043df896512be 0xb240ac87b90f6e 0x206c40c83b90c5e) (w 0x2c0018823103e 0x84020807f07f2 0x2422010c0050c1e 0x118448c402788c2)) (q (w 0x202440680c68057 0x30ec32087bd173a 0x20a42d080bf0012 0xc010881900fe) (w 0x1ee44b2881f1046 0x18b431c87b712f2 0x14005860f0036 0x183c3168214805b))))))))) (q (q (q (q (q (q (w 0x6c41180010592 0xb601680050016 0x4bc2ff84ed075d 0x14dc01086a1049a) (w 0xb4414801b000e 0x1e00282570016 0x1448e8011121d 0x23f400888fa8037)) (q (w 0x6448d4021800a 0x24a4056891a8033 0x1a016c0050082 0x1e0028257045e) (w 0x243201ac4d301d9 0x9c47e402b8056 0x245403f894a804f 0x23a403f88f8806f))) (q (q (w 0x2c0038190807f 0x5a4003c00504ae 0x2c12d891c8017 0x59426681768083) (w 0x10e003824702ba 0xca024c15d000d 0xacc44b85f9060e 0x4c02a827913e2)) (q (w 0x1c08981a70572 0x29ec07c80228067 0xc4401483b90126 0xcc49a88f91296) (w 0x1e0c3d5822f00f6 0x1edc3e087bf14d6 0x41c001860f0c72 0x1f41fc825b05a2)))) (q (q (q (w 0x8e002800702d2 0x5540b2822f022d 0x254307802302d2 0x1c01d8007000a) (w 0xf42fa801c8047 0x1f3423d8185060e 0x1e14009815b0fee 0x246c0d380550226)) (q (w 0x1f043c1803f0b86 0x183c0038a0d0c72 0x96c011801905a2 0x27a009c657000a) (w 0xfc009883b0922 0x283431c87c10f06 0x8c168860f000e 0x2732009c00504b6))) (q (q (w 0x4c48c82f30982 0x96c168860f007e 0x1c506891b000a 0xd32009c0230032) (w 0x60200ec33302ce 0x2d5c0b2801d01a2 0x4c228815d05fe 0x643c280550b86)) (q (w 0x246c0898169034e 0x4e12d80070046 0x25943c187ef0085 0x183c31c87b90f82) (w 0x6612d88ed000a 0x7aa00ec155000d 0x1c8400e88551852 0x6600280070032))))) (q (q (q (q (w 0x20fc1b981f90511 0x6419a815d180e 0x183c0b4807d0996 0x4c002825b05a2) (w 0x7e447b4019800e 0xdcc3db894901be 0x5a403e84cb0c72 0x1c04a8019004a)) (q (w 0x1412d82d10c1e 0x1fbc05a40198026 0x183c31c87b912ca 0x96c009800505a2) (w 0x8e00c8007141a 0x220c60281650fed 0x18e43e08783003a 0xb4430788e90056))) (q (q (w 0x6412d80130cee 0xec00380050046 0x5c16e4013800e 0x66002825b0026) (w 0x1412d800111fd 0x7e447340238026 0x132c1b982890026 0x6400287210c1e)) (q (w 0x600280010046 0x1c000816900f9 0x56406f87b68003 0x9c26583730102) (w 0x640008025008a 0x1412d80130c1e 0x124026883a8003 0x14009800111f6)))) (q (q (q (w 0x59460280568033 0x8e00280070102 0x11c0ca86ff0431 0x1ad401a80530c8e) (w 0x16845368a61039e 0x216444180cd0046 0x25e43c187ab003a 0x1edc3e087bf142e)) (q (w 0x41c001860f0c72 0x5c48d82d1000e 0x8f412d890f1222 0x6400980010056) (w 0x91c0034001800a 0x5e0b489268027 0x20fc3f3801f0029 0x6664a802e802b))) (q (q (w 0x640cb844b00b1 0x171c284858108f6 0xefc3bd87a51212 0x1fd458c801f0712) (w 0x134c00a81ef11fe 0xa240aa816515fa 0x1fc024816f03f2 0x1c12d8001000a)) (q (w 0x122c5f64015866a 0x5400988570fd2 0x5940aa81f90512 0x2bf4307833502de) (w 0x1c002825b00fe 0x3437740138002 0x14009800d8022 0x4e000825b000e)))))) (q (q (q (q (w 0xbf4018804d002d 0x20f40838265059a 0x248c0fc82d50092 0x4003825b000a) (w 0x1540cd82a8802b 0x248c0fc80150072 0x10431c87b70402 0x1fc57e860f0026)) (q (w 0x4003800504b6 0x20145f680368027 0x5bc0b281f901ce 0x1c12d8afd0c1e) (w 0x4c494841b0092 0x14000807f0016 0x2c0098929001a 0x403f825b000e))) (q (q (w 0x244003400b800a 0x170c002800104b6 0x249c02683f4801b 0x11140108011001a) (w 0x106c003843b0882 0x3600280010016 0x171c442849511a9 0x1340b287f9077a)) (q (w 0xc024883d0192 0x26cc01088eb020e 0x16843df87ab0f72 0x216c00784d909c2) (w 0xb400689230012 0x18e43db841b0036 0x96c03f8afd0c1e 0x1421d84450022)))) (w 0x1c000800b0882 0xd0800504ae 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  intro h28 h44 h64 h75 h80 h81 h91 h96 h114 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3915,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1182,(R Z2139 u44 44),(R u121 Z2942 121)⟩,⟨⟨Z190,Z4011,Z190,Z190⟩,(R Z1521 u32 32),Z2335,(R Z3236 u64 64)⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,(R u114 Z1755 114),Z2437,Z3508⟩,⟨Z923,(R u101 Z1940 101),Z2753,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3935,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1228 96),(R Z2192 u44 44),(R u121 Z2978 121)⟩,⟨⟨(R Z379 u16 16),Z4033,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1545,Z2361,(R u96 Z3300 96)⟩,⟨⟨Z647,Z4136,Z647,Z647⟩,Z1796,Z2482,Z3583⟩,⟨(R u91 Z980 91),(R u101 Z1995 101),Z2811,Z3822⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3956,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1335 u92 92),Z2256,(R u57 Z3106 57)⟩,⟨⟨Z474,Z4081,Z474,Z474⟩,Z1595,Z2382,Z3325⟩,⟨⟨Z724,Z4159,Z724,Z724⟩,(R (R Z1844 u44 44) u52 52),(R Z2618 u52 52),Z3653⟩,⟨(R u85 Z1062 85),Z2034,Z2858,Z3863⟩⟩,⟨⟨⟨Z157,Z3977,Z157,Z157⟩,(R (R u28 Z1420 28) u32 32),Z2273,(R Z3180 u64 64)⟩,⟨⟨Z498,Z4100,Z498,Z498⟩,(R u37 (R u1 Z1678 1) 37),Z2402,Z3412⟩,⟨(R u96 (R u80 Z817 80) 96),(R u101 Z1898 101),(R u116 (R u114 Z2685 114) 116),Z3713⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),(R u57 Z2921 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3919,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1195,(R Z2143 u44 44),Z2946⟩,⟨⟨(R Z270 u5 5),Z4020,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1530 96),Z2341,(R Z3259 u123 123)⟩,⟨⟨(R u28 Z573 28),Z4122,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1760,(R (R Z2459 u16 16) u64 64),Z3521⟩,⟨(R u114 Z928 114),(R u37 Z1959 37),(R Z2776 u50 50),Z3769⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3939,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1245 57),Z2201,(R u121 Z2982 121)⟩,⟨⟨Z429,Z4039,Z429,Z429⟩,Z1569,Z2367,(R u96 Z3305 96)⟩,⟨⟨(R Z665 u69 69),Z4140,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1808,(R u114 Z2577 114),Z3598⟩,⟨(R u28 Z991 28),(R u101 Z2000 101),Z2815,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1340 u92 92),Z2260,(R u57 Z3118 57)⟩,⟨⟨Z478,Z4085,Z478,Z478⟩,(R u96 (R u80 Z1640 80) 96),Z2387,Z3333⟩,⟨⟨(R Z749 u16 16),Z4163,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u116 Z1854 116),(R u116 Z2630 116),Z3661⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2044,(R (R Z2881 u52 52) u64 64),Z3873⟩⟩,⟨⟨⟨Z161,Z3981,Z161,Z161⟩,(R u21 Z1461 21),(R u37 Z2285 37),Z3200⟩,⟨⟨Z503,Z4104,Z503,Z503⟩,(R u101 (R u65 Z1704 65) 101),Z2414,Z3433⟩,⟨(R u96 (R u80 Z822 80) 96),(R u37 Z1906 37),(R u116 (R u114 Z2689 114) 116),Z3719⟩,⟨(R u21 Z1130 21),(R u57 Z2080 57),(R u57 Z2925 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1213 96),Z2165,(R u57 Z2952 57)⟩,⟨⟨Z300,Z4024,Z300,Z300⟩,(R u96 Z1537 96),Z2345,Z3291⟩,⟨⟨(R u80 Z609 80),Z4127,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1773,(R u80 Z2468 80),Z3545⟩,⟨Z943,(R u37 Z1970 37),Z2793,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1271 121),(R (R Z2221 u75 75) u123 123),(R u57 Z3010 57)⟩,⟨⟨(R Z455 u75 75),Z4044,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u96 Z1582 96),Z2373,(R u96 Z3310 96)⟩,⟨⟨Z688,Z4151,Z688,Z688⟩,Z1814,(R u116 (R u114 Z2583 114) 116),Z3613⟩,⟨(R u28 Z1003 28),Z2019,Z2830,Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3967,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2264,(R u121 Z3143 121)⟩,⟨⟨Z486,Z4092,Z486,Z486⟩,(R u96 Z1647 96),Z2391,Z3351⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4167,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,(R u37 (R Z1888 u5 5) 37),(R u116 (R u114 Z2675 114) 116),Z3668⟩,⟨(R u21 Z1082 21),Z2055,Z2889,Z3877⟩⟩,⟨⟨⟨Z173,Z3993,Z173,Z173⟩,Z1496,(R u101 Z2307 101),Z3208⟩,⟨⟨Z507,Z4109,Z507,Z507⟩,Z1727,Z2420,Z3452⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),(R u37 (R u21 Z2710 21) 37),Z3735⟩,⟨(R u21 Z1144 21),(R u121 Z2102 121),(R u57 Z2929 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3930,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z1222 96),Z2169,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z332,Z4029,Z332,Z332⟩,(R u96 Z1541 96),Z2353,Z3295⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,Z1785,(R u80 Z2474 80),Z3566⟩,⟨Z968,Z1983,(R u114 Z2798 114),Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3950,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1299 28),Z2252,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,(R u96 (R u91 Z1586 91) 96),Z2377,Z3319⟩,⟨⟨(R u80 Z701 80),Z4155,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1825,Z2606,Z3637⟩,⟨(R u116 Z1019 116),Z2028,Z2842,Z3859⟩⟩,⟨⟨⟨Z150,Z3971,Z150,Z150⟩,(R u28 Z1410 28),Z2268,Z3167⟩,⟨⟨Z492,Z4096,Z492,Z492⟩,Z1659,Z2398,Z3390⟩,⟨(R u96 (R u80 Z813 80) 96),(R u101 Z1892 101),(R u116 Z2680 116),Z3707⟩,⟨(R u85 Z1107 85),Z2061,(R u57 Z2915 57),Z3881⟩⟩,⟨⟨⟨Z179,Z4003,Z179,Z179⟩,Z1510,Z2325,(R Z3232 u64 64)⟩,⟨⟨Z513,Z4113,Z513,Z513⟩,(R u114 Z1750 114),Z2427,Z3467⟩,⟨Z897,(R u101 Z1936 101),(R u101 (R u85 Z2736 85) 101),Z3756⟩,⟨(R u85 Z1167 85),Z2117,(R u121 Z2934 121),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3916,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1188,(R Z2140 u44 44),(R u121 Z2943 121)⟩,⟨⟨Z258,Z4013,Z258,Z258⟩,(R Z1524 u32 32),Z2336,Z3237⟩,⟨⟨Z530,Z4119,Z530,Z530⟩,Z1756,(R (R Z2456 u44 44) u64 64),Z3515⟩,⟨(R u114 Z924 114),(R u101 Z1941 101),Z2767,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3936,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1231,(R Z2193 u44 44),(R u121 Z2979 121)⟩,⟨⟨Z402,Z4036,Z402,Z402⟩,Z1546,Z2362,Z3302⟩,⟨⟨Z648,Z4137,Z648,Z648⟩,Z1798,(R Z2511 u50 50),Z3586⟩,⟨(R u91 Z982 91),(R u101 Z1996 101),Z2812,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3957,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1336 u92 92),Z2257,(R u57 Z3111 57)⟩,⟨⟨Z475,Z4082,Z475,Z475⟩,(R u91 Z1597 91),Z2383,Z3327⟩,⟨⟨Z740,Z4160,Z740,Z740⟩,Z1848,(R Z2619 u52 52),Z3654⟩,⟨(R u85 Z1066 85),Z2035,Z2859,Z3864⟩⟩,⟨⟨⟨Z158,Z3978,Z158,Z158⟩,(R u21 Z1449 21),Z2275,(R Z3181 u64 64)⟩,⟨⟨Z499,Z4101,Z499,Z499⟩,(R u101 (R u65 Z1692 65) 101),Z2409,Z3427⟩,⟨(R u96 (R u80 Z819 80) 96),(R u101 Z1901 101),(R u116 (R u114 Z2686 114) 116),Z3715⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),(R u57 Z2922 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1198,Z2150,(R u57 Z2947 57)⟩,⟨⟨Z286,Z4021,Z286,Z286⟩,Z1532,Z2342,(R Z3260 u123 123)⟩,⟨⟨(R u28 Z579 28),Z4123,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1765,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3522⟩,⟨(R u114 Z929 114),(R u37 Z1960 37),(R Z2778 u50 50),Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3940,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1256 u27 27),(R Z2217 u123 123),(R u57 Z3000 57)⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1573,Z2368,(R u96 Z3306 96)⟩,⟨⟨(R Z668 u69 69),Z4148,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1809,(R u116 (R u114 Z2579 114) 116),Z3602⟩,⟨Z995,Z2011,Z2823,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3961,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2261,(R u121 Z3132 121)⟩,⟨⟨Z479,Z4086,Z479,Z479⟩,(R u96 Z1641 96),Z2388,Z3337⟩,⟨⟨(R u80 Z760 80),Z4164,(R u80 Z760 80),(R u80 Z760 80)⟩,(R u116 Z1860 116),Z2639,Z3663⟩,⟨Z1076,Z2047,(R (R Z2884 u52 52) u64 64),Z3874⟩⟩,⟨⟨⟨Z162,Z3983,Z162,Z162⟩,Z1470,(R u37 Z2291 37),Z3205⟩,⟨⟨Z504,Z4105,Z504,Z504⟩,Z1712,Z2415,Z3439⟩,⟨(R u96 (R u80 Z823 80) 96),(R u37 Z1907 37),(R u116 Z2692 116),Z3721⟩,⟨(R u21 Z1131 21),(R u121 Z2093 121),(R u57 Z2926 57),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1216 96),Z2166,(R u57 Z2953 57)⟩,⟨⟨Z309,Z4025,Z309,Z309⟩,(R u96 Z1538 96),Z2346,Z3292⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4128,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1774,(R u80 Z2470 80),Z3560⟩,⟨Z946,(R u37 Z1971 37),Z2794,Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2222 u75 75) u123 123),(R u57 Z3011 57)⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,(R u96 Z1583 96),Z2374,Z3311⟩,⟨⟨(R Z693 u16 16),Z4152,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1817,(R u114 Z2586 114),Z3620⟩,⟨(R u28 Z1006 28),Z2022,Z2837,Z3835⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3968,(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2265,(R u121 Z3144 121)⟩,⟨⟨Z488,Z4093,Z488,Z488⟩,(R u96 (R u80 Z1648 80) 96),Z2392,Z3357⟩,⟨(R u80 Z808 80),(R u101 Z1889 101),(R u116 (R u114 Z2676 114) 116),Z3670⟩,⟨(R u21 Z1085 21),Z2058,(R u116 Z2903 116),Z3878⟩⟩,⟨⟨⟨Z175,Z3995,Z175,Z175⟩,Z1500,(R u101 Z2310 101),Z3209⟩,⟨⟨Z508,Z4110,Z508,Z508⟩,(R Z1735 u50 50),Z2421,Z3454⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),(R u37 (R u21 Z2716 21) 37),Z3739⟩,⟨(R u85 Z1156 85),(R u121 Z2106 121),(R u121 Z2931 121),Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,Z3931,Z35,Z35⟩,(R u96 Z1223 96),Z2170,(R u121 Z2975 121)⟩,⟨⟨(R Z352 u69 69),Z4030,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1542 96),Z2354,Z3296⟩,⟨⟨Z628,Z4132,Z628,Z628⟩,Z1787,(R u80 Z2476 80),Z3569⟩,⟨(R u91 Z970 91),(R u101 Z1985 101),Z2799,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1300 28),Z2253,(R u116 Z3095 116)⟩,⟨⟨Z469,Z4049,Z469,Z469⟩,(R u96 Z1587 96),Z2378,Z3321⟩,⟨⟨(R u80 Z710 80),Z4156,(R u80 Z710 80),(R u80 Z710 80)⟩,(R (R Z1839 u44 44) u52 52),Z2613,Z3644⟩,⟨(R Z1036 u92 92),Z2029,Z2850,Z3860⟩⟩,⟨⟨⟨Z151,Z3972,Z151,Z151⟩,(R u28 Z1414 28),Z2269,Z3176⟩,⟨⟨Z495,Z4097,Z495,Z495⟩,(R u37 (R u1 Z1666 1) 37),Z2399,Z3399⟩,⟨(R u80 Z814 80),(R u101 Z1894 101),(R u116 Z2682 116),Z3708⟩,⟨(R u85 Z1108 85),Z2062,(R u57 Z2916 57),Z3882⟩⟩,⟨⟨⟨Z181,Z4005,Z181,Z181⟩,Z1518,Z2329,(R Z3233 u64 64)⟩,⟨⟨Z516,Z4114,Z516,Z516⟩,Z1751,Z2430,Z3501⟩,⟨Z920,(R u101 Z1937 101),(R u101 (R u85 Z2742 85) 101),Z3758⟩,⟨(R u85 Z1168 85),Z2122,(R u121 Z2939 121),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3917,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1189,(R Z2141 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z261,Z4015,Z261,Z261⟩,(R u96 Z1527 96),Z2339,Z3247⟩,⟨⟨(R Z533 u27 27),Z4120,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u114 Z1757 114),(R (R Z2457 u16 16) u44 44),Z3517⟩,⟨(R u114 Z925 114),Z1957,Z2768,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3937,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1235,(R Z2194 u44 44),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,Z1551,Z2365,(R u96 Z3303 96)⟩,⟨⟨Z651,Z4138,Z651,Z651⟩,Z1799,(R u121 (R u114 Z2516 114) 121),Z3587⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),Z2813,Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1337 u92 92),Z2258,(R u57 Z3112 57)⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,(R u91 Z1598 91),Z2385,Z3328⟩,⟨⟨Z741,Z4161,Z741,Z741⟩,Z1849,(R u116 Z2626 116),Z3656⟩,⟨(R u85 Z1068 85),Z2042,Z2862,Z3866⟩⟩,⟨⟨⟨Z159,Z3979,Z159,Z159⟩,(R u21 Z1452 21),Z2276,(R Z3182 u64 64)⟩,⟨⟨Z500,Z4102,Z500,Z500⟩,(R u101 (R u65 Z1698 65) 101),Z2411,Z3430⟩,⟨(R u96 (R u80 Z820 80) 96),(R u101 (R Z1904 u69 69) 101),(R u116 (R u114 Z2687 114) 116),Z3716⟩,⟨Z1128,(R u57 Z2074 57),(R u57 Z2923 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1201,Z2156,(R u57 Z2949 57)⟩,⟨⟨Z290,Z4022,Z290,Z290⟩,Z1533,Z2343,(R Z3262 u123 123)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4124,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1770,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3524⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),(R u114 Z2790 114),Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3941,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2219 u75 75) u123 123),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z441 65),Z4041,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1574 u27 27) u32 32),Z2369,(R u96 Z3308 96)⟩,⟨⟨(R Z669 u69 69),Z4149,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1811,(R u116 (R u114 Z2580 114) 116),Z3608⟩,⟨(R u28 Z997 28),Z2016,Z2824,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3963,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2262,(R u121 Z3137 121)⟩,⟨⟨Z480,Z4089,Z480,Z480⟩,(R u96 (R u80 Z1642 80) 96),Z2389,Z3339⟩,⟨⟨(R Z776 u75 75),Z4165,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1866,(R Z2646 u123 123),Z3665⟩,⟨(R u21 Z1078 21),Z2048,(R (R Z2885 u52 52) u64 64),Z3875⟩⟩,⟨⟨⟨Z164,Z3989,Z164,Z164⟩,(R u85 Z1481 85),Z2299,Z3206⟩,⟨⟨Z505,Z4107,Z505,Z505⟩,Z1723,Z2416,Z3446⟩,⟨(R u80 Z825 80),(R u37 Z1908 37),(R u116 Z2693 116),Z3722⟩,⟨(R u21 Z1133 21),(R u121 Z2096 121),(R u57 Z2927 57),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1217 96),Z2167,(R u57 Z2956 57)⟩,⟨⟨(R Z323 u5 5),Z4027,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1539 96),Z2347,Z3293⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,Z1775,(R u80 Z2471 80),Z3563⟩,⟨(R Z957 u27 27),(R u37 Z1972 37),(R u114 Z2796 114),Z3791⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2250,(R u57 Z3013 57)⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,(R u96 (R u91 Z1584 91) 96),Z2375,Z3317⟩,⟨⟨(R Z694 u16 16),Z4153,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1818,(R u114 Z2592 114),Z3632⟩,⟨(R Z1012 u52 52),Z2023,Z2840,Z3854⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,(R u28 Z1408 28),Z2266,Z3155⟩,⟨⟨Z489,Z4094,Z489,Z489⟩,(R u96 (R u80 Z1652 80) 96),Z2394,Z3372⟩,⟨(R u96 (R u80 Z809 80) 96),(R u101 Z1890 101),(R u116 (R u114 Z2677 114) 116),Z3680⟩,⟨(R u85 Z1103 85),Z2059,Z2909,Z3879⟩⟩,⟨⟨⟨Z176,Z3997,Z176,Z176⟩,Z1506,(R u101 Z2316 101),Z3210⟩,⟨⟨Z510,Z4111,Z510,Z510⟩,(R Z1737 u50 50),Z2425,Z3458⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),(R u37 (R u21 Z2719 21) 37),Z3742⟩,⟨(R u85 Z1159 85),(R u121 Z2109 121),(R u121 Z2932 121),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3933,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1225 96),Z2181,(R u121 Z2976 121)⟩,⟨⟨(R Z374 u16 16),Z4031,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1543,Z2356,(R u96 Z3297 96)⟩,⟨⟨(R Z643 u5 5),Z4134,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1788,(R u80 Z2477 80),Z3570⟩,⟨(R u91 Z971 91),(R u101 Z1986 101),Z2803,Z3820⟩⟩,⟨⟨⟨Z87,Z3952,Z87,Z87⟩,(R u28 Z1302 28),Z2254,(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z471,Z4079,Z471,Z471⟩,(R u96 Z1588 96),Z2379,Z3322⟩,⟨⟨(R u80 Z712 80),Z4157,(R u80 Z712 80),(R u80 Z712 80)⟩,(R (R Z1842 u44 44) u52 52),(R Z2615 u52 52),Z3645⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2030,Z2852,Z3861⟩⟩,⟨⟨⟨Z152,Z3974,Z152,Z152⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2270,Z3178⟩,⟨⟨Z496,Z4098,Z496,Z496⟩,(R u37 (R u1 Z1672 1) 37),Z2400,Z3401⟩,⟨(R u96 (R u80 Z815 80) 96),(R u101 Z1895 101),(R u116 Z2683 116),Z3710⟩,⟨(R u85 Z1109 85),Z2063,(R u57 Z2917 57),Z3883⟩⟩,⟨⟨⟨Z182,Z4006,Z182,Z182⟩,Z1519,Z2330,(R Z3234 u64 64)⟩,⟨⟨Z519,Z4115,Z519,Z519⟩,(R u114 Z1752 114),Z2432,Z3505⟩,⟨Z921,(R u101 Z1938 101),(R u101 (R u85 Z2745 85) 101),Z3759⟩,⟨(R u85 Z1170 85),Z2135,(R u121 Z2940 121),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3918,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1194,Z2142,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z262,Z4017,Z262,Z262⟩,(R u96 Z1529 96),Z2340,(R Z3258 u123 123)⟩,⟨⟨Z565,Z4121,Z565,Z565⟩,(R u114 Z1758 114),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3519⟩,⟨(R u114 Z927 114),Z1958,Z2769,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3938,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1242 57),(R Z2195 u44 44),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1553,Z2366,Z3304⟩,⟨⟨Z663,Z4139,Z663,Z663⟩,Z1800,(R u116 (R u114 Z2571 114) 116),Z3589⟩,⟨Z989,(R u101 Z1998 101),Z2814,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1338 u92 92),Z2259,(R u57 Z3117 57)⟩,⟨⟨Z477,Z4084,Z477,Z477⟩,(R u96 (R u80 Z1635 80) 96),Z2386,Z3331⟩,⟨⟨(R Z748 u16 16),Z4162,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u116 Z1852 116),(R u116 Z2627 116),Z3658⟩,⟨(R u85 Z1073 85),Z2043,(R (R Z2880 u52 52) u64 64),Z3868⟩⟩,⟨⟨⟨Z160,Z3980,Z160,Z160⟩,(R u21 Z1458 21),(R u37 Z2278 37),(R Z3184 u64 64)⟩,⟨⟨Z501,Z4103,Z501,Z501⟩,(R u101 (R u65 Z1703 65) 101),Z2413,Z3432⟩,⟨(R u80 Z821 80),Z1905,(R u116 (R u114 Z2688 114) 116),Z3718⟩,⟨Z1129,(R u57 Z2076 57),(R u57 Z2924 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1203 u32 32),Z2164,(R u57 Z2950 57)⟩,⟨⟨(R Z298 u69 69),Z4023,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1536,Z2344,(R Z3263 u123 123)⟩,⟨⟨(R u80 Z604 80),Z4126,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1771,(R u80 Z2465 80),Z3525⟩,⟨Z936,(R u37 Z1969 37),(R u114 Z2792 114),Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1268 121),(R (R Z2220 u75 75) u123 123),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 (R u91 Z1580 91) 96),Z2372,(R u96 Z3309 96)⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1813,(R u116 (R u114 Z2581 114) 116),Z3611⟩,⟨(R u28 Z1000 28),Z2017,Z2829,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2263,(R u121 Z3138 121)⟩,⟨⟨Z481,Z4090,Z481,Z481⟩,(R u96 (R u80 Z1646 80) 96),Z2390,Z3341⟩,⟨⟨(R u80 Z804 80),Z4166,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u37 Z1878 37),(R u116 (R u114 Z2674 114) 116),Z3666⟩,⟨(R u21 Z1080 21),Z2053,(R u116 Z2886 116),Z3876⟩⟩,⟨⟨⟨Z172,Z3990,Z172,Z172⟩,(R u85 Z1488 85),(R u101 Z2304 101),Z3207⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,Z1725,Z2418,Z3449⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),Z2700,Z3724⟩,⟨(R u21 Z1142 21),(R u121 Z2100 121),(R u57 Z2928 57),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3929,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1219 96),Z2168,(R u121 Z2973 121)⟩,⟨⟨Z331,Z4028,Z331,Z331⟩,(R u96 Z1540 96),Z2348,(R u96 Z3294 96)⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,Z1782,Z2472,Z3564⟩,⟨(R u91 Z967 91),(R u37 Z1974 37),(R u114 Z2797 114),Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3949,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1288,Z2251,Z3052⟩,⟨⟨Z465,Z4047,Z465,Z465⟩,(R u96 (R u91 Z1585 91) 96),Z2376,Z3318⟩,⟨⟨(R Z697 u16 16),Z4154,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1819,Z2594,Z3635⟩,⟨Z1016,Z2025,Z2841,Z3858⟩⟩,⟨⟨⟨Z146,Z3970,Z146,Z146⟩,(R u28 Z1409 28),Z2267,Z3158⟩,⟨⟨Z491,Z4095,Z491,Z491⟩,(R u96 (R Z1654 u92 92) 96),Z2395,Z3380⟩,⟨(R u96 (R u80 Z811 80) 96),(R u101 Z1891 101),(R u116 Z2679 116),Z3689⟩,⟨(R u85 Z1106 85),Z2060,(R u57 Z2914 57),Z3880⟩⟩,⟨⟨⟨Z178,Z3999,Z178,Z178⟩,Z1507,(R u101 Z2317 101),Z3211⟩,⟨⟨Z511,Z4112,Z511,Z511⟩,Z1749,Z2426,Z3463⟩,⟨Z883,(R u101 Z1934 101),(R u37 (R u21 Z2720 21) 37),Z3746⟩,⟨(R u85 Z1166 85),Z2112,(R u121 Z2933 121),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3934,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1226 96),(R Z2191 u44 44),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z378 u16 16),Z4032,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1544,Z2358,(R u96 Z3299 96)⟩,⟨⟨(R Z644 u5 5),Z4135,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1791,(R u80 Z2480 80),Z3582⟩,⟨(R u91 Z979 91),(R u101 Z1987 101),Z2806,Z3821⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z1313,Z2255,Z3105⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,(R u96 Z1589 96),Z2381,Z3323⟩,⟨⟨Z715,Z4158,Z715,Z715⟩,(R (R Z1843 u44 44) u52 52),(R Z2616 u52 52),Z3652⟩,⟨(R u85 Z1060 85),Z2031,Z2855,Z3862⟩⟩,⟨⟨⟨Z156,Z3976,Z156,Z156⟩,(R (R u28 (R Z1419 u27 27) 28) u32 32),Z2271,(R Z3179 u64 64)⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,(R u37 (R u1 Z1677 1) 37),Z2401,Z3410⟩,⟨(R u80 Z816 80),(R u101 Z1896 101),(R u116 (R u114 Z2684 114) 116),Z3712⟩,⟨(R u85 Z1110 85),Z2064,(R u57 Z2919 57),Z3884⟩⟩,⟨⟨⟨Z187,Z4009,Z187,Z187⟩,Z1520,Z2332,(R Z3235 u64 64)⟩,⟨⟨Z521,Z4117,Z521,Z521⟩,Z1753,Z2435,Z3506⟩,⟨(R u114 Z922 114),(R u101 Z1939 101),(R u101 (R u85 Z2746 85) 101),Z3760⟩,⟨(R u85 Z1171 85),(R Z2138 u44 44),(R u121 Z2941 121),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
