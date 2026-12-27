import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2607348 : Store4 := (node (node (node (node (node (lf 57349) (lf 1387141674136125460) (lf 123709890978005) (lf 3522871)) (node (lf 46731190509573) (lf 139101174472877) (lf 66527500509225) (lf 3506535)) (node (lf 35736342732817) (lf 1035941177416278150) (lf 2023635) (lf 136350717116456)) (node (lf 3288703013) (lf 5704933395) (lf 3187075) (lf 3288703013))) (node (node (lf 13221601413) (lf 16577388711) (lf 8265136760400524181660) (lf 3211591)) (node (lf 30238650327047) (lf 11732417495893935570974) (lf 15638012073) (lf 3219847)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 16443416757) (lf 109964048269376)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 3408145) (lf 15906349229))) (node (node (lf 40134925950983) (lf 136352328220840) (lf 123709823844560) (lf 3375445)) (node (lf 120407060603027) (lf 11806208975238779502624) (lf 201218077605934) (lf 1474612)) (node (lf 56627600613383) (lf 14832738501) (lf 8255135803) (lf 136354475212896)) (node (lf 16040583343) (lf 123709622509769) (lf 3326241) (lf 16040583343))) (node (node (lf 927837191354310790) (lf 68723570860061) (lf 56631493189671) (lf 3318163)) (node (lf 52229017165847) (lf 14295867589) (lf 130857454665904) (lf 136349911810076)) (node (lf 10920940892388331913224) (lf 16040714383) (lf 1139548161054703804) (lf 10920940892388331913224)) (node (lf 12953460909) (lf 16846135515) (lf 3326251) (lf 12953460909)))) (node (node (node (lf 1106053) (lf 12148056213) (lf 121510733455517) (lf 3244351)) (node (lf 10182981046450943836164) (lf 139100905906333) (lf 15638257833) (lf 3244399)) (node (lf 10625756967207516225564) (lf 40136939708425) (lf 2056371) (lf 123157382692916)) (node (lf 4094009381) (lf 14698602707) (lf 3260675) (lf 4094009381))) (node (node (lf 1543577607) (lf 16711606453) (lf 53332690034719) (lf 3375433)) (node (lf 10256632915856606773254) (lf 12953575607) (lf 2072813) (lf 3391869)) (node (lf 12148088997) (lf 181425459019852) (lf 16712130743) (lf 136352327729216)) (node (lf 4228259887) (lf 1761367) (lf 3227925) (lf 4228259887))) (node (node (lf 110512261111943) (lf 4228341787) (lf 1013430876934635680) (lf 3539285)) (node (lf 1286173) (lf 12953559201) (lf 1958095) (lf 1736788)) (node (lf 10847144912193109417990) (lf 8707854109071898083468) (lf 16980598971) (lf 138555109113976)) (node (lf 26941189333009) (lf 136904298930389) (lf 3309861) (lf 26941189333009))) (node (node (lf 97317584773257) (lf 35738221912093) (lf 13208364209916567142438) (lf 3490145)) (node (lf 52231030431767) (lf 1630279) (lf 1007667) (lf 105563719991326)) (node (lf 11342749833) (lf 123709085573321) (lf 16779231470) (lf 11342749833)) (node (lf 7084346957107568115856) (lf 53332555817045) (lf 3522863) (lf 7084346957107568115856)))) (node (node (node (lf 4630585349) (lf 30239992635415) (lf 139103322218701) (lf 3522881)) (node (lf 117110136348821) (lf 35738356244535) (lf 2040041) (lf 3359091)) (node (lf 106113677910161) (lf 12101532530700077006856) (lf 16980582645) (lf 105565330604086)) (node (lf 90673421238059478307602444) (lf 51132995510293) (lf 3514795) (lf 90673421238059478307602444))) (node (node (lf 2617434119) (lf 12953493673) (lf 52232641437727) (lf 3162443)) (node (lf 118209782145159) (lf 12819325087) (lf 16980484269) (lf 3383707)) (node (lf 12148056197) (lf 5436448837) (lf 16577781943) (lf 136352864600136)) (node (lf 3154436111) (lf 1540278906820018198) (lf 3277083) (lf 3154436111))) (node (node (lf 15944059559941) (lf 12685107355) (lf 15906414757) (lf 3490135)) (node (lf 85837127663781805736280084) (lf 46734143692805) (lf 16040911023) (lf 2031736)) (node (lf 1035927981531652230) (lf 7449747535) (lf 8389615709) (lf 1035927981531652230)) (node (lf 11215841098488869093392) (lf 1117015867454570708) (lf 3309863) (lf 11215841098488869093392))) (node (node (lf 1543675923) (lf 68723570745373) (lf 9076870068535266394278) (lf 3195235)) (node (lf 855771900802187414) (lf 47833655336967) (lf 1666398938913718322) (lf 126454441230366)) (node (lf 483373) (lf 14027432137) (lf 16510730430) (lf 483373)) (node (lf 3557187603) (lf 53332555767885) (lf 3375413) (lf 3557187603)))) (node (node (node (lf 10000343173) (lf 1396146124410372118) (lf 121510330736797) (lf 3260741)) (node (lf 1237015) (lf 35738356146207) (lf 16712016041) (lf 3449251)) (node (lf 123708011454621) (lf 114912455598217) (lf 16980549845) (lf 123157516910646)) (node (lf 12684992677) (lf 1531274456545656852) (lf 3178765) (lf 12684992677))) (node (node (lf 11208417415) (lf 105565331554472) (lf 6510321697) (lf 3293515)) (node (lf 10404369013426366930962) (lf 7084410014100092207262) (lf 15906480301) (lf 126453501706256)) (node (lf 25841275035655) (lf 5167947789) (lf 1121531563521933528) (lf 123159664394326)) (node (lf 11879702695) (lf 1108003719927611542) (lf 3522847) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 35738222026805) (lf 1099005867595432100) (lf 3277149)) (node (lf 8117414155484147122316) (lf 112713432342661) (lf 130857723298000) (lf 100066027552796)) (node (lf 26940786647049) (lf 6375989263) (lf 14020088513050138345532) (lf 26940786647049)) (node (lf 12953460911) (lf 8255152219) (lf 3162411) (lf 12953460911))) (node (node (lf 12013707411) (lf 139100906021045) (lf 1908841) (lf 3359079)) (node (lf 53328528793629) (lf 12027736546106405347334) (lf 2007251) (lf 105564391079976)) (node (lf 1532077) (lf 14027399313) (lf 8389402689) (lf 1532077)) (node (lf 33538661834773) (lf 68725718556749) (lf 3359031) (lf 33538661834773))))) (node (node (node (node (lf 155653) (lf 1387137825643986964) (lf 139103322218715) (lf 3178813)) (node (lf 46732801187861) (lf 139101174472861) (lf 1908967) (lf 3539303)) (node (lf 53328528777233) (lf 1035945575865442438) (lf 2023603) (lf 100067638165556)) (node (lf 4094042157) (lf 14430150867) (lf 3195139) (lf 4094042157))) (node (node (lf 11074183301) (lf 9076653868811560468630) (lf 9298167940976811278492) (lf 3227975)) (node (lf 47830836371463) (lf 11732417495893935505438) (lf 136904835670185) (lf 3277179)) (node (lf 1315075283132653572) (lf 647245) (lf 2040055) (lf 116561118134336)) (node (lf 8707709976289488437388) (lf 9002984002601856041108) (lf 3522833) (lf 8707709976289488437388))) (node (node (lf 40134925950981) (lf 4228358203) (lf 123709823844512) (lf 3391829)) (node (lf 120409073885339) (lf 12953575613) (lf 1958119) (lf 1490998)) (node (lf 56628540203047) (lf 15906480325) (lf 1702428837122097210) (lf 138553498501216)) (node (lf 16040452239) (lf 136904298930391) (lf 3178789) (lf 16040452239))) (node (node (lf 26940249612297) (lf 35738221977645) (lf 13208364209916567371846) (lf 3342687)) (node (lf 52231030448159) (lf 13758931077) (lf 129757943038128) (lf 138548935098396)) (node (lf 97318121824421) (lf 1712209) (lf 1139548161054572732) (lf 97318121824421)) (node (lf 11879686289) (lf 14832853147) (lf 3391789) (lf 11879686289)))) (node (node (node (lf 1204359) (lf 9002857884217955877012) (lf 139103053766813) (lf 3326271)) (node (lf 117108525670547) (lf 7084401006900703232156) (lf 15638257865) (lf 3285391)) (node (lf 10625756967207516209168) (lf 12101532530700077023300) (lf 1859795) (lf 126455917625396)) (node (lf 3020201997) (lf 14430134419) (lf 3293443) (lf 3020201997))) (node (node (lf 2617319431) (lf 12953510057) (lf 53332690001999) (lf 3408201)) (node (lf 10256777031044682629126) (lf 12953575599) (lf 1941709) (lf 3416479)) (node (lf 11342749829) (lf 1695949) (lf 2023655) (lf 138551351017536)) (node (lf 3288719375) (lf 52232641372183) (lf 3211543) (lf 3288719375))) (node (node (lf 110512261111941) (lf 8254906427) (lf 1859683) (lf 3359063)) (node (lf 51131384569883) (lf 869299194305052832) (lf 1958063) (lf 1753174)) (node (lf 127005338443943) (lf 1695823) (lf 2056411) (lf 127005338443943)) (node (lf 35737416605737) (lf 136903762026697) (lf 3326245) (lf 35737416605737))) (node (node (lf 6493974569610265067656) (lf 33538661785629) (lf 128108608413863) (lf 3514795)) (node (lf 52231030431759) (lf 47834058006599) (lf 811091) (lf 109961766567966)) (node (lf 11879653513) (lf 14027448521) (lf 137455464202430) (lf 11879653513)) (node (lf 1466419) (lf 68725718605909) (lf 3178801) (lf 1466419)))) (node (node (node (lf 2483200005) (lf 34638307581975) (lf 123709890863261) (lf 3547567)) (node (lf 117110136283269) (lf 35738356244511) (lf 1908937) (lf 3252619)) (node (lf 123708011454623) (lf 114912455614661) (lf 2040053) (lf 109963377180726)) (node (lf 11879686309) (lf 1531274456545771588) (lf 3547567) (lf 11879686309))) (node (node (lf 4764917767) (lf 16711688373) (lf 12913153249393756454942) (lf 3195211)) (node (lf 17044376608787) (lf 12819292335) (lf 15906480301) (lf 3342721)) (node (lf 810742502202318980) (lf 6241787981) (lf 16577650871) (lf 138551887888456)) (node (lf 4228243471) (lf 1540282755446259734) (lf 3326235) (lf 4228243471))) (node (node (lf 9887797121270329483268) (lf 12819325083) (lf 1099008067021586628) (lf 3539287)) (node (lf 85837127663781805736280076) (lf 1459208065542299652) (lf 16040960209) (lf 2064508)) (node (lf 1384489) (lf 6375989319) (lf 8389615677) (lf 1384489)) (node (lf 11215908654132681342992) (lf 1117012018962530504) (lf 3326247) (lf 11215908654132681342992))) (node (node (lf 3422724115) (lf 95509714830349899919622172) (lf 9076843046387410583718) (lf 3228003)) (node (lf 855771900802154638) (lf 56629748359175) (lf 2023669) (lf 136350046027806)) (node (lf 483375) (lf 15101206733) (lf 137455464202430) (lf 483375)) (node (lf 3959873587) (lf 68725987057749) (lf 3391797) (lf 3959873587)))) (node (node (node (lf 11074084997) (lf 1396149973036613654) (lf 139103053717661) (lf 3293509)) (node (lf 30238650327059) (lf 34638576148511) (lf 15638012073) (lf 3506553)) (node (lf 1008911880453079196) (lf 8560262142083443769540) (lf 16980549813) (lf 126456051843126)) (node (lf 11611185293) (lf 121510599237829) (lf 3244301) (lf 11611185293))) (node (node (lf 13355901063) (lf 1116998272919437480) (lf 12986944728738600452128) (lf 3342667)) (node (lf 10404369013426501148690) (lf 1581121) (lf 1957999) (lf 1277980)) (node (lf 56628003282983) (lf 14027432133) (lf 2056315) (lf 126458199326806)) (node (lf 12819243183) (lf 123709622509781) (lf 3178785) (lf 12819243183))) (node (node (lf 43433863667727) (lf 35738222026781) (lf 1099008066618687652) (lf 3342685)) (node (lf 8117414157133615890572) (lf 14295834821) (lf 130857723297968) (lf 105563585773596)) (node (lf 10920940892388331929636) (lf 14027448519) (lf 139105067049149) (lf 10920940892388331929636)) (node (lf 11879702673) (lf 6376087635) (lf 3195179) (lf 11879702673))) (node (node (lf 1220629) (lf 139100906021021) (lf 66527500755017) (lf 3408231)) (node (lf 35736342749201) (lf 118211393167559) (lf 2007219) (lf 109962437656616)) (node (lf 1532079) (lf 15101206673) (lf 8120967233) (lf 1532079)) (node (lf 29140480991253) (lf 51132995575837) (lf 3408183) (lf 29140480991253))))) (node (node (node (node (lf 155655) (lf 1387141674136010772) (lf 123709890977949) (lf 3244349)) (node (lf 46732801122309) (lf 139100905971885) (lf 16712016103) (lf 3178861)) (node (lf 53330676293661) (lf 1646665) (lf 2056419) (lf 105565196386356)) (node (lf 3288702989) (lf 14698586323) (lf 3227907) (lf 3288702989))) (node (node (lf 13221666949) (lf 12953510069) (lf 9298154428528259072156) (lf 3260743)) (node (lf 47832447049751) (lf 11732417495893667069982) (lf 1941613) (lf 3309947)) (node (lf 1315079681447600132) (lf 745549) (lf 16712130791) (lf 123158187999296)) (node (lf 1433647) (lf 9003002017000365523092) (lf 3490067) (lf 1433647))) (node (node (lf 40134926016521) (lf 4094124083) (lf 123709823778976) (lf 3424597)) (node (lf 120409073901723) (lf 106115691323553) (lf 16040911055) (lf 1572928)) (node (lf 56628540137479) (lf 13758931085) (lf 2072827) (lf 136354877866086)) (node (lf 1450033) (lf 136903762043081) (lf 3195173) (lf 1450033))) (node (node (lf 82209907429036952849072140) (lf 35738221977629) (lf 13208364209916567371814) (lf 3375457)) (node (lf 34636696870935) (lf 14295801989) (lf 1007715) (lf 98966650126366)) (node (lf 11879653543) (lf 53331750363153) (lf 1139548160517701820) (lf 11879653543)) (node (lf 12953460905) (lf 1126020867820241050) (lf 3522861) (lf 12953460905)))) (node (node (node (lf 9798992004) (lf 1499191) (lf 123709890928845) (lf 3350935)) (node (lf 117110136283283) (lf 9298010295745849426076) (lf 15638257833) (lf 3342703)) (node (lf 106113677910173) (lf 12101532526851584983048) (lf 1859763) (lf 136351522422836)) (node (lf 7315234853) (lf 14698569875) (lf 3326211) (lf 7315234853))) (node (node (lf 4764803079) (lf 16711688375) (lf 53332690001951) (lf 3457353)) (node (lf 118209782145171) (lf 12953575583) (lf 1941677) (lf 3441021)) (node (lf 12148121765) (lf 1794255) (lf 2023639) (lf 123158724870216)) (node (lf 7449485359) (lf 1540282755446358086) (lf 3277079) (lf 7449485359))) (node (node (lf 756683911430455428) (lf 8254873627) (lf 23757373539) (lf 3408215)) (node (lf 51129505521685) (lf 1613893) (lf 16040714415) (lf 1835104)) (node (lf 127005875314855) (lf 5436465223) (lf 2056379) (lf 127005875314855)) (node (lf 26941055115281) (lf 136904298930377) (lf 3211559) (lf 26941055115281))) (node (node (lf 7674566190327676371080) (lf 68723570810925) (lf 131407143297191) (lf 3539297)) (node (lf 86440483642843358226989070) (lf 56630151028807) (lf 811059) (lf 116558836432926)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 16779231422) (lf 8560081976655523119240)) (node (lf 3691421747) (lf 51133398294557) (lf 3211569) (lf 3691421747)))) (node (node (node (lf 4630683653) (lf 1396149973036711974) (lf 139103322218653) (lf 3178821)) (node (lf 810733704834072708) (lf 35738356211759) (lf 1908905) (lf 3375481)) (node (lf 106113677893777) (lf 114912455614601) (lf 16712114389) (lf 116560447045686)) (node (lf 12685025453) (lf 1531274456545771540) (lf 3383707) (lf 12685025453))) (node (node (lf 4765048839) (lf 16711590057) (lf 1843297) (lf 3244363)) (node (lf 32437673631771) (lf 12819292319) (lf 16980484301) (lf 1179664)) (node (lf 1368103) (lf 6241755205) (lf 2039929) (lf 117661971955796)) (node (lf 7449600047) (lf 1108004270019068102) (lf 3490077) (lf 7449600047))) (node (node (lf 9887797121271134789636) (lf 9224227824150620029082) (lf 1099008067021586596) (lf 3178845)) (node (lf 85837127663781805736230924) (lf 117111747322053) (lf 16040960177) (lf 86871887822876)) (node (lf 26940786663461) (lf 5302181903) (lf 68727731888189) (lf 26940786663461)) (node (lf 106114751783081) (lf 1794139) (lf 3375401) (lf 106114751783081))) (node (node (lf 82814444134824463330082835) (lf 106115557187741) (lf 9076870068535266164902) (lf 3309923)) (node (lf 1318945) (lf 56630687948871) (lf 2056437) (lf 138549069316126)) (node (lf 163831125229612) (lf 14027432081) (lf 8389599329) (lf 163831125229612)) (node (lf 3691405331) (lf 53332555767837) (lf 3506485) (lf 3691405331)))) (node (node (node (lf 13221568645) (lf 11437260579116744491030) (lf 139103053652125) (lf 3342661)) (node (lf 47830836371475) (lf 34638307647519) (lf 16712016073) (lf 3539321)) (node (lf 1351717) (lf 8560226109437932765320) (lf 2007253) (lf 136351656640566)) (node (lf 15906218149) (lf 9003002018649834406084) (lf 3211535) (lf 15906218149))) (node (node (lf 13356032135) (lf 136351657132200) (lf 123709890961617) (lf 3178833)) (node (lf 102815008792731) (lf 4362575921) (lf 61029808201775) (lf 1294366)) (node (lf 30239321546759) (lf 14832771277) (lf 8389615707) (lf 136353804124246)) (node (lf 12819226791) (lf 119311441764553) (lf 3211553) (lf 12819226791))) (node (node (lf 9961593105863934074886) (lf 33539064504349) (lf 1099008067021340836) (lf 3211615)) (node (lf 1302559) (lf 117111478853765) (lf 1071986469257216176) (lf 109961632350236)) (node (lf 10920940888539839889416) (lf 16040730831) (lf 139104127525053) (lf 10920940888539839889416)) (node (lf 106114751766697) (lf 8255168603) (lf 3244331) (lf 106114751766697))) (node (node (lf 46731190509587) (lf 139101174472885) (lf 66527500754985) (lf 3424615)) (node (lf 53328528793617) (lf 127007486189767) (lf 2056439) (lf 123156577386536)) (node (lf 12483674284) (lf 5839167571) (lf 211114554818624) (lf 12483674284)) (node (lf 33538661720085) (lf 68725718556701) (lf 3473719) (lf 33538661720085))))) (node (node (node (node (lf 141838207991812) (lf 12685058213) (lf 139103053766869) (lf 3326269)) (node (lf 10182836931262867980292) (lf 139100905971869) (lf 15638257865) (lf 3244397)) (node (lf 10625612834976808796176) (lf 44535120453701) (lf 2056403) (lf 109963242962996)) (node (lf 7315267629) (lf 14295916691) (lf 3252619) (lf 7315267629))) (node (node (lf 13221798021) (lf 12282405033) (lf 53332690034775) (lf 3342663)) (node (lf 47832446984199) (lf 12953575611) (lf 200118431744044) (lf 3342715)) (node (lf 11611218085) (lf 745551) (lf 16712130775) (lf 126456722931776)) (node (lf 3288719399) (lf 9003002018649834291348) (lf 3178773) (lf 3288719399))) (node (node (lf 9740205138888510980100) (lf 8254890043) (lf 123709555343520) (lf 3490133)) (node (lf 981886983952621714) (lf 12953559217) (lf 16040911023) (lf 1638472)) (node (lf 10847144907794660253702) (lf 15906611405) (lf 16980599003) (lf 138553901154406)) (node (lf 35737416622121) (lf 123709622493385) (lf 3227941) (lf 35737416622121))) (node (node (lf 82209907429036952849072136) (lf 68723839311925) (lf 13208337187768711561254) (lf 3408225)) (node (lf 34636696838159) (lf 954875284611965060) (lf 1007699) (lf 100066161770526)) (node (lf 97318121808009) (lf 12396644407632502292496) (lf 1139544861982818492) (lf 97318121808009)) (node (lf 12953460881) (lf 1810525) (lf 3440943) (lf 12953460881)))) (node (node (node (lf 1409359877) (lf 34638307680279) (lf 139103322218709) (lf 3408193)) (node (lf 117108525670533) (lf 1564735) (lf 128108608430249) (lf 3482023)) (node (lf 123705863954589) (lf 12101532530700077023240) (lf 9224480056518695862450) (lf 138550545711156)) (node (lf 7315234829) (lf 1744981) (lf 3350935) (lf 7315234829))) (node (node (lf 4764852231) (lf 16711606441) (lf 52232909938719) (lf 3490121)) (node (lf 118209782210711) (lf 12819325111) (lf 16980484301) (lf 3539325)) (node (lf 11611185285) (lf 14631420108) (lf 2023607) (lf 126457259802696)) (node (lf 4228243495) (lf 1540282755446358038) (lf 3244315) (lf 4228243495))) (node (node (lf 900812293645844612) (lf 12819341499) (lf 1892579) (lf 3473751)) (node (lf 51131384569877) (lf 46734412161093) (lf 16040911055) (lf 1884262)) (node (lf 819750800968704134) (lf 6376005711) (lf 2072701) (lf 819750800968704134)) (node (lf 35737416572945) (lf 1008925627905638600) (lf 3227943) (lf 35737416572945))) (node (node (lf 7674638256168252833928) (lf 68723570810909) (lf 9076870068535266394310) (lf 3162467)) (node (lf 86441664369572614550798350) (lf 56630687899719) (lf 679987) (lf 123155906297886)) (node (lf 385069) (lf 123709085556937) (lf 16779165886) (lf 385069)) (node (lf 3959857203) (lf 68725718605853) (lf 3244337) (lf 3959857203)))) (node (node (node (lf 4630814725) (lf 1396149973036711958) (lf 139103053717709) (lf 3227973)) (node (lf 954862087049461892) (lf 35738356211743) (lf 16712016073) (lf 3408249)) (node (lf 123705863938193) (lf 119311039013061) (lf 2072821) (lf 117659958689846)) (node (lf 15906250925) (lf 1531270608053633044) (lf 3178761) (lf 15906250925))) (node (node (lf 13355786375) (lf 16711688361) (lf 6510338141) (lf 3260747)) (node (lf 10404369013426501156891) (lf 12819226783) (lf 16980484269) (lf 105562780467216)) (node (lf 30239724216359) (lf 7315497029) (lf 25233924200) (lf 126458065109076)) (node (lf 91277957943850287122137102) (lf 1108004270019068054) (lf 3522845) (lf 91277957943850287122137102))) (node (node (lf 95118293082253) (lf 1548349) (lf 1062977070576468132) (lf 3244381)) (node (lf 6936696433977169445004) (lf 13758963909) (lf 16040927441) (lf 92369446043676)) (node (lf 22542605918217) (lf 7449862223) (lf 8389369917) (lf 22542605918217)) (node (lf 11879702697) (lf 6376104027) (lf 3522857) (lf 11879702697))) (node (node (lf 10134659219) (lf 139101174472891) (lf 9076870067985174806694) (lf 3342691)) (node (lf 35736342749213) (lf 56630687883271) (lf 2007267) (lf 98967321215016)) (node (lf 1433773) (lf 15101206729) (lf 8389599297) (lf 1433773)) (node (lf 1482805) (lf 68725987057693) (lf 3522869) (lf 1482805)))) (node (node (node (lf 11074117765) (lf 12819292327) (lf 9298167940976811344076) (lf 3162439)) (node (lf 47832446984211) (lf 11732417495893935570990) (lf 16712016041) (lf 3187075)) (node (lf 29140078370853) (lf 8560262138234951729288) (lf 2007221) (lf 138550679928886)) (node (lf 12684992653) (lf 8117540287063797563540) (lf 3244303) (lf 12684992653))) (node (node (lf 1122313) (lf 136352328237224) (lf 123709890961569) (lf 3211601)) (node (lf 120407194837147) (lf 4362477601) (lf 201218077802574) (lf 1376296)) (node (lf 56628540153895) (lf 15906513101) (lf 8389615675) (lf 126458870415456)) (node (lf 16040452263) (lf 136903762043093) (lf 3244321) (lf 16040452263))) (node (node (lf 9961593105864873598982) (lf 68723570860085) (lf 57731273252903) (lf 3277151)) (node (lf 34636831121431) (lf 13490495621) (lf 130857723101360) (lf 126454307012636)) (node (lf 10920940892388331929608) (lf 16040714439) (lf 1139548161054703836) (lf 10920940892388331929608)) (node (lf 11879686313) (lf 8255135771) (lf 3309867) (lf 11879686313))) (node (node (lf 46732801122323) (lf 106115557073053) (lf 57731273269289) (lf 3457383)) (node (lf 53330676293663) (lf 113812943986823) (lf 2023651) (lf 126455112319016)) (node (lf 1417261) (lf 6107603027) (lf 3162371) (lf 1417261)) (node (lf 1387141674136125476) (lf 105181121531399715726917660) (lf 3506487) (lf 1387141674136125476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb23a5c2ef0759 0xeba3a6c2f50856 0xaac0be474f86fa 0x13d42b242a7854e) (w 0x1ac432542ab8ace 0x17e22b3c6290acb 0x1aac35445f98d62 0x15ac0df82228d53)) (q (w 0x9ec144817d0566 0x13dc22e47518556 0x141c2b4445788ae 0x12a42af445d8a02) (w 0x1d4e27783ae89ef 0xe7e1d384f9073d 0xe9e05281ed042d 0x1d5628c85450abd))) (q (q (w 0xeda3abc37d0729 0x5a410547598a5a 0xdf405283b08eb7 0x24c16e83a28ebb) (w 0x6f410f81508127 0x1d7e254870e85bb 0x1b4436383cb0d91 0x1b1c1e686cc8ec3)) (q (w 0x15142b147638da2 0x192c35886408ecb 0x1cac25487548c97 0x146c3b247238e46) (w 0x13c23b4c27d0ecf 0x5f2278c5950d22 0xe0c3ac4595856e 0x1dae156856c8d23)))) (q (q (q (w 0x1db633f868f0c9d 0x15aa3b7c5f90be1 0x1aac32147718986 0x1dd611586c48ee7) (w 0x19a23bbc6c30d7e 0x93405d46698cd6 0x8dc36843df87be 0x19123bcc6bf0d8a)) (q (w 0x8c436246458d32 0xb541ce477b8d7e 0x1df62a2856085ab 0x5f22d5c5ab0151) (w 0x6c410a41dd83ba 0x7b4101477f8366 0x1e0e25482aa8f03 0x18e22c8c5910b69))) (q (q (w 0x5d419485df0cc2 0x1e16265817c8b6b 0x136a3c3c2770502 0x9f42b147898996) (w 0x163c2f0478b8a36 0x146c2b145e182ea 0x1aac2f9478d850e 0x107425782aa8be7)) (q (w 0x191c33585f48f1f 0xabe157817c8f23 0x1b4a323c66b0c8d 0x1dcc34b479387e6) (w 0x19e635886788f2b 0xe5a358c4a909b1 0x177c0ba479789de 0x1e6620a878c8bbf))))) (q (q (q (q (w 0x13ee3a884fb0abd 0x3061c680c107c9 0x15b21c6c1df09c5 0xfdc06a475189ea) (w 0x1e6e16d83a287ef 0x114a3cec5250a71 0x1b0a19fc33b067e 0xb6c22c479f8452)) (q (w 0x1e8e27782008f43 0x15a207fc0ff0d79 0x11435a47a58a8a 0x177434985848f4f) (w 0xa140be47a9800e 0x7b40ff47ab84f2 0x190c355862a8f5b 0x1ebe0f682148c87))) (q (q (w 0x1ec613d828902f9 0x19422c6c58f0b19 0x1ece2ff858f8cd6 0x1ed62c0861505a5) (w 0x11623dbc3290c62 0xe523dcc1ff023a 0x14e23ddc3f50106 0x12ac22947bd8a26)) (q (w 0x1f061be83ac8f7f 0x136c1ad84b3065d 0x5f40b287c389c2 0x152c2a681bd029e) (w 0xf429285690ae2 0x15c20b2c46d08d6 0x65c26c421f843e 0x87c0b2419789c2)))) (q (q (q (w 0x14e20b2c46d0a4a 0xeca10fc515077e 0x15340be446b8f66 0x1f163d9821888db) (w 0x1ab2317c66b0c5d 0x161400346458c8a 0x144c22945858b0e 0x1ab605e80f08b0f)) (q (w 0x18022ebc5930bad 0x52c0be46018b26 0x164e2c985f68297 0x5d22fbc7a902e9) (w 0x13b410a45dd8bba 0x18d631a83288f53 0x1f1e2a580bf07c9 0x18b23e4c62f0615))) (q (q (w 0x190c1cb462d8d1e 0x1f2e25b84548c87 0x16062c0857f000d 0x15fa3e6c5650be1) (w 0xec22bfc0070f6a 0xa5c10d47b58f8a 0x1f462a2856a8f9f 0x11623e9c1ed0431)) (q (w 0xb941cf47d585ca 0x1f6616d83208faf 0x15ca3edc2db0739 0x1f762a685738562) (w 0xec23efc26f0db5 0x80210ec21d0f66 0x13ac231476f8ede 0xff43ab47e18762)))))) (q (q (q (q (q (w 0x1f961fe83948fc7 0x14cc3f3c2a90ad9 0x1d3c32583948fd3 0x9d413f817c8c97) (w 0x1fae275846684eb 0x119a3f6c5670619 0x1944276866b0d02 0x156210ec3b1043a)) (q (w 0x1a3c33f46458c8a 0x19fe1b684468ca3 0xec2347c4050885 0x1e541ca47eb8fd6) (w 0x120423e872e8f2b 0x1fbe25485608e5f 0x11de22784c308ed 0x163400347f18a56))) (q (q (w 0x1fce02283108b1b 0x11a23fac2ef0439 0xacc15747f785de 0x190e321830c855f) (w 0x15aa308c6130c21 0x1a6433e47f988da 0xa0413b817c8cfb 0x1a6604187e484ef)) (q (w 0x16e2325c37d0c95 0x132c23645b98c26 0x15b23f2c5710ada 0x13a429d8217051e) (w 0x1f742ca87e48ff7 0x1c7a3eec52b0986 0x116a3fec6f5014a 0x20062af87ff8a0a)))) (q (q (q (w 0x11b40be82b10ad9 0x15bc27e85709007 0x1bc4052871a8adf 0x87e293821e8ae3) (w 0x1f2a3d0c51d0f41 0x14743ea47cb8a2e 0x1f3e05287ce8fab 0x13ea400c5171001)) (q (w 0x162c00344fb8a8a 0x160e2c180068b17 0x1d2003c589000d 0x17640ba40758b4a) (w 0x5d62ed81748b13 0x6422d2c5e30321 0x179c0db41918bca 0x6de2f481b68bb3))) (q (q (w 0xca22edc6310651 0x18dc19445e38c66 0x179e31c83288bcb 0x1132194c63b0651) (w 0x19dc22645e98ce6 0x18ce338844c8c63 0x113231bc6750899 0x1a8c2a1444d8cde)) (q (w 0x18ee35385428c73 0x16922a1c6a50a85 0x19ac03a45a58d56 0x16de30985b680eb) (w 0x6422d1c6130b45 0x184c0db41918c26 0x184e34f861e836f 0x176a2c4c69f0b11))))) (q (q (q (q (w 0x1a7c22645db8d3e 0x171635085c4889b 0x5d22c1c6a10b05 0x1a842f141758d42) (w 0x187e35086328bc7 0x171a2d4c6930b51 0x1a4c2e745c78d26 0x185e34986168b9f)) (q (w 0x17a2311c6930c45 0x1a2c30c45e98d26 0x189634586248c33 0x1792003c68b000d) (w 0x198430d45e58d16 0x162e330858a8c37 0x182a2f3c6610bcd 0x18342e5460b8c1a))) (q (q (w 0x16ce30685b28b97 0x181a2e9c60d0ba5 0x18342e046078c1a 0x13ee29784fa8b83) (w 0x183613282670dc5 0x18ce0f881ef0bed 0x198610282010242 0x19ae1bb84930fb1)) (q (w 0x19be14b80a5042d 0x11ce0a6853108e5 0x138c2a481df0515 0x145c25482ab0abe) (w 0xdcc26c4671892a 0x6842b146738956 0x1c1c177870a8ceb 0x123426184da8cef)))) (q (q (q (w 0x15b40e082b88d17 0x179a349c5450f4a 0xe9a34fc431085e 0x1a8614b81ed0ede) (w 0x17cc3b987970401 0x4ec0a085f68d47 0x1a9e2a2856c8d4b 0xa92355c1f5042d)) (q (w 0x1b9a150c2a102e6 0x119a152c2a9055a 0x101c19746e3827e 0x15143be8563068e) (w 0xb5620b82d48edf 0xb2a3cbc13d0431 0x148404947d9855a 0x2016258877c8127))) (q (q (w 0x17aa403c10d0fb1 0x1a9a2f5c1d30b12 0x6fc3d54809856a 0x202e2768466837f) (w 0x20360d481a70435 0x137a088c1110fb1 0x9f4105480f8986 0x204e14782149023)) (q (w 0x138240ac24b0545 0x14242b148178986 0x15ba40cc51b0416 0x4c0ae481b8986) (w 0x15ec2ba872a903b 0x208626487a4903f 0xa1628d82851009 0xb2a411c1350445))))))) (q (q (q (q (q (q (w 0xab408687e503c2 0x71c0e585de904b 0xa14157856c838f 0xdfc1c948278a8a) (w 0x1074205832e9053 0x20ae15387e4883b 0x7840ec82a70ff1 0x20b61b1843a8ff3)) (q (w 0x20be1b58371065d 0x1582418c5490ac1 0x20ce0be87ab0962 0x1f92341c6010d05) (w 0xefc1d04835856e 0x7640be48378706 0x2341d141d983c2 0x11b42b9817c811b))) (q (q (w 0x1d520edc1e303b6 0x15aa0f1c4af082e 0x13822b9c4cb056e 0x148c29c41db83b6) (w 0x20ee26084629073 0x85241ec15102d9 0x118a41fc2950286 0x11c21a6c351069a)) (q (w 0x148c0b2c46f02ca 0x210e29787d09083 0x1562422c51709ed 0x130c3fc44e789ce) (w 0x12ac27147f98a56 0x212625b82aa908f 0x146c13e84a90ef9 0x2136052874e9097)))) (q (q (q (w 0x1bee37d847b0dfd 0x1bfe27984ff08b1 0x213e256812d08a9 0x11521d2c4510749) (w 0x113c2c34451889e 0xd8c26f4851890a 0x215617783b290a7 0x1494242844f02c9)) (q (w 0x14963b6846682cb 0x1a9a42bc3830739 0xf1c3ed48598a46 0x159433c87e08fb7) (w 0x216e1bb84e28fc3 0x111a42ec3690881 0xf6c1ca485f86ee 0x17e434a43db87ae))) (q (q (w 0x143e227850e90c3 0xe82431c1ed0401 0x1454432c39d004a 0x125e24b853890cf) (w 0x1eec434c7910401 0x132c2b7486b8106 0x15bc0e180f290db 0x159434a853681e7)) (q (w 0x21c61bd844490df 0x11ba3b8c52b0ee1 0x14ac439c4cf05fa 0x14ac261856890eb) (w 0x21e62a2884490ef 0x1fba43dc4c90add 0x20c10047ef8a2e 0x21fe0ce813290fb))))) (q (q (q (q (w 0x1582440c2830555 0x12dc28b85450502 0x22162a287989107 0x13de207851909ed) (w 0x148c443c5450ae5 0x149c1df83b69113 0x2236291856c9117 0xe9a447c49d1071)) (q (w 0x144c41c48918c02 0x111244ac49d1127 0xec1db48978232 0xe0c1df8899876a) (w 0x149c3de489b8a4e 0x227e3c782e6913b 0x1e6a0b2c4c302c9 0x146416a479b8a3a))) (q (q (w 0xc8216ac383077a 0x120429b48a186d6 0x229620a88789147 0xe8227bc54509ed) (w 0x12a441848a7870e 0x22a626184d89063 0x1fba455c1bb09bd 0x21a41cb48ad8a8a)) (q (w 0x22c62a583e4915f 0x15ba3e6c7cd0401 0x2264006435d86ba 0x22d616d831a9167) (w 0x22761e2849d1139 0x148c3dec4910f79 0x22e61f38878916f 0x1fba45dc2870f05)))) (q (q (q (w 0x138245ec545050e 0x124c45a48bf86d6 0x136a45ac2fb06d6 0xc041da48c1899a) (w 0xd761ae84de9187 0xeda42bc2db10ad 0x142c22948c58712 0x23262a287e8918f)) (q (w 0x142c22c887f08a5 0x1d4c10c48cb89f2 0xa4403885f68ea7 0x17de10a883f0432) (w 0xc0a0eac1d503b9 0xc6c190835f006e 0x2336295846e83bb 0x130c23ac52b08e9))) (q (q (w 0x23460138132919f 0x141422a85870332 0x234e25487830abe 0x11ca46ac2870db5) (w 0x44c3ec4473889e 0x1fc042858c8fb3 0xda41b7832e91af 0x210e157884286df)) (q (w 0x157c0d0824f02f9 0x18cc10041a18ac6 0x215e28e88568c67 0x48a239c48908e5) (w 0x162c2e380a70f2e 0xec2244c5df0bba 0x18042b28219006a 0x1e5e053869d0d2a)))))) (q (q (q (q (q (w 0x23662ff858f0e9d 0x209a46dc3a7014a 0x12bc3be48278a5e 0x237e1bd844691bb) (w 0x1e6a3e5c12d0f95 0x1f42470c383077a 0x15ba471c4c30a56 0xd0c17348e58976)) (q (w 0x22fe26488be91cf 0xe52474c2570f05 0x124410f48eb8f22 0x23b601382e6843f) (w 0x20da477c4c30601 0xe0c44545158a2a 0x215e1de8856906f 0x442335c3c70cd5))) (q (q (w 0x14743ed411183ce 0x20c628b88308fb7 0x2172445c3bd1169 0x14643b7485d8782) (w 0x22d628988d28edf 0x22d2419c51b1065 0xfc419448b58922 0x141c1d248d387d2)) (q (w 0x106c2b182ab1032 0x1bea048c091050e 0x1e9c36342878e5e 0xe543c88204874b) (w 0x157c2b083e704ae 0x1bee44388028837 0x13623d3c4c51081 0xd0c1554819862e)))) (q (q (q (w 0x17e42b287528687 0x11541a088ec8ea7 0x11141bb83d291e3 0x14bc40448f38886) (w 0x90c12282149013 0x1ea63d48464848b 0x10ca47ac1ad0352 0x23e62f188f78cba)) (q (w 0xee247dc2ef0761 0xe4a1c4c52d0712 0x86247ec32907d6 0x21a0fac09f03ea) (w 0xc3a47fc5810b4e 0x1f0617587c1069e 0xd9a480c1810249 0x1d4c34a4903839a))) (q (q (w 0x21be437874e920b 0x241e04f80a711fd 0x1112484c52d0771 0xbe2485c3730826) (w 0xd8c271490d8c4e 0x174077490f838a 0x6740c984dc80bb 0x244e2c085969223)) (q (w 0x48e091858b0b91 0xc2a48ac58d0651 0x454165491785d6 0x86427684649233) (w 0x1a7434a86010cf2 0x218643085369237 0xab436183a70d79 0xeda48ec28f0552))))) (q (q (q (q (w 0xede1c58533015a 0xd0a48fc4a909c5 0x151c21043438682 0x1f42155c5610556) (w 0x4c09147878f0e 0x23ba490c1ff0402 0x4bc22b48ef86b6 0xbc446b86309247)) (q (w 0x160c2d5492585de 0x5dc0bd828a8b57 0x249e03888fe82f7 0x24a621584270c69) (w 0x245243ec26510f9 0x20403e892b859e 0xbac1be87e30726 0x143412a492d85e2))) (q (q (w 0x120c23842558a0a 0x18d431182f88a1b 0x24be2f486348c47 0x1eba498c0a50439) (w 0xb9c22b4933827e 0x24de09f815e926b 0x114a486c58d1219 0x2192468c45511a2)) (q (w 0x219620785190706 0x24e60f781f10d49 0x11a49dc12102c1 0x29c3f549139226) (w 0x202c10a47eb85ee 0x24f630086791017 0xc0249fc6a502b5 0x4740ff4941807a)))) (q (q (q (w 0x251608e82049287 0x1a124a3c3eb1051 0x1a9423346858b12 0x2de12480b69293) (w 0x1f5a440c4151101 0x1394232408f811e 0x252e0a287ea8faf 0x7fc0ad81eb1045)) (q (w 0x7fa411c5930bae 0x1eea0aac7af02aa 0x164c3b9887d09de 0x253e0428584929b) (w 0xbe4016803502bd 0xeb4019892692a3 0x1a542b2837d10de 0xd4c1d849538a6e))) (q (q (w 0x255e2bf839292ab 0xca416983d71051 0xb4c47e48298c3a 0xf6427848fd8c3a) (w 0x179432c83fe92b3 0xc741bb83d08bcb 0x14ac3d243d1863e 0xc9c1ff495b8986)) (q (w 0x235613e88d492bb 0x257e38888090dd1 0x3c422280bf06dd 0x69c0a440bf8226) (w 0xcba1b7c15d02c2 0x242c19749618826 0x43c15a856f0992 0x1c4439286db0dd2)))))))) (q (q (q (q (q (q (q (w 0xd40ae472587aa 0x259615688e292c7 0x1b6248fc493123d 0x5bc0a448bd917a) (w 0xdbc480812502be 0x1b6c45d872a92cf 0x25a62a184f09177 0x259a4b5c3f90651)) (q (w 0x160c2c585cd0b92 0x24dc480815c92db 0x162c48685c9027e 0xf4624983d092df) (w 0x25c60ae890102bd 0x25ce00883090afd 0x25d61a9858311ed 0x1c3a4bbc4a91001))) (q (q (w 0x25e638186e51012 0x2096412827f0fc9 0x151c1e98369065d 0x158c2228443096a) (w 0x105444082830a2e 0x118c1b743698232 0x16d40ba83570b9a 0x12d60ae8161034e)) (q (w 0x1b3435d88850da5 0x202435e48818d82 0x27c04e88858d86 0x1c4c40486ea92f7) (w 0x1af415680be8dd7 0x1aec11286c3109a 0x25f636386c10d9a 0xf9c4bfc8790da5)))) (q (q (q (w 0xe544c1c5771303 0xdf429b86970ee6 0x261e1e98442930b 0x2fe1568113017e) (w 0x21343f186bd0d76 0x8943b486c30da6 0x1b0436689850d8a 0x2641d4838f0a6a)) (q (w 0xf9c34a856510de 0x14dc34b8773072a 0x21e4387484d86fa 0x261624388ce8e1f) (w 0x262616882eb1229 0x262e17a813b0b69 0x1c124c6c24709e1 0x26143a348bb9176))) (q (q (w 0x15ec45d49858e66 0x22ee1fa83f307ce 0x212e360884b0da5 0xe5442683f31176) (w 0xdf429b86970ee6 0xfb41fd8914909b 0x3c40e48bb8102 0x3c0098160903b)) (q (w 0x45e08b8870931f 0x21c636686bb0d6a 0x254c4c78991839e 0x14dc34e85d707ce) (w 0x22ec17a86309327 0xa44107854309e2 0x33c066837d0582 0x162c2c683fd07da))))) (q (q (q (q (w 0x33601980710102 0x1b144c983fd1301 0xb3c19440cf909a 0x150e11286c2841f) (w 0x8124c9c1c90bb9 0x8124cac11f04c6 0x5824cbc11f0306 0x23a41004187830e)) (q (w 0x266649284f091d3 0x19da4b6c01512d9 0x116c22b844f0926 0xc24177836e9337) (w 0x267e0328912933b 0xdba4d0c3ed04e5 0x5742ee898b0b9e 0x1d343a587b68b9f))) (q (q (w 0x25de16689769317 0x268e261844f1199 0xfac4bb87470906 0x4742bf82ef1312) (w 0x25de174833507ce 0x17344bb899d0afd 0xcd434e85d70b06 0x1a5c3b98395072e)) (q (w 0x1a542b283ad0066 0x25de437837d0a6e 0x95c2ab87830da5 0x26961f381f10402) (w 0x16242e786031341 0x155c4cb81a7057a 0x8140ae816103de 0x25dc09080110406)))) (q (q (q (w 0xeb44d28033066a 0xe541cb86950aca 0x164c1be86970ee6 0x21bc29b869d0bae) (w 0x186417582d28aaf 0xffc32a86590bb6 0xbbc4974589866a 0xbd4226460385d6)) (q (w 0x180c16987b70c2a 0xcd42c4855509e2 0x180c2f389688c33 0x155c426465985d6) (w 0x244c07d82c08aaf 0x71c2ee815f0532 0x3ee352858b0b0a 0x15f2497c7f10e8d))) (q (q (w 0xdf449284f10aa2 0x18da4b4c1fb0d66 0x154447e84f105ea 0x88a2a8c37d07f2) (w 0xa0c38849778a5e 0x15442be49a18db2 0x1a540fd89690aa3 0x162c29b86970ee6)) (q (w 0x235c359808500fe 0xfe41f58634934b 0x1614175857d134f 0x1fc04288d70d66) (w 0x25de15789769353 0x14bc41182a90d89 0x264e0e689929047 0x208c09a87f10e35)))))) (q (q (q (q (q (w 0xdbc489899302b6 0x15f41fc88fd05ea 0x1dcc1be81ef03f2 0x1acc2c282e90d2e) (w 0x2142c185cd11ae 0x175c4d289a900fe 0x26a42a885370d3a 0x14dc34b87730d2a)) (q (w 0x1acc042807f0b16 0xcc04c898311ae 0x1d1c29784768fe3 0x1b7a23bc5770e3e) (w 0x1fbc22d844f0f62 0xb3438fc5170952 0x57c0d2813508ee 0x14ec2a081c70bba))) (q (q (w 0x2494167863509e2 0xdf417582ef0612 0x1a742eb86950106 0x47c08e82e90a6e) (w 0x105436e447783f6 0x124c22b472d8e5a 0x21e439688238952 0x20c23b86d3023a)) (q (w 0x21403f858b0b0a 0x1fc41c982cd0066 0xdf429b86970ee6 0x169407d44778aee) (w 0x162c0f781f9038e 0x98c12c893e81f7 0x243407d81ff057a 0x15fc19183370672)))) (q (q (q (w 0x175c3088477133a 0x17342d5869d0b26 0x1fc04280330b06 0x1a5c3b987f10726) (w 0x15941d6837d0a6e 0xdf429b886f0d2a 0x13c429e857c81f7 0xbac49282cf0c6a)) (q (w 0xf4223bc1fb06fa 0xba41d4838f0a6a 0xb3434a8565075a 0xdf434b87730726) (w 0x6b40af86c7007e 0x13942ee86a508ca 0x175c2be85590a7e 0x161433c86a90d3a))) (q (q (w 0x15fc191890d066e 0xcc34b87730726 0x1a542b283ad10de 0x11dc0d6c37d0a6e) (w 0x1fc2c2811f03fa 0xcc46b86b3010a 0x15941d687f10726 0x1a5c3b9886f0d2a)) (q (w 0xf4607d837d0a6e 0x24340d6825f0d49 0x1dcc1c9857f0646 0xeb443780330d2e) (w 0xdf429b86950aca 0x9b40c845a58afa 0xce419b815b0b4a 0x160c2e6899d0afe))))) (q (q (q (q (w 0xeb4019869d0bae 0xe4c43786950aca 0xdf429b86970ee6 0x264c48941918afa) (w 0x6b42d2825f02ba 0x160c2e6899d0b0a 0xcc34b87730726 0x1a542b283ad10de)) (q (w 0x14dc34e85d706fa 0x1720d6c1910afa 0x73405c829f0216 0x6440d6817102de) (w 0x167c30485ab0b72 0xc8c2c285bf0b5e 0x17344ce857f064a 0xcc34e85d70b06))) (q (q (w 0x21bc34a8565075a 0x14dc34b87730726 0x235c35983d106fa 0x1fc403f80850066) (w 0x21bc34a8565075a 0x20c07d837d0a6e 0x69c489815c80bb 0x3ee2c285dd1326)) (q (w 0x155a0c8c91306dd 0x394069405d80ba 0x2404134818b0582 0x1a920d6c0f7024a) (w 0x39c160826904b6 0x5840ad891300ca 0x2d406940e781ee 0x243407382bd038e)))) (q (q (q (w 0x15fc19183310672 0x17342e481ad133a 0x16ac2c1858b01ee 0x33c1c98015124e) (w 0x155c03882bb00ba 0x168c2db85d70c22 0xcc34b87730d3a 0x14dc34a8565075a)) (q (w 0x1772073c86f06fa 0x1b0207bc2930532 0x1b1436181ad844a 0xbbc184896c839b) (w 0x1634359857c84b7 0x14fc130855884d3 0x39c02e81cc84c3 0x39e191895c80bb))) (q (q (w 0x6be0d781b101dd 0x56c0d581a901dd 0x6ae2dc85d7035e 0x56a0d7c99f02bd) (w 0x522149c6a501f6 0xbac17783290ba6 0x262431b8958853f 0x7b41ca8397066a)) (q (w 0xc421e8c2ef06fa 0xccc2abc7af02ae 0xf6431d83ff0522 0x7b41be892509e2) (w 0x17722cfc3910cb6 0x9642d2c15b026e 0x7b40ff82bd04c6 0x4dc3bf81b68ba7))))))) (q (q (q (q (q (q (w 0x150424481c7052a 0xe4c27882cf1312 0x12fc1e8859f124a 0x1dcc30082eb05de) (w 0x1a5434d862f0d2e 0x1634346858b06fa 0x14dc34e859310fa 0x15fa25fc11f03da)) (q (w 0x167e1ca8397066a 0x255a2fbc13f0bed 0x2434304c32301ce 0x47c25f859f0bee) (w 0x18042bb887d0ba6 0x1dcc34e85930bae 0xdf429b81ed0d2e 0x12fe2c6865b0b0a))) (q (q (w 0xf642e9c2470c75 0x25a40ff89990eff 0x7b434e8593134e 0xbac1be85370d2a) (w 0x60c12385dc8fe3 0x5840ff84f1026e 0xc2423b863702ba 0xbbc1e887f10726)) (q (w 0x1dcc34e85930bae 0x14dc34a81ed0d2e 0x1acc2c5858506fa 0x154223bc4bf0b1a) (w 0x1acc2c5869503da 0x1dcc23b84bf0b1a 0x116a2a8c5370d2e 0x12223f8c5170aba)))) (q (q (q (w 0x139429f8465036a 0x4fc49982690ab2 0x15fc1918337121a 0x47c0fe85510726) (w 0x7b433c86a90c02 0x11dc2cf84bf0d2a 0x14dc34e86970ee6 0x13961be809f014e)) (q (w 0x9b427882930c6d 0x7b4134855304be 0x11dc27281ff0b16 0x175c053809f097e) (w 0x1a540f6869d0b26 0x1e02134c37d0a6e 0x169223bc0850242 0x7fc1318259038e))) (q (q (w 0x55c3d7425983da 0xccc125855684c7 0xe441ec83ff0c76 0x57a1ecc0830cb6) (w 0x122409b87af0352 0xc2416783290a82 0xdf408f83d90726 0x5821ecc2eb03da)) (q (w 0x9cc1c981830612 0xf640ff82470efe 0xf6604181ed06fa 0x269c29e820f0725) (w 0x7b449284f107b2 0x83e175860506fa 0xf662c6865b0c11 0x9a202fc1b300bd))))) (q (q (q (q (w 0x14dc34e859308ee 0x9a629a89868367 0x9a613488790e85 0x113c3d588870de1) (w 0x12a44cd87f109fe 0x24bc25fc5170fde 0x3d413484e585d2 0x15f427882c10a76)) (q (w 0x57c09a82130422 0x22ec1c982cd0612 0x47409289010312 0x1a541be83a9071e) (w 0x1a742eb8611014a 0x1acc29b86970ee6 0xbac18285c90b1a 0x29c04f858b0c6e))) (q (q (w 0x22ec1c940f585de 0x13c2134c1610612 0x14c10880d307be 0xe4c18482cf02ba) (w 0xaf40e782bf019e 0x166c2db80a50576 0x162c31b85850b5e 0xbac07a826905de)) (q (w 0xeb40d9884d12a6 0x175c34b87730aca 0x1a5404f80a70d3a 0xdf402e886f0a6e) (w 0x29c2c686b30afa 0x14e02e886f013e 0x9a402981cb0af9 0x1dcc34e85d701ea)))) (q (q (q (w 0x6cc42689530d2e 0x27c053858d0d66 0x15941d682eb10de 0xdf402e85370d2a) (w 0x13c429e892c80a7 0xe4c18489710422 0x175c31b805307fa 0x254c34b87730d3a)) (q (w 0x162c2e481b3109a 0xbbc43780a7013e 0x14dc34a8565075a 0x15f2029c37d00ba) (w 0xc8c2bf8393019a 0x4940ad813f121a 0x17242c686b306fa 0x3d6053809f0b16))) (q (q (w 0x2ec489810101a5 0x15fc191832512de 0x1a541be80cd0726 0x16dc2eb8611014a) (w 0x14dc34b87730d3a 0x29c04f85850b5e 0x1acc0c4818b0afa 0x5c404f80a70b1a)) (q (w 0x15941d6895301ea 0x175c34b877306fa 0x14dc34a869d0c22 0x18ec27840bb90de) (w 0x8444868637064e 0x5c405d815b027e 0x1a742eb861101ea 0x15941d686970ee6)))))) (q (q (q (q (q (w 0x254c1be85370d2a 0x29c04f858b0b1a 0x73c2be40bb90de 0x6cc15d80ce819b) (w 0x14dc34a8565075a 0x33e02e886f06fa 0x1b1207ac52b0ed5 0xe4c06781019096)) (q (w 0x244c4b783230afe 0x1a742eb80bb019a 0x6cc42686970ee6 0x14dc34a8565075a) (w 0x27c2c686b306fa 0x14c02e886f014e 0x156426087d68177 0x56c092818902de))) (q (q (w 0x98409f89131326 0xc8c19b890d12de 0x2ec1fe83930afe 0x1aa43b9869d0bae) (w 0x21344a986790d2e 0x1a542b283ad0366 0x1a342c2837d0a6e 0x27c2c585c90b1a)) (q (w 0x14c02e886f014e 0x2ee12584f080a7 0x1f6435e40cd842a 0x85412480d2819f) (w 0x18c4c981f3048a 0x24344b7813f1226 0xe442bf83230672 0x20444041898b0a)))) (q (q (q (w 0xeb40d9884d00a6 0x14dc43786950aca 0x17820c5c37d00ba 0x13c431f853f1206) (w 0xfac2f483290bc6 0xc44199818b134e 0x263c34d862f05d6 0x1a5c3b980150726)) (q (w 0x574108813f026e 0x4c34e85d7001e 0xeb40d9884d00a6 0x14dc34a886f0aca) (w 0x2642009c37d00ba 0x25f4362418b87ce 0x20404c80130316 0xf9c34e85d7131e))) (q (q (w 0x213402980150726 0x1a542b283ad0366 0x14dc34b877310de 0x1962009c37d00ba) (w 0x262414f81f102e6 0x2622029c2cf06fa 0xb3c0198053013e 0x17643c872a80a7)) (q (w 0x2060d2871f0da5 0x13c429d85410bba 0x1c449281fb0b0a 0x47c02983e9072a) (w 0xc240af8161023a 0x1a742eb82cd05a2 0xcc34b87730f76 0x15943a5886f075a))))) (q (q (q (q (w 0x14e1be85370d2a 0xe4c1cb88d711a5 0xcc34b877300a6 0x15941d682eb10de) (w 0x14e1be85370d2a 0x7c432c898d0401 0x5ce1be86031312 0xfc446988d7072e)) (q (w 0x62e175837d07d2 0x13c40e9853b0101 0x47408f81fb01fa 0x17b42e6836f0b56) (w 0x264a040c0710b06 0x29427881070a82 0x10ec2de808103da 0xb3c4c485830b0a))) (q (q (w 0x24941668309060e 0xe541c98071010a 0x175c029857b0316 0x1a6c334869d0b26) (w 0xcc34b87730f76 0x15943a5886f075a 0x15d41be85370d2a 0x15fc4b9893a80a7)) (q (w 0x13c44c586368103 0x47c3038273048e 0x804101861d0c36 0x159400181f105a6) (w 0x7bc0d385ce8007 0x11dc4cb820302ba 0x15fc4b980810242 0x175c1c8857b0006)))) (q (q (q (w 0x1dcc3dd869d0b26 0x15941d680330d2e 0x21bc1be85370d2a 0xe1f883e900a6) (w 0x2e40ad81ab0291 0x2062eb81ef03f6 0x18ec126824b01dd 0x10e42dc808109e2)) (q (w 0x17342c285af0b56 0x2612040c0710b06 0x92c3d78135108a 0x7b4278853b0c76) (w 0x1d341aa86370102 0x162c1f382e90c02 0x15941d6803300e2 0x7ec4c981908103))) (q (q (w 0x160c2e6858503de 0x92c21c80ee8293 0x524278863b049a 0x1c42c586370b56) (w 0x1dfc125815481df 0x3bc0f684f10c76 0x1d341aa80810c6e 0x21446b858b11a6)) (q (w 0xfa4001839700e2 0x164c2dc85d70c02 0x1a5c3b987bb0d3a 0x1a542b283ad0066) (w 0x14c437837d0a6e 0x20641187208007 0x208c3f782830db9 0x1b4c0a4c08101df))))))))) (q (q (q (q (q (q (q (q (w 0x4740fd84f10a76 0x244c0af816108c2 0x175c34a85ab01fa 0x1a5c3b987bb0d3a) (w 0x1c4019837d0a6e 0x3ba0aac57b010a 0x15ba077c0810a8a 0x124c22b831d09a6)) (q (w 0xa3c08e80ef0e66 0x4fc499803f02b6 0x175c3008155126e 0xb3417487bb0d3a) (w 0x10ec2bd8323121a 0xcc042857f0662 0x14c34a8565075a 0xe4c437839500e2))) (q (q (w 0x19a41be86970ee6 0x4c00185370d36 0x25dc4d087ee807f 0x5fc0c181ff03d6) (w 0x57409a81a703a6 0x1b4c2a28149023a 0x2642d580fd1226 0x1eec34e85930bae)) (q (w 0xdf429b86970ee6 0x5562bd85850bde 0x124c22c84f30ea1 0x112c08e80ef0e66) (w 0x1304031846502ba 0x24cc47a8107051e 0xfc0aa80a5027e 0xcc4486843b0af6)))) (q (q (q (w 0x15fc34685bf0646 0x21446b82cd0b0a 0xc1ca839300e2 0x19e434e85d70c02) (w 0x1dcc3dd869b0cd2 0x15941d680330d2e 0x21bc1be85370d2a 0x4c2ba801300a6)) (q (w 0xfe2bd80128007 0xfcc01f80030201 0xcc421d403f8026 0x96c2d5857f01f2) (w 0x14e019801500e2 0x18e387878b00b9 0x714425880f0e4d 0xdf4272811d04d2))) (q (q (w 0xbac052803300e2 0x18c2108347067a 0xf5436980c9071e 0x84427889890a76) (w 0xb3c3188971026a 0x15ec21a874b0612 0x162c2e4858d059a 0x254c029803300e2)) (q (w 0x1a542b283ad002a 0xdf434b87730726 0x1a742eb869b0cd2 0x213401f886f0a6e) (w 0x244a064c0130006 0xcc44b7843b0206 0x322077c57f0646 0x254c02980ef0aea))))) (q (q (q (q (w 0xe4c1d680150066 0x175c3b985650cd2 0x1a5c34a869b00e2 0xdf429b886f0d3a) (w 0xfc001884d0026 0x1c2c4b286e48007 0xfe17881728027 0x1dcc1be89810729)) (q (w 0x2002029c5370d2e 0x12a43c18257128a 0x1cb408e88228193 0xca40f782cf03fe) (w 0xb042c6858b038e 0x21407080e90146 0x10c404182cd00fe 0xbc44c440ef885e))) (q (q (w 0x93c3c24107859e 0x66427f87e50f4a 0x145c249882308a6 0x5562a287ef0952) (w 0x3bc0b9c1070761 0x3be03f837d085e 0x12ec26584630e3d 0xd8c22d84df0896)) (q (w 0x57418781c5023a 0x16ac018802902be 0x12a428b85450756 0x17340fd899c8307) (w 0xbc41ee858309e2 0x60c1d88107124a 0x95c0aa872d01de 0x19e42b2837d0fde)))) (q (q (q (w 0xb342a2807f010a 0x5ca077c8790106 0xdf40aa86eb0306 0x10b42138173859a) (w 0xdf445c839301de 0x21404186790aca 0x28c46b40ef80fe 0xb3c08383290762)) (q (w 0x10bc0c1c07f06fa 0x3bc369418b8862 0x1a742c985d70c22 0x18bc34a86970ee6) (w 0xc02985370d36 0x646016896281df 0xca446b80a30762 0x6ae1be8431085e))) (q (q (w 0xec4018802902b9 0x32436941918322 0xe541cb83e7059a 0x14bc4d040c986fa) (w 0x145c25486a70efa 0x1cb20d9c95f054a 0x6cc0c5887902aa 0x6ce36982cd0106)) (q (w 0xdf40d989810725 0xf9c0b983928367 0x109c369837d10f2 0x21403f81b3085a) (w 0x19e42b280c90106 0x5ce1b486ba8193 0x175c00180ef0191 0x1a5c3b9869d0b26)))))) (q (q (q (q (q (w 0x14dc34d862f0d2a 0x3be05183b08193 0xec20b9c1730d99 0x16020d9c4310b56) (w 0x162432a83b1013e 0x1d20e2c33507fe 0x11a431b4075813e 0xca409b84f106ae)) (q (w 0x1634244863907a2 0x1d4003858b0b3e 0x180434d825d0196 0x1e5c34a84770cf2) (w 0xcd40f6820107b6 0x1dcc1be8395072e 0x164c3c0811f0d2e 0xec20e5c5370d3a))) (q (q (w 0x1edc2c2803f013e 0x72c0e2842b1252 0xe541cb83db066a 0x11dc2b286970ee6) (w 0x1e5c34a869d0b26 0xfe1be853703da 0xf641488263061d 0x10cc31d8353069e)) (q (w 0x18c427883dd0cc6 0x19bc12c811f0bee 0x1a5c3b985d70c02 0x20c34a869b0c5e) (w 0x1fc2c2858b11ae 0xdf40f68797007e 0x14dc34e859308ee 0x72e09f890c838b)))) (q (q (q (w 0x62c1d882458432 0x7b41be80a50862 0x6d4260424980fe 0x93609f893308d2) (w 0x20a427889250c6e 0x19e4193832507ba 0x966346837d03da 0x18c4278824b0c75)) (q (w 0x7b433c87af08d2 0x7fc2e984f08497 0x92c09f81570c62 0xd3c1ab83d9061e) (w 0x198c0f6843306a6 0x235c04182590497 0xdf4124807f0b16 0x83c0e5425d8aca))) (q (q (w 0x92c05283b10432 0x20c0f6856506fa 0x39c03f858511ae 0x71412e839307ae) (w 0x1a5c3b985d70c02 0x20c34a869b0c5e 0xc01f88d70cb6 0x1e5c34e859308ee)) (q (w 0x3241be853703da 0x72e1d58244838b 0x1cac3fe80f50e8d 0x91c0ff811d0292) (w 0x18c4278853b0c76 0xec412681ed041a 0xb34167857b0396 0x109c49488d30726))))) (q (q (q (q (w 0x161434681c50856 0xfc041807f11ae 0x1a5c3b986010006 0x164c23b86790aca) (w 0x7b43cb86950d3a 0xfe064837d0a6e 0x158c36f84150e7d 0x15142b684f30a56)) (q (w 0x26240d983288193 0xdf40f8857f0b1a 0x197404e843281eb 0x52619485e30b1a) (w 0xb4c2348157061d 0x1a5433c861d0c62 0x6da0d9c69b0c5e 0x11a20e2c15902ae))) (q (q (w 0xb4c30a844d0276 0x178415081c5061e 0xd5c21881b30c16 0xec40a4834f06b2) (w 0x97c2aa861909e2 0x3d41018201023e 0x1a6434d862f0cf2 0xe541fc857707e6)) (q (w 0x15943b9839707b6 0x1a742c986970d2a 0xd9a07ac37d0a6e 0x4e4187815f0392) (w 0x16d417880410c7e 0x21c209cc7b70bc6 0x57c16986171326 0xec40148031061e)))) (q (q (q (w 0x7bc09c8353069e 0x18da09dc191023e 0xc3c23482d30c36 0xd3c1ab80290062) (w 0x186409c84f10762 0x4ec100825f0aaa 0x19e407a8191023e 0xf9c34c869b0c5e)) (q (w 0xf6c1ca83f907e6 0x1a542b28773072e 0x1a742eb85930d2e 0x12d207ac37d0a6e) (w 0x7bc13681a70b9e 0x8140ae816109da 0x409080110406 0xe5c1ed83f901ea))) (q (q (w 0x1a742c985d7072a 0x1a5c3b986950cf2 0xec207ac37d0a6e 0x6ac2bf85ab133a) (w 0x13a41c88559066e 0x6442c185cd03f2 0x1fc042837d03f6 0x269c2d589548273)) (q (w 0xdf40c885850356 0x4ee1fc807f010a 0x175c0fd81390726 0x1a542b286a90d3a) (w 0xdf429b86970ee6 0xf74278413981ea 0x16ac1d88107124a 0x1fc04285650316))))))) (q (q (q (q (q (q (w 0x130c28641a786fa 0x1b3c0d5c52b089e 0x72e29787e6838b 0x156429d86c50d86) (w 0x1920fdc1fd03f3 0x11c1d881b101c2 0x3ec1b782f902b6 0x97c13685df0526)) (q (w 0x162c21981fb03fe 0x160c2e685810b2e 0xcc419b83390aea 0x69c1698323064a) (w 0x187431386630aee 0x168c2c985d711ae 0x1a5c2b286a90d3a 0x1a5409c807f010a))) (q (q (w 0x3d41c8837d0a6e 0x15b41528724808f 0x129422d84f309ea 0xf7427885590896) (w 0x23da032c37d085e 0x2143db85e30316 0x15b4295871a81f7 0x14ec36282a50396)) (q (w 0xb4c30a844d09e2 0xa4018830f08d2 0xd3c1ab84310762 0x21433c80fb06a6) (w 0x7e207dc37d0aca 0x1aa403280fb066e 0x1dcc34c869b0c5e 0x15dc08e82cd0d2e)))) (q (q (q (w 0x175c2b2819103fa 0x4e41c880470d3a 0x3d41be85370d2a 0xfc2ba8003007e) (w 0x10c405483b0808f 0x1c19485ad06a6 0x1fc042837d11ae 0xbc4020830c80cb)) (q (w 0x6a408580ec8153 0x14fc2da80b90392 0xbc0af85e909e2 0xec4016803505ee) (w 0x17042d985650146 0x178c32e84330652 0x1a742dc85d7134e 0xfcc1be85370d2a))) (q (q (w 0x1b3a017c3f907ae 0x1b14152856f0986 0x10c41d8803108d2 0x15dc017835306ae) (w 0xfe409d811f00ca 0x4e4023839307ae 0x175c00180f500fe 0x1a5433c85650d3a)) (q (w 0x1a5c3b9803f0d32 0x6ca017c37d0a6e 0x27c1a783570b1a 0x186427883b10292) (w 0x8041f983f90aaa 0xe541cb878107b6 0x1a5c3b986990aca 0x1a5434e859308ee))))) (q (q (q (q (w 0xdf429b81ed0f2e 0x11e09f8468806b 0x4dc3d781a9035d 0x7b408f80550912) (w 0x7fa02ac5810b32 0x13c429f80550aaa 0x15dc08480470c62 0xd641ab84310616)) (q (w 0xfe44d38353069e 0x175c30083f30722 0x1a6c31786790b46 0x1a5434b87730d32) (w 0x16042dd858511ae 0x7b43cb803500fe 0x1a742c9847706fa 0x180412c40558a6e))) (q (q (w 0x11dc03f858b0ee6 0xd446b869d0b26 0xdf434a81ed0f2e 0x10ca05cc5370d2e) (w 0x442076c6630aea 0x1b7c2b886b904ea 0x694147856d0a56 0x5640ab8489036e)) (q (w 0x164c30081ff023e 0xd5c1ac81ed041a 0x1ebc0d4815a81eb 0x7f413685df026e) (w 0x13c429d853f01ea 0x11c02286310476 0xd5c16983b1061e 0x3b41918353069e)))) (q (q (q (w 0x1541c982490172 0x1fc46b858b0c3a 0x7dc0018535006a 0x19e42b285d70c02) (w 0xfc34c869b0c5e 0x11dc10686970ee6 0x1e5c34a869d0b26 0xbc1be853703da)) (q (w 0x23ec1848966805f 0x23cc36640358762 0xbc40778432807f 0x42f187b70cba) (w 0xb4c30d85c880ab 0xa4018830f12e2 0x41a9834f0762 0x25c401883b08173))) (q (q (w 0x1edc2e482f10082 0x600080b90bce 0xcba076c4370729 0x100c20880ef9042) (w 0x3ee38480f58e1e 0x2452084c7030a5e 0x42e21784310002 0x1c42e485d10069)) (q (w 0x42c34f80010f6e 0xd62178431002a 0x1c4a088c8271179 0xb3c09cc82702aa) (w 0xb34369837d006a 0x159434e85d70212 0xe4c34d862f0d2a 0x1a5c3b986d31172)))))) (q (q (q (q (q (w 0xec201ac37d0a6e 0x541be85ab04b6 0x1fc427f86fa8213 0x1fbc0848191023a) (w 0x4e441386e7050a 0x1f4166837d0a8a 0x1b4c4bc88790222 0xdf445c8393006a)) (q (w 0x1a5c3b9869d0bae 0x1b4c29b86950aca 0x42603e88ba806b 0xa088c5430d89) (w 0xd6029802f006a 0x10b438188090dc9 0x4e42bd81108273 0xbc00180350da6))) (q (q (w 0x19dc25d8046806b 0xab4295856f0e16 0x1e92088c5450ed6 0x1eac09cc52b09a2) (w 0x52624184528277 0x1c9a0aac09f0d55 0x146c3b487650276 0x5c008815c8277)) (q (w 0x2432008c1f50b1a 0xe4a0acc015020e 0x4fc0ac815f9172 0xa5c3e78155027a) (w 0x1a5c3b9869d0c02 0x1a542b280a50762 0x10bc080837d0a6e 0x62e36980530862)))) (q (q (q (w 0x4f4016c02d12e1 0x4f401683b0834b 0xb62e28583014e 0x14d410682bb0475) (w 0x4fc17c41a7806a 0x18540d280110c26 0xc9441482d30b96 0x58408e84be8353)) (q (w 0x18c427881f3038e 0x54166858d0b16 0xa3c3b841b18a8a 0x6c403e81550dbe) (w 0x18042a2879910f2 0x23ec178869d0bae 0xdf429b86950aca 0xa143ee41b18612))) (q (q (w 0x23ec0d886ef0e7e 0x18041be83ab0352 0x1a5c3b9869d0bae 0x5429b86950aca) (w 0x204c2b741b187ba 0x11c23384bb09da 0x15cc40141b3827e 0x116c27f8693036f)) (q (w 0x82c0bf82790aba 0x71c0ad811d024a 0x13c40f581f30422 0x8340d9863110f2) (w 0x146c15d807b0cf2 0x170c2c5858d059a 0x151400a80710b02 0xbc34e85d70c02))))) (q (q (q (q (w 0x1a542b283b1014e 0xf740d8837d0a6e 0xbe20d8c02f0006 0xec409f88f9059e) (w 0x1894002809f03ea 0x10cc32e865f005a 0xbc001837d0362 0x159434e85d70c02)) (q (w 0x6c600a85370d2a 0x10440e4c403065d 0xd2c43c86cd03f3 0xd40c580530362) (w 0x69e0d38003005e 0x14dc34b877302bd 0x25d20afc1a706fa 0xbdc47d81f50352))) (q (q (w 0x57c36941a7827e 0x6c609a81c482bf 0xc242c085c312e2 0x197421981a905e2) (w 0x7162b2837d005a 0x32429588d50e15 0x1f40aa828f0d4e 0xeac0d38015038a)) (q (w 0x32600a856506fa 0x1b3a009c0130e09 0x19e406481b312b6 0x1b9408887048193) (w 0x69e208832e8223 0x1b3408881f90275 0x6cc038857f060a 0xc8c1a980b90762)))) (q (q (q (w 0x15941be80c90696 0x522038c0150cf2 0x6042f540c9889e 0x7cc2e3880d1326) (w 0x1e5c0c881a512a2 0xb43108159020e 0x1a742eb860106fa 0x44600a86950aca)) (q (w 0x15141c983e700c5 0x175c300837d00e2 0x1a5434b87730d3a 0x62c29b869b0c5e) (w 0x153c01a805302be 0x18e0a98003005e 0x202038c1f309e1 0x8440ad811d1022))) (q (q (w 0x332040c51b03d6 0x20427840cd83e6 0x244c066863b1326 0x16142c6854f12e2) (w 0x582040c5810b86 0x34c081891303a6 0xf7c0b88247024a 0x4dc10884f10c76)) (q (w 0x16c42c6854f0102 0xce42c085c3000e 0x18c419483b1059e 0x180447f858d02b2) (w 0x109c215842d0b6e 0xb3403d800300c6 0x5401685ed0722 0x1a742eb86950aca)))))))) (q (q (q (q (q (q (w 0xbc2a780350a6e 0xec2040c37d02a6 0xdf404080a70222 0x14dc34a8565005e) (w 0x109c215854f006a 0x2060a9800300c6 0x182c066c81509e1 0x34e31086270c3e)) (q (w 0xb3c30180bb0cb1 0xec409b80d305f2 0x27c03981f502aa 0xdf40098081000a) (w 0x159434e8601005e 0x153c01a85370d2a 0x18c213842b085a 0x852009c1530006))) (q (q (w 0x119c26084ed036a 0x6ba040c13f008e 0xeac0c4821b00be 0xce448981030102) (w 0x16dc1948331059e 0x109c215842d0b46 0x1a3447f800300c6 0xdf4016859d0022)) (q (w 0x1fac2c085c312e2 0x7d434a85650cf2 0x5409f802f0c02 0xd429b869d0bae) (w 0x4e00981530a9e 0xd60fa881d010d 0xdf400984370725 0x18c29b86970ee6)))) (q (q (q (w 0x1dcc1be80ed0006 0xc03185370d2e 0x552009c0630af6 0x163409b8073019a) (w 0x4630580150022 0x4c02fc5750da5 0xc4014897080c7 0x64448089510762)) (q (w 0x54c01781cc8053 0xec417881a88063 0xc1be80a70002 0x175c3008153005e) (w 0x159434b87730d3a 0x14dc34d862f0d2a 0x120c1bd81da8003 0x1c9c35b852b0986))) (q (q (w 0x44c46f40818dd2 0x20435e86b507a6 0xe3c1d480818d9a 0x8444b880450a6a) (w 0x14dc34e85d7005e 0x61a05dc153060a 0x177c1388559031a 0xec44b98971026e)) (q (w 0xf7427881f30176 0x15fc31883290b86 0x42c685810b16 0x159434b86a90006) (w 0x14dc34e85d70d2a 0x2ee1be8153005e 0xc143e080450101 0x1f405d80b90afe))))) (q (q (q (q (w 0x14d41be83a9071e 0x18c0a98003005e 0x1a542b2869d0bae 0xc429b869b0c5e) (w 0x156203ec0150722 0xa8c0b88243094e 0x18c42f4860b0d0e 0x4dc47c83dd09e2)) (q (w 0x23fc03981f502aa 0x241c1d883530002 0xbc001837d00fa 0x1a74300806302a6) (w 0x1a542b286970d52 0x541c880310a6e 0x42000c0130da6 0x171430f86250052))) (q (q (w 0x10cc32e865f0cc6 0xc9416780150aca 0xc1be80010646 0x1a540318153005e) (w 0x14dc34e85d70c02 0x14ac36740018062 0x1cc27880118ff6 0x1a7c08586370053)) (q (w 0x18bc34e85d70c02 0xc01780150d36 0x159400080a502a6 0xdf401885370d2a) (w 0x4430f84f0802b 0x1403982f90c42 0x10c434e86010222 0xc00a82cf085e)))) (q (q (q (w 0x159400080a50762 0xdf401885370d2a 0x2202000c153005e 0xf5c47c83fb07f2) (w 0x18c0a9802f0006 0x1a5c3b980010726 0x2072002c37d0a6e 0xbc1fe89070362)) (q (w 0x1dcc1c9869d0bae 0xd4c1d880010d2e 0x15940a98003000a 0xdf401885370d2a) (w 0x1c2002c0130da6 0x240c18840118a7e 0x21a007c00f131e 0x442ef800f0052))) (q (q (w 0xd409e81370c46 0x176c2d485e90c7a 0xff41fc89a70d3e 0x294218818b0762) (w 0x1804031802f000a 0x1a542b2869d0bae 0xe4c1eb869b0c5e 0x14dc34b87730002)) (q (w 0x54c001837d0062 0x1b3408986bc8003 0xbbc0d48432800b 0x197403181b306a6) (w 0xff41c98003005a 0xbc2eb881d11fe 0x159433c87eb02a6 0x409f81f50d2a)))))) (q (q (q (q (q (w 0x1dcc018869d0c02 0x3e1be85370d2e 0x38c0758189035d 0x23ec1d883310672) (w 0xdf4052810b0436 0x18bc2d185b70006 0x175c40e88ff0d36 0x19e43f58153005e)) (q (w 0x4fc0fa86950aca 0x3c29b869d0c02 0x207447f83fd0726 0xc409f81f50fd6) (w 0x40a9802f06fa 0x1dcc34e85d70c02 0x1a5433c85650d2e 0x600986d30a6e))) (q (q (w 0x1aec001c119007d 0x14d41d4838f0d9a 0xf9c3f185750d8a 0x14dc34b8773072a) (w 0x4029800106fa 0x57a007c5770003 0x415d800f103e 0x1b3a000c1530026)) (q (w 0xe5a007c6bd0fba 0x435f40118212 0x1324202832e8027 0x56366803f1216) (w 0x1e5a014c7950a6d 0xd3c185402d83da 0xb446b402f86a6 0xd611880128063)))) (q (q (q (w 0x15bc40384cb04e9 0xa9a029c2ad03ca 0x12542b784db095a 0x1b3408c801503ca) (w 0xe3c36080830d76 0x17c00985350752 0x561be8029006a 0x49c01ac4ad08ad)) (q (w 0x224434e4063892a 0x5600a86c480e3 0x1ce29782af0fc9 0x1af404180530d75) (w 0x10b4009854f1096 0x14e00a837d0052 0xe3c0b980831095 0xea402980290a9e))) (q (q (w 0x1b1400a853506fa 0xa615b886c802b 0xdf401840538f56 0x1f611380128063) (w 0x1b4a040c57b0029 0x2e600a80878aee 0x68205dc461028d 0x1a9c26884cf034e)) (q (w 0x1eaa066c52b0f4a 0x5ac3ad84e10996 0x3362a280cc81a7 0x115a069c51b01a5) (w 0xb34071c4950952 0x14dc34b87730726 0x4c05c837d0252 0x40e17883b081db))))) (q (q (q (q (w 0x15ba079c2b701e5 0x20c3604109856e 0x229436c410b8d76 0xe5438187190106) (w 0x3b429b86970ee6 0x44604080b906fa 0x1d7c27f849508a5 0x3ee28b854f01f6)) (q (w 0x1bda089c0a70205 0xb3405c800101f6 0x14dc34b87730726 0x3ee040837d01da) (w 0x437e88a50dad 0x38c12b8942824b 0x7b404181250fde 0x1514040811101f6))) (q (q (w 0xb3434e85930172 0x1a5c3b983950726 0x2122040c37d0a6e 0x1b3420a82af0f62) (w 0x1a5c3b983950216 0xdf435382b30a6e 0x1ec43c140fb8a5e 0x2042bd80fa8223)) (q (w 0x5600a80b901da 0x52029c0530ecd 0x43bd4081886e 0x15dc36240b98aee) (w 0x2e605c86d281db 0x2e407dc8b90029 0x4962bb86e88173 0x44205cc0b90d81)))) (q (q (w 0x4de2a2856d0566 0x4ee00a83f30d99 0x7c400b80550b09 0x1561cb8201040a) (w 0x51e0eb81df02f9 0x1d20a4c4a102da 0x5c2c28155016e 0x7b40188203072e)) (w 0x180434d837d005a 0x1a5c3b9869d0b26 0x3ec3a140b78b66 0x40c13b0102)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,614086269680433218554688675936),(2,106113677393950),(3,220453289377796),(7,11543560222),(8,841827337375680457645301669894),(9,756671264831758421),(10,4464580492431935070293),(20,1433759),(22,13909236889828251312135),(23,12101532538946816909380),(24,123626574292487310632460309),(26,127556503576740),(31,9150575970139931672672),(35,108202919607636518030991401),(41,139102986346655),(42,2433858864738078936224120250658345565555294021039671386132),(46,120959164973120),(47,16912425057),(49,13154754729),(50,56826423871573004819561890274923945990),(56,13909236878833135034399),(57,1499308),(58,1062178850868946647605405974547),(62,6752323549037683466325),(64,8264686337757771653205),(67,16912425025),(70,73752444949314404689027219),(71,990910679572783237),(72,1139544860438995101),(73,7969952822025367494789),(84,99135754523020228232028167),(91,67964834334550467377599804479878971420),(92,4464580492431599509556),(93,88859700516782703827542022),(95,5030594721222108926400009767985302),(96,1126020867819806867),(100,134156258173124),(102,1139544861647315162),(103,1013416031648350238),(105,626467785250600851654694830217),(113,139101375635620),(115,12839492374438441771036),(118,12885926009),(119,139104731480268),(121,96218006151318),(122,9335160510512504995892),(123,1783461190794838047),(127,86867928686625),(128,8322023476),(129,12617964804669790404615),(131,27204041057644087159070738),(132,15973343391),(133,98966516178965),(136,139102986289309),(137,12617964804669790674951),(139,123709823361169),(145,1623493642813708484612),(146,864777998263328798),(155,1139545960420401309),(156,16980435119),(163,12483698857),(164,7416428880081804624008),(165,1040433780048076967),(170,1396163717401862163),(178,2040039),(186,216057927548972),(189,864795044384989340),(193,56826322452096741604319761990206873621),(203,130857454665901),(208,9335178535359059845294),(213,1892518),(214,12953509940),(219,137455463661727),(223,1139542110049312935),(227,1819489987478298665),(228,1139534415615606988),(229,16778797239),(234,106115355779241),(236,12953534641),(238,591805464962424588981524570308),(241,16980287693),(252,139103322218702),(270,2109625640725028670359478737354774),(271,16711868629),(298,1022421581635739802),(314,106115557081245),(315,139101174472878),(322,16980025517),(323,1035937876733272169),(339,12953575596),(341,626471413061271037147977580700),(343,12819292332),(362,1139528917520589001),(366,126456656355462),(404,224306412503116),(415,1099005867595538637),(417,139101979844796),(422,13208337187768711651407),(430,1071986467579347120),(452,120410953269398),(454,1062977069368320169),(463,990910679573102740),(466,109960826789897),(467,11437373172956055117855),(475,118761685704851),(507,703187724824897537175839735820),(525,5132068673496697549942326563209236),(526,139103053660317),(552,1099008067021627556),(555,129757942939812),(558,1949907),(565,1400671166997774358),(566,16845750444),(569,127006882062505),(570,1071984270166769830),(580,51509349549918676902354817181729046532),(587,1121531563521802441),(627,14020088505352483135548),(632,1860053722890649650),(635,16980386005),(637,9335115471767653818518),(647,9224480056519031406770),(650,1121517267924459668),(658,12654934865557425012774),(690,3383639),(691,2810185),(695,1949886),(697,137455463686303),(704,213856219611140),(705,216055242866692),(706,218254266122244),(707,1121526065158439108),(709,222652312633348),(710,224851335888900),(711,3514711),(712,3514653),(713,3547445),(714,105015844110495),(719,841824919413315696059228405764),(747,3547433),(748,126941269622481847775969294),(750,217707194990636),(751,222105241501740),(754,37480242601799905253621788),(761,3416373),(764,3383607),(768,3547447),(774,1134992872366907445),(790,3481929),(791,3514697),(793,762589200042650530362150666244),(794,217709342736460),(797,1837536825943212090),(801,257517220870620737397615394824),(802,12581242475300793319484),(803,3514709),(805,3468402264857574031380),(808,3481959),(816,762589200042650530363560067078),(820,3514721),(821,123709353959560),(823,11437373174605322534943),(824,76472675594872015193186460),(825,130857454805197),(826,9335178535360200933549),(827,8486403092793753395252),(828,3383655),(830,3449191),(831,123709555335328),(833,2941239),(834,200664764760108),(837,129757875667113),(839,1013430327178428573),(840,118761685950614),(844,12544348966810663952413),(848,26296534923593984560586772),(849,15384967400829514850324),(850,31131979875570177766735876),(851,16980558014),(852,3416445),(854,7010605009111549714582),(856,139104194724048),(881,108202698242201285109932073),(895,135805256892580),(913,990897479459962944),(919,1035937873579024425),(933,12618036868861838114889),(935,1540282755446382614),(937,15237433991081509568534),(938,139104060408021),(939,1531274456680013844),(940,118761685926038),(942,12617964806318856790047),(944,119305065365576),(945,119305065463880),(946,139104597278908),(950,2941271),(951,139102516789436),(953,3416405),(954,12282306624),(955,4295409704),(956,8053588008),(957,12147228712),(958,139104597409980),(960,1387138925356941332),(961,16980345020),(963,1139545958608519357),(964,129757942775983),(966,1139548159443640477),(967,139101979771037),(968,2793781),(969,138544975421525),(973,972894631594893460),(974,1121530463204991192),(975,16711589942),(976,1044959372659728548),(977,1387154318989631508),(978,16980558062),(979,1121523866068074703),(980,886458763938104537795170590758),(981,139100905971886),(982,1387141674270367780),(983,1396149973036736550),(984,139100905914525),(985,2810167),(986,26297162157928486757777430),(988,762644817235097913190701768754),(989,12544222866021097578525),(990,16712122584),(991,1099005867595505860),(993,8781695134059420057773),(994,1544764912113598486),(995,990912328638914717),(996,15827774833589406449732),(997,1139538264241643693),(998,1544767661094092820),(1000,139104731644094),(1001,1396146124611698710),(1002,1044959372659425413),(1005,1013430876733325513),(1007,7084252354570109820981),(1008,124825649627337670324174870),(1010,16510337196),(1012,137453383458999),(1014,12654934849062871531528),(1015,16980590780),(1017,99135754491495030840434705),(1018,2109625640725028683870277619466262),(1019,108202919607636519171989542),(1020,15503728817),(1021,1396251132669911062),(1022,9297978755151536250903),(1023,1130537662727880868),(1024,1139540462862368932),(1025,135251608567967),(1026,139104597016749),(1028,16980041887),(1029,886458763716739087169086742566),(1035,127558852673712),(1036,8781713156155719098565),(1037,1892542),(1039,138551350992993),(1040,16980558031),(1041,139101711401124),(1042,1107991623957209245),(1043,16980041909),(1045,16510361772),(1046,12987449133546267705376),(1047,14631444681),(1048,16980082875),(1049,1139548157161939118),(1050,135251675676831),(1051,136903627808918),(1052,136905574121688),(1053,906280311455140562511805857838),(1054,4706088535477877643381044008779910),(1055,11437445232199360462895),(1056,1121527164670107874),(1057,139104194322604),(1058,16980590812),(1059,127557309145264),(1060,139102986404013),(1063,1099005867595309229),(1064,136905037242564),(1065,130857722839121),(1066,12618036868861838041110),(1067,120960709206217),(1068,16980582590),(1069,1062977070509400240),(1070,1013430876867518665),(1071,123709555286176),(1072,20871848040),(1073,1387141674270367764),(1074,9335065929974877429893),(1075,9187469459386929922181),(1076,1535760461839351828),(1077,29319587441475446460792861),(1078,1556655),(1079,4464580491881843695638),(1081,9076843046387410657481),(1082,1044962122311262409),(1083,2048231),(1084,2072796),(1085,1695934),(1086,11363577191111095369757),(1087,1067452079008948356),(1089,16980123821),(1090,16978984990),(1092,139104932454559),(1093,118211795869897),(1094,16779255998),(1095,136905573990601),(1097,16712007896),(1098,16711876809),(1099,1013430876397641885),(1100,1108004270019068039),(1101,136903627808903),(1102,16711868617),(1103,76472380410940788137238660),(1104,8560262141533687939208),(1105,206716306792489),(1106,16980385949),(1107,9003002018649833898131),(1108,129757943226576),(1109,1071986467646464175),(1110,2072764),(1111,25692699239116721896177684),(1112,120960977617050),(1113,9076770979996205465732),(1114,1139547609687818408),(1115,2040024),(1119,127557242003632),(1120,1062977069301235887),(1121,609136020532996765652872659078),(1122,1108005919353659542),(1123,1099008067021463748),(1124,139102650900663),(1125,8560239617486827618436),(1126,1071984270166999238),(1127,127558852591782),(1128,73753182904654541010337960),(1131,1842018980395655174),(1132,1400671166997897238),(1133,28412966877252667945951263),(1134,139104597156028),(1136,118211795820692),(1137,16980435134),(1138,1556591),(1139,1067469673342738564),(1140,11364333881060644765716),(1141,1391662868097286164),(1142,954875284611965093),(1143,1076475223330054278),(1144,604186074354930022499361554629),(1145,9150598491436738052256),(1148,3542202753600092471326),(1149,12618036865013211799574),(1154,13909268417774421852182),(1156,118211594469526),(1157,123708816752797),(1159,129757941997617),(1160,1071984268623061157),(1163,99135754523024077261185092),(1164,7121298999746992775313),(1165,113945317250806005604073494),(1166,1396222000175439925),(1167,139102181204144),(1168,762589200042668544762002423814),(1169,1062977068563013765),(1173,222854899623056136557652131844),(1176,2109625640725028670359478737354783),(1177,11437445230550093045801),(1178,71335183601388607151308932),(1180,31131795439656287464644612),(1182,1072180899449401205105204060198),(1184,1035941177416278183),(1187,1531292598890307652),(1188,59485062437019034444343754795411193860),(1189,108211478896886720403791879),(1190,130881604994736979389620253),(1191,14647097629632178044934),(1200,1013431426824650909),(1205,15053106165233746616398),(1213,139094059573267),(1215,1802364),(1226,11363487112520941248532),(1233,15571148998),(1235,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2607348,get4 s2607348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2607348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd433188d7072d 0x3ee1eb88f90866 0x39c32d80b70cad 0xdf401683d701f6) (w 0x1c4205bc6970ee6 0x2fe37386d9017e 0x23cc08781190dd1 0xf9c29a83a9071e)) (q (w 0x1b6a073c0150102 0x26405f80e70456 0xe3c34a85650762 0xf9c29a837d0752) (w 0xfe447c83530026 0x20421a801507ae 0x1b4a05fc5770a6e 0x1b0a05fc0bf110a))) (q (q (w 0x11cc36740e78eea 0x28c1d882e905ee 0x4c1eb837d00ca 0x14dc34a85650d86) (w 0x269c133805507f2 0x541eb837d07f2 0x1a742c98431086a 0x1a542b286970ee6)) (q (w 0x4c05f80e70a6e 0x1b4a02ac0b90102 0x1b0c2978055026e 0x15600a83e70d76) (w 0xf9c02a83fd12fd 0x28c0814055802a 0x1aec00186c480cb 0xf9c29a83a9071e)))) (q (q (q (w 0x15dc0408015086a 0x173405d84f08007 0x1fc01885830c76 0xa6c19a8397010a) (w 0x179410c83b1053a 0x2dc21880a5074e 0x541eb80010006 0xdf40168081086a)) (q (w 0x1dcc34e860103da 0x14dc34a85650d2e 0x48a001c0b900aa 0x5c065826b00ea) (w 0x20c3c08201072e 0x1a6c2c987730006 0xb40f6869d0d2e 0xdf405c80550a6e))) (q (q (w 0x1dda001c0150002 0xc62bd80158002 0xb2a02ac5750201 0x15d4369828303ca) (w 0x1aec35e810d0026 0x2474362837d0f76 0x21bc3008773014a 0x15429b869d0d2e)) (q (w 0xc018857b0d8a 0x15625884fa8063 0x137a03ac0170b3d 0x9e43d581470996) (w 0x12bc2af8561067a 0x1b02040c51b0a8a 0x1b0a000c0010ef6 0xc7203ec6c100fa))))) (q (q (q (q (w 0x1b1c1b684a101a6 0x100c1778503065e 0xa14029800f036e 0x151417486bd0102) (w 0xe541c9807b059a 0x15dc369805307ce 0x1dcc2b286bd075a 0x21bc34b8695014a)) (q (w 0x1f436686c10a6e 0xc4001837d0026 0x128427040018002 0x41c008400f86ee) (w 0x461f6837d05d6 0x80a03ec0310d99 0xb2a03ac39700ea 0x20613a80bd03aa))) (q (q (w 0x42c03a80110729 0x3c407980810d76 0x1af4002891d075a 0x18042c987730aca) (w 0x1a5404c80a5013e 0x1b14437869d0d2e 0x540f68537005a 0x7dc018800306fa)) (q (w 0x152002c0130002 0xabc3534015882a 0x1b4c2978015005b 0x1f40fb86c30216) (w 0xc43785770132 0x1b3a00ac001000a 0x12ec09a814d08ca 0x14bc15788430446)))) (q (q (q (w 0x13ec25b84ed03d6 0xe541f388e88063 0x123c46740558da6 0x18d417a86cf029a) (w 0x81436380170b0a 0x1aec13283ed0022 0x1b4c4bd80550062 0x164c04c80130d86)) (q (w 0xcc17486790d3a 0x1a542b283ad0aee 0xcd41f3800310de 0xdf400a8397072a) (w 0x1429b86970ee6 0x15dc00240118002 0x105407981108027 0x43c04c80130da6))) (q (q (w 0x164c0f6887d0d76 0x1af403e85370d3a 0x4002886f014a 0x136a000c0030022) (w 0xe24684c303be 0x269a002c2d11255 0xe4c03f80850b0a 0x9bc3224011872e)) (q (w 0x23ea009c69907fa 0x131c23840158eda 0x12a424a84548063 0x115401288e68067) (w 0xab4446402588b2 0x44c17887ec80ab 0xcec09582e680eb 0x157c282858708aa)))))) (q (q (q (q (q (w 0x200a03ec5130932 0xb5c22b4081906a 0x436840a38956 0x2e63608235016f) (w 0xc60be814b0061 0xc7c190835b0605 0x1d3c17588f88177 0x1ed205fc37d0762)) (q (w 0xae17880750056 0x1eec03ac79110f9 0xa5c46d40cb83da 0x39e34284a681a7) (w 0x163c0c180650021 0x17fc218842f0ee6 0xa5c1d388db0bf6 0x99c008c37d0d42))) (q (q (w 0x7b403a869881e3 0x3ee15886ac80eb 0x138a080c4ad09bd 0x8bc05b410386e2) (w 0x18b448b8328820f 0xac1b1864f11ae 0xfac1c88445017e 0x10d41be83e707f2)) (q (w 0xba44d1402b83da 0x2fe47d83b10d9e 0xa4414a818d0911 0x85c3fd81ff0ab2) (w 0x193430085930d52 0xdf401580bf0ca6 0x21403f826703da 0x2400e883c8057)))) (q (q (q (w 0x49c25682e70006 0x3ec401814700c6 0xac3e6400381e6 0xc140018099017e) (w 0x374291849f071e 0x1aec485826703da 0x2e411786c300ea 0x217a001c0b706fa)) (q (w 0x1b1400186c70ec6 0x217a001c4350002 0x1b0c07886c7079a 0x2e436286bd020e) (w 0x224a001c003016e 0x43c35e80f10ec6 0x41c36180750d76 0x2e4000837d0d8a))) (q (q (w 0xc05b849f086a 0x1ecc33740038da6 0x1264449402b8eba 0x15e436640bf879e) (w 0x1de2001c00301bb 0x1b4c00181530002 0x3c61fe86ba8007 0xe05b82370005)) (q (w 0x29421688d90cdd 0x10543d8876481e7 0x41e16688ae81f7 0x1b8404188eb10f9) (w 0x2302086c3e7082a 0x44613d87b1028e 0x44e1b68373065d 0x48e42286710a8e))))) (q (q (q (q (w 0x4de21688090de5 0x2dc09dc22f0d85 0x1b3407d810a8297 0x4e420181a0829b) (w 0x1b342a286a7019a 0x33628885230d9e 0xac0a688890d79 0x7b428881f705de)) (q (w 0x14e425186c6829b 0x99408341598ec6 0x12dc09386bb08ae 0x222440180fb0932) (w 0x53401586bd0d9a 0x334291815905de 0x7b4288800106fa 0x15842588802820f))) (q (q (w 0x144444485450f62 0x1aec35e814d8a46 0x41c065c0cb01e6 0x7b405b800306fa) (w 0xb9a001c0b90296 0x1f141d740b78012 0x3ce11686c28173 0x1a9a083c3650fe5)) (q (w 0x148c0a5c883054e 0x57e291882082b7 0x125a0b0c15b0d89 0x2014401416b879a) (w 0x5c635382b70f56 0x1b420b9c1b908e9 0x4c422c418182c2 0x14ac0a5413185be)))) (q (q (q (w 0xdac271414b8d9e 0x151c0ec82d7065e 0x1fbc418850508a6 0x1cc40c1c4a90a2e) (w 0x61e0b087310926 0x138a0c1c1830d8d 0x12a43c182ab067a 0x11e40c141898a2e)) (q (w 0xfa0c1c1870002 0x17d4323839507ce 0x7b4041886b0402 0xe3c16487770d76) (w 0x95c0b0837d0752 0x423e81830506 0x9f4360814b0302 0x11ec000403f8306))) (q (q (w 0xfe0a5803f0302 0xcba0a5c377123d 0x1fbc26d8547098a 0x114c0cc81930686) (w 0x12a4227845511a2 0x54c23e87270a2e 0x44420e418188f2 0x164c43187768223)) (q (w 0x1b6c04183950c92 0x1fbc1f382570222 0x153c1be805d0952 0x60437c870508f2) (w 0x58439480010a8a 0x14ac0184111807e 0x60625784e28063 0xcbc263836b09b1))))))) (q (q (q (q (q (q (w 0x1fbc418854702fa 0xc4c0b941838952 0x1eac26384d909b6 0x1f2c22982d70306) (w 0x11f43908727089e 0x12a428d84790902 0x6fc18c814882e7 0x75c39084db09c6)) (q (w 0x1c9c3d5827908f6 0x1154282844f0fde 0x5cc37c812901c6 0x1ca400084790952) (w 0x44428d8161007e 0x12c4158817c807f 0x12c40ca84da81c7 0x13d406183e48223))) (q (q (w 0x132c42140c389f2 0x138a0a4c7b10512 0x234422a83170326 0x1244227885102c3) (w 0x113c428879d11e2 0x66422a41738922 0x13f427f87ef11a2 0x60e24884a90a2e)) (q (w 0x138c0ca82af10b1 0x106c08e8457062e 0x12a41be85450efa 0xea41c78435079e) (w 0x60c24885170a72 0x12440b08586830f 0x14e40c3876282c3 0x61e24885170306)))) (q (q (q (w 0x13643f784cd0f61 0x10740b0836b0a0a 0x12a40c3810b0d8e 0x145c0c18539116a) (w 0x15cc3d841618922 0x12a428b85450efa 0xaec0b08238830f 0x11520b0c6c1007e)) (q (w 0x1b420c5c8d10326 0xf3441c416182c2 0xf3c29c418d8a22 0x7bc4a441918a52) (w 0x16520c9c4ed03e2 0xe9418641a58562 0x11541a188ec834f 0x14443f785050b0e))) (q (q (w 0x1b20d4c4910952 0x8400e832f06c2 0x7a408e845705ce 0x1364271841b032a) (w 0x10f421f810b02f6 0x6442088403082a 0xfc15d837d0752 0x144424885390952)) (q (w 0xe3c0d4855b0306 0xaec036c239116a 0x6420d7c305007e 0x153c1d4838f01ea) (w 0x1a0207ac511060a 0x11c1b182cd0f92 0x66425d84e308ae 0x61c1458111032a))))) (q (q (q (q (w 0x93c10e80a50dca 0x1c0c09f86a7051e 0x1c2c33b847f01ea 0x60c0b981a9035e) (w 0xe3c2548491116a 0xc1401f82bb06fa 0x1bda07ac51102c2 0xfc15d80f500da)) (q (w 0x622036c161060a 0x62c0cc8027113e 0x113c468845308aa 0x9e25485170906) (w 0x1dcc3dd81490dc1 0xdf409b874b0c9a 0x9c45687450e82 0x1b4386838f060a))) (q (q (w 0xfc15d823b02c2 0x3d6452802780da 0x2522088c48308a1 0x4443a2847f05de) (w 0x47408f81210cf2 0x7c40f7841b0c82 0x4342ad839509da 0x145c01f837d07ce)) (q (w 0x1a92086c8ad0952 0x7bc23386430086 0xbbc33d84ed03e2 0x1d1423c86a3115e) (w 0x20040888455059a 0x1524145817f0332 0xdf408688450a0a 0x12a428b803f0576)))) (q (q (q (w 0x1b8404188ad04ae 0x1c0401380f50e1a 0x116a013c16100da 0x47c0ff406d8332) (w 0x43628888dc81eb 0x28a08fc3bb10c9 0x147c04840a38926 0x4de289816a8123)) (q (w 0x4c2019c5170065 0x122c43941318a3e 0x3ee28b80fa82c3 0x20920acc53502b1) (w 0x1e3435d416b855a 0x192a0b9c3e707ea 0x5c435e80a5085a 0x1514291851102e6))) (q (q (w 0x5cc09b86cc82e7 0x9c291879f0d8e 0x60e0b886bc82e7 0x60c0c3c2971261) (w 0x1b3c09f82ef08fe 0xfc288837d0f3e 0x5940b986bf0a46 0x60e09d8173804e)) (q (w 0x1b0436681ed0195 0x32e0c1803f06fa 0x32c21a852302b1 0x5cc11a81730a22) (w 0x5660fc88788197 0x10f41c641839042 0x1af443c84a9036e 0x10d406682ef0056)))))) (q (q (q (q (q (w 0x15140f68539017e 0xea41c786c10a46 0x4ec01f83050a22 0x5cc24c81730196) (w 0x1f40eb84e28057 0x5cc11a802a80fb 0x13f428482228057 0xae01586d0817f)) (q (w 0x32e324893d0c81 0x1aea066c68308cd 0x132c40c4105820a 0x14e44198457079e) (w 0x1fbc2488279040e 0x146c2a2838f0952 0x5ce01383a90a46 0x15ba0c4c1bd0355))) (q (q (w 0x11e40c5c4db0376 0x124c0c541918996 0x1fbc3d584cb0952 0x424379418b8a8a) (w 0x62c39882ef030e 0x4e43a2813f0322 0x1fbc38e87ab0996 0x15141be88270952)) (q (w 0x9c084c701007e 0x12143d3417382e6 0x11fc3fa4187889e 0x4340e44191827e) (w 0x210426887ab0eca 0x14442278485030e 0xa5c05281910d9e 0x1b0c36381710d7a)))) (q (q (q (w 0xfc288837d0d7e 0x9c1148523026e 0x1944405410d82e6 0x5c6329864f0c02) (w 0x9e013810d0211 0x426015814d0215 0x9c36080d30275 0x42435e842d007e)) (q (w 0x12a403e40d38d9a 0xc23c818d01f6 0xe3c01f80d3082a 0x8d4015810b004e) (w 0x1b3a001c6d1004e 0x62c143402788fa 0x414282af11c6 0xfc15d8241047e))) (q (q (w 0xfa015c0030a6a 0xc203ec0030af6 0x1a2a018c1470f86 0x145c08881ab02c6) (w 0x1b32069c02b0952 0x13fc0c1407d80fa 0x151420d811d0066 0x105408584a90a2e)) (q (w 0x1f4015837d10f2 0x48c26481f88213 0x52c26c81d701f6 0x1c2c23d870706ee) (w 0x12a4069807d0212 0xfc15d800108f2 0x1e2201fc02b0006 0x1eac254800108f2))))) (q (q (q (q (w 0x14143f78279028e 0xfc00181290066 0x105c19740038056 0x8c1cf402b880e) (w 0x1d52019c2e50faa 0xfe28c85450cea 0x1f622784870f41 0x802069c1bb02f9)) (q (w 0x22c00640fb83de 0x436170832e8213 0x1e3a060c0c1065d 0x169c04441118292) (w 0x231c3cd40898b02 0x146425482db0926 0x101c1c2839c8247 0x2394023413b8a32))) (q (q (w 0xac1f2832e808f 0x1a9c2b785010992 0x1a9a0a5c1e30a8a 0x2084015414d8a5e) (w 0x146429785450342 0x5240bd814d02c7 0x1c741598162829b 0xecc22f853682c7)) (q (w 0x17cc2b287530d2e 0xd7419741738be2 0x1ec1d084070aba 0x132c3c3850110c6) (w 0x95c1408277054e 0x78c28c81e5115a 0x14da0b9c6cf02e6 0x1afc23e813f120a)))) (q (q (q (w 0x1af421680a502e6 0x101c3b241738d9e 0x132c2648277065e 0x5cc156856f0a32) (w 0x1b0a0b9c6c503c6 0xa9c3c3817b8a5e 0x5ec35341838502 0x60c3be84b1054e)) (q (w 0x214c21d417b8a32 0x5ea0c1c3e70aba 0xa413b417b82e6 0x3be29780ee830f) (w 0x3bc2a784070e45 0x5ec38881e30006 0x1b442bd887702e6 0x7dc11e40ef8a8a))) (q (q (w 0x1c6038853682e7 0xa0413b82a710d9 0x22b20bdc5450fde 0x15ec3624187830e) (w 0x11ac337418b82f6 0x1c720c6c1ed014a 0x1d14177818d029a 0x536379872903ee)) (q (w 0x238c10681390571 0x58e471824f02c6 0xc0b1814d0ec1 0x1514379842d0fde) (w 0x5f4128814a829b 0x151428c803f0342 0x13fc036817c807f 0x132443d87a50562)))))))) (q (q (q (q (q (q (q (w 0xfc015839b0aba 0x21ea015c0290a32 0xac3b7877d01c6 0x5ec0c5814d0052) (w 0x1c82015c51901de 0x1994249856510aa 0x21b40dd818309b6 0x10b42a7805d0952)) (q (w 0x29404886db01f2 0x1c143d584cb0dd2 0xfc09c8726807f 0x15143f787050f56) (w 0x1c44297802c807f 0x5ec3828285007e 0x14da016c57b0056 0x61c016403f9236))) (q (q (w 0xcbc158887a80bb 0x14c01484071066 0x174382854503c6 0x1b44015857b005a) (w 0xb605286bc8057 0x21e4203815f065d 0xae015805383c6 0x1ed410c84eb0199)) (q (w 0x1b643d832e80bb 0x1b32048c8610f5d 0x21ea015c4f70056 0x1dc04a40cd855a) (w 0xac00186c881c7 0x126c16d831c8057 0x4e624d87a081df 0x52e385847b0e0d)))) (q (q (q (w 0xc6a0a6c3850f8d 0x11a20afc321006e 0x58e33c87e10426 0x107a00ac01508cd) (w 0x35c19e843d07c6 0xed2037c06f01b6 0xe520bdc3830776 0xfbc04441838f46)) (q (w 0x2262c28635134e 0x11c4237803d029d 0x20c4348698829f 0xf601e8222830f) (w 0x63601588c90e69 0xeec08f83b71165 0x63436585330706 0xc365411f8056))) (q (q (w 0x47e464811f031b 0xcba0c8c52d0f49 0x10240a641ab86b6 0xb6c24d8456829b) (w 0x3d613680f4835f 0x144c22c887f0b0d 0xbb418541b18922 0x1fc4a741b3869a)) (q (w 0x6de18083b8836b 0x15b42b785070992 0xd6c18041bb8a5a 0x6fe290839c837b) (w 0x152c2a680311199 0x21dc261848d0a0a 0x71645186c68063 0x1f4a0c3c26f030d))))) (q (q (q (q (w 0xb6c46541c9827e 0x2f605e8254839b 0x1e6a0e9c4910f7d 0xbbc02e41cd839a) (w 0x10340d5405d827e 0x6ae22184470802 0x31a046c5210119 0xe1c04640c787c6)) (q (w 0x4de2918136811b 0x4e27484ef0025 0x756336894d0ccd 0x1e601180790019) (w 0x108a081c4b30205 0x1820ebc32b065a 0xdd40c040618386 0x70e00480948303))) (q (q (w 0x211a0edc3c3116d 0x3220f1c49306e2 0xd8403040c98956 0x7a60f3891880c3) (w 0x20aa0c8c4c90321 0xbfc07741eb8a5a 0x1dc00640ef8092 0x70a0f7c89b106e)) (q (w 0x7043d241c38016 0x6862a2856d0342 0xefc43381ef0a29 0x6440ac41c18706) (w 0x841a282e682b3 0x15a42a681468043 0x654069414789c2 0x58419740d3849e)))) (q (q (q (w 0x7ce28f884e83df 0x1caa0c6c18d0d91 0x7d60ff860d0fbe 0x70a0fcc37d030d) (w 0xe141d1839d0812 0x7f628e850e83f7 0x74a103c54b0395 0x11fc02e41d38a26)) (q (w 0x1c4c23d871a80bb 0x83e256885a8417 0xcba064c2d70191 0x113c000847910ea) (w 0x11c40dc814e8423 0x32427984c309ba 0x423c82110956 0xc6018844f06ee))) (q (q (w 0x58419784ab1151 0x423c80310a62 0x21da018c44f06ee 0x4c0c3414f8a96) (w 0xc60a780308027 0x1b020b0c405112d 0x129400981b98462 0x11f435f81e509c6)) (q (w 0x11e40b086cf0d76 0xdf400080ed06ee 0x4e00186d30062 0x3b2108c0030da5) (w 0x22fc197421383ca 0x4c000847903c6 0x4c10982108027 0xc400080270d7e)))))) (q (q (q (q (q (w 0x9e3fc88168027 0x130c0a78113032d 0x8842b6403188f2 0x152c0b6815105ba) (w 0xb9c004832f003a 0x49c271836d06e6 0xa1c0ef84ad00c6 0xc623c81770062)) (q (w 0xe3c000801300e6 0x15bc0c4846c80c7 0x1b52089c4c310ee 0x191c1d383950106) (w 0x7d42f885f50bf2 0xdf400183e7080a 0x3b4369417783da 0xc42b782a70006))) (q (q (w 0x3b61c780010026 0x1ff20c4c8eb0f01 0x17e410b83a7024a 0x7b400181f50be2) (w 0x4940bb80c0824b 0x4a4095814b001a 0xcbc1058287023a 0x1b7a060c0010026)) (q (w 0x1bd2092c6dd08f6 0xc30685770d42 0x61c39541978106 0xc0008125032e) (w 0x3620cbc1ed06fa 0x142c01284590042 0x94c20280c31162 0x21c3bd4021849e)))) (q (q (q (w 0xc01081970296 0x18c105872f08f2 0xa9c08984c9065e 0x3b4265817d034a) (w 0x4009838f0062 0x16404b80d88007 0x2c0cb8177022e 0x4a409580c10296)) (q (w 0x94c1278003023a 0xa1c14782a7034a 0x11b40be80630416 0x3b4264832f0996) (w 0x4c1c780310226 0xf4c22040038002 0xea429a83e30043 0x492012c013071e))) (q (q (w 0xf9c20281890106 0x114c26980251162 0x4a4095814b05ce 0xa1c23c837d023a) (w 0x132419780630416 0x13fc279811301da 0xc400187e50a02 0x960008013071e)) (q (w 0x7426a80091079 0x9437f845505ce 0xc3f284f309fe 0x44c143806308f2) (w 0x4c000838f0062 0x82001c0ed0996 0xc1b983a90a6a 0x622010c013071e))))) (q (q (q (q (w 0x474094814b0106 0x104c1a0812508ae 0xc255802107ce 0x18c08982870416) (w 0x11e41be838f0062 0x6da000c0130002 0xe299800b015a 0x229a010c52d1131)) (q (w 0x5a409c40258116 0x18e11486c080b3 0x22e1c284010fb5 0x1b0204bc54b0ad9) (w 0x14ac0fe40ad846a 0xdfc1c080048183 0x1e82061c399072a 0x36628588cb0036))) (q (q (w 0x218a076c2e91211 0x9a089c08304de 0xfa013c3770916 0x8cc360403f827e) (w 0x1e8401181b0824b 0xf2c24e82db0f36 0x762094c4ff0a02 0x78c0e982c7017a)) (q (w 0x25c066832f05ae 0x2e205ec523055a 0x2f435e80a5085a 0x1aec0b286cf027e) (w 0x6341be86d3030e 0xe3c44a83c50d96 0x8b436181ed0d7e 0x2963638237024a)))) (q (q (q (w 0x1d8436481290f79 0x4940fb8535014a 0x1b1a052c6c7046e 0x22da05cc6cd026e) (w 0x29405c40bd8792 0x2e629688c4814b 0x1092094c2ff0635 0x1122095c85d02f6)) (q (w 0x464347867f12c2 0xcb417d812a8233 0x7840f1412b8656 0x4ac1038073065e) (w 0x47c1e085330232 0x784081411986ee 0xc7401383028207 0x2400d832b06ee))) (q (q (w 0x46424980a305b2 0x1b2400986ca804f 0xaa4103806c8027 0x28a013c02700db) (w 0x89424981030266 0x439b41198456 0x464036411f8e76 0x1ce2013c6c7004e)) (q (w 0x8b4362406d8056 0x31e06380d68233 0x1aa06bc5790d89 0x22ac2b5406180c2) (w 0x13d43ff406b8996 0x2560fb80948257 0x1b0209cc2090d81 0x7dc146414b8a36))))))) (q (q (q (q (q (q (w 0x4b609686c082ef 0x4ca0bec1f70471 0x1eac360413383ee 0x24e04986c0830f) (w 0x42a0c4c1f71195 0x4c4360410b83ee 0x38e0fb80e28263 0x1b020c6c1bf0d81)) (q (w 0x7cc360408d811a 0x6960fb81fa832f 0x3620d8c1f70385 0x7dc0e640d983ee) (w 0xa6c14e85de836f 0x1c2c585ad0156 0x138c19d8456800f 0x101408b40ab8956))) (q (q (w 0x1034445832e837f 0x242a0e1c8570802 0x13b4371410f821e 0x1a543008679042a) (w 0x152c2b441cd8d3a 0x4fc0e641d98a5a 0x19e41478046839b 0x36a023c695039a)) (q (w 0x31e0bc827f018e 0x36e2f987730305 0x862072c0e50f5d 0x862050c13d0142) (w 0xe52072c1ed01ca 0x164c32386af09ce 0x124c229413d8bea 0xc820bcc2d70956)))) (q (q (q (w 0x136a0c1c493105e 0x1b2a069c7d101a6 0xcf421141cd8056 0x7d6269856883e7) (w 0x13fc0fa8169035d 0x1e6c00c804d00b2 0xdac197838507c2 0xc7c18d833d06f2)) (q (w 0x30202cc49305b6 0xe141f0879b00f2 0x1f4064842300f3 0xac060c1d70606) (w 0x10d402c851d0752 0xb5409d832e82d3 0x4ca09dc88b05b6 0x78c081802303ca))) (q (q (w 0x248a051c4930146 0x2e40f580e3095a 0x4ec40f80a30846 0x10d424982db11c2) (w 0x1b2051c1690d96 0x1474060406d881e 0x1b6051806d00b2 0xcbc0b3835f09c1)) (q (w 0x114c00d819d0266 0xb6c28e84ff0dfe 0x103404583770926 0x113c0f7401b8cd6) (w 0x2e61bb81468147 0x1a6223806909c1 0xddc0ee80b9009a 0x6c05182db0926))))) (q (q (q (q (w 0x1b4335808b081a 0x3643cd401b80b2 0x12e16d804b0032 0x124c036866b0036) (w 0x12c07186908037 0x1b600d88e10926 0x1de47080770d21 0x22e22b84d303b1)) (q (w 0x7cc03b800d0046 0x70c09d806d0642 0x124c16d801b11c2 0x60c04583208037) (w 0x124c16d80190046 0x38c3ac401991c2 0x661c188e10032 0x8e19580c90605))) (q (q (w 0x24440998167001d 0xc5402581d706be 0x124c16d80bb0606 0xcba007c01900b2) (w 0x8c00782fd00f2 0xac00c851d00b2 0x3e00c801b0e7a 0xd7c03481470099)) (q (w 0xc0c18a804b03ae 0x1bfc03e88230176 0x16424982db001e 0x1ac40eb400f8032) (w 0xc0c18a835f026e 0x6400781650176 0x3e24982db00b2 0x1240bc866b0845)))) (q (q (q (w 0x1e6c09181b70a16 0x3c00481b1034a 0x3e24982db0a3a 0x142c1c380330129) (w 0x1474007839d073e 0xcba007c49305b6 0x340bc80491142 0x9428583850312)) (q (w 0xb6c28e839d011e 0x3ba00cc00f0926 0xcbc0c4800d06d6 0x6e24982db070e) (w 0x8e197836b0251 0x8c00d81090f35 0x3c00c84190812 0x60a00dc2db0926))) (q (q (w 0x64204801b0096 0x3e24982db001e 0xb6c007808d0019 0x8c1b8815e8033) (w 0x4c428580928037 0xb6c00d80188047 0x66249800f0046 0x124c3cd813908ad)) (q (w 0x641c282db001e 0x13fc0af83e103ea 0x2342498023001a 0xe1416d800f031a) (w 0x4e43d0401b8032 0x641c2879b0036 0x17a007c493001e 0x6600783bd039a)))))) (q (q (q (q (q (w 0x1b3200dc385065d 0x6600783c70032 0x115a011c03b0079 0xcba012c4ad025a) (w 0x1d82019c87b012e 0xe3c182800f0032 0xee29181a0801f 0x1b2201ec1b50185)) (q (w 0x6e435f40498216 0x11ec00c86c68097 0x1c5400087168033 0x8340be404d8e32) (w 0x1afa02cc1530576 0x126435f405f815a 0x1b60f081a280d3 0x242203bc2a70595))) (q (q (w 0x144401d407988ba 0xe1c580028077 0x84203ec52d0101 0x77c35f40118022) (w 0x22e0f286be8103 0x1afa046c4950d7d 0x49c35f408f845e 0x2560b686be8127)) (q (w 0x13a051c1530265 0x54c0b9404f82a6 0x2e60a9817c815b 0x64a00cc0190d91) (w 0x24c04a40bb8242 0x59436740958102 0x22c04684e28183 0x28a061c3730956)))) (q (q (q (w 0x116c1a4819b003e 0x19200fc3730956 0xbbc23f81410a4a 0x32612f80fa8147) (w 0x1aa06cc0bf0395 0x23742af8187067a 0x1ae0a58545095e 0x38e19784cb03b1)) (q (w 0x11a077c18b0d99 0x3bc36940fb85de 0x1ea2077c6cd0aea 0x19e434e8601027e) (w 0x56407741038d2a 0x1ca015c02b0d96 0x20427141099092 0x21a091c08d095a))) (q (q (w 0x230a043c6c50056 0x19ca093c52d0042 0xac36941298906 0x11c04c80ec825b) (w 0xb8c095403f807e 0x49a076c4b9025e 0xeec0bd856f06be 0x30c197412b8706)) (q (w 0x14b42b6854b0263 0x4ce077887b010e 0x4de36580010d91 0x252099c0ef0266) (w 0xe2447784d7006e 0x48a01bc16103b2 0x1aec01b832f06da 0x164c10b81130132))))) (q (q (q (q (w 0x14dc09a869d0c02 0x1b2436181ed0122 0xa9c018828f025a 0x30c07780870266) (w 0x1bb201bc0ef010e 0x1b2c026800100e2 0xc401b80ef086a 0x4cc14782a7055a)) (q (w 0x2b2018c08701de 0xfa018c0310a6a 0x12ec296856d0a0e 0xc402540378ade) (w 0x26403c4031810e 0x40c10d82e90976 0x1a74300813f008e 0xdc367403f8d9e))) (q (q (w 0xfa01bc72f0a6e 0x1b0c29b8037051e 0x3bc09b80310e5e 0x132416281008063) (w 0x49c0d582a7037a 0xeec0bd812b0042 0x21c077852d0706 0x5fc49040218062)) (q (w 0x534062825702ee 0xe9c0aa802d019e 0x1b1c17781630fc2 0x19e42b2894b03da) (w 0x1a54043808b0056 0x22c434e85930c02 0x15bc25d801b0802 0x1b3c077887b065e)))) (q (q (q (w 0x1b2c29b86c30186 0x3bc04380310042 0x6600c86ce8037 0x6e018838f0036) (w 0x14dc34e86011239 0x6404380210d96 0x12c018838f0036 0x3ec0e24019810e)) (q (w 0x1b0c39786cf0d8e 0x6601086cb0032 0x6e1b984b309bd 0x53c197836d0201) (w 0x206c15381e10986 0x6c04380ef0032 0x130c40d82a703c2 0x6604380ef0032))) (q (q (w 0x81c154887b0261 0x6e04380ef0032 0x3405880231211 0x141c284807301da) (w 0xcbc29787e90006 0xe10382a910f6 0x11a404c813501b1 0x12ac26f84bb0fc2)) (q (w 0x228c17786950cf2 0x1cbc00186cb023e 0xcbc1b980270036 0x6410382a910f6) (w 0x1ca001c0ef010e 0x21c00c800303c2 0x1034170801e8007 0x6b40e5850509ea))))))))) (q (q (q (q (q (q (w 0x81c154887b065e 0x21c00c80030036 0x130c094400381de 0x81c43d832f0006) (w 0x21c07780190552 0x784249820e8007 0x21c077800303d6 0x3c07780030026)) (q (w 0x50c07340038006 0x3e2568934801b 0x524197840b0211 0xcba009c1910222) (w 0x660c8806b03b2 0x6e214803d0c69 0xa6407b81b50c65 0x12b402b806c803f))) (q (q (w 0x8e02080048043 0x61a013c1ed01e9 0x14b445680190996 0x250401c83b88033) (w 0xc2c011830e8057 0xc619f832e8047 0x1b4a01bc3e70075 0xac05f40398af2)) (q (w 0x21ec2b681bb0a0e 0x149c0b282b5015e 0x7043c986c88057 0x1b4436683e7006e) (w 0xfe07886c8806f 0xde01b81db0da1 0x10603380eb0875 0x63c05a800d01c9)))) (q (q (q (w 0xfdc06883990672 0x4f42fd85910c8e 0x20c08980db0bea 0xb02006c26f01f2) (w 0x73c1b280450082 0x161402881d08083 0x6140ba85dd0bda 0x2d405981450582)) (q (w 0x20fc13280e5052e 0xbb400d404783da 0xc3c21d82cf05e6 0x1dcc3168669020e) (w 0x11fc2fd85fd0bfe 0x6e07e8365008a 0x5740138121000d 0x10ec33685d70b26))) (q (q (w 0x72405080e90136 0xd9407e801b1266 0x7b409f847f008a 0x6e0ed86cc800f) (w 0x138a013c21f0da1 0x12b4282854b0062 0x1f4066805503c2 0x1da018c5130922)) (q (w 0x95c08e82cd006a 0x1dcc06d82030732 0x37c41640358be6 0x7a413a84cb09c2) (w 0x24cc0e4828f01d2 0x1160f385fb0cce 0x4540f3802100ed 0x9d443d80e28043))))) (q (q (q (q (w 0x79c05580210586 0x1bc005804e8043 0x1dc02b812f018e 0x8408e87ad04ae) (w 0x1142f9803500f6 0x1aec35a81e7022a 0x1af40f6800d000e 0x124411680310d86)) (q (w 0x1b3c05283a9116e 0x1b240ad86d302ca 0x1b443bc8037004e 0x1e36286d10036) (w 0x1af422b809300f9 0x3441cc8047059a 0x17d42c8864701aa 0x36c100860f0bf6))) (q (q (w 0x95c02481050d76 0xec0d484a9083a 0x1b240b286cf0322 0x1b0c0f68069043e) (w 0x182005c039011e 0x115c1738009003a 0x6540cc819f0302 0x168402086b500e6)) (q (w 0x46c06d81d50c1e 0x95c06980490d76 0x149c0d484a90026 0x1b1c10f84350d92) (w 0xac07f86bd0922 0xe415d800b0172 0x1b4401b80070036 0xca003c6d1113a)))) (q (q (q (w 0x2629782b5021e 0x12b40a880b708ad 0x2e04680950126 0x172006c0ab001d) (w 0x1b42007c1ed005a 0x4340e94013916e 0xf3c45b401b865e 0x9e04786c28043)) (q (w 0x1de401c80530da1 0x141400d402b8d92 0x148c156809700aa 0x30400780cd0da2) (w 0x1b1400386cb0da2 0x1b2436886c501e6 0x73401c401b8056 0x4a00dc0070036))) (q (q (w 0x1b3200dc01b0ec2 0x1b24368801b017a 0xe3c01086d08037 0x6c0038435060a) (w 0xae08c86c28043 0x2c006801d08ad 0x200c0408093095a 0x1af4291810f0052)) (q (w 0x83403a80110d76 0x1a4182837d071e 0x1b440b280210d9a 0x6c108877904ce) (w 0x1b4401380070d96 0x1aec291816a8017 0x1b44060800f0d8a 0x1b2c10881ed03f2)))))) (q (q (q (q (q (w 0xac00d80070016 0x2c02c800d8da2 0x71c02d85d8801f 0x198400f867d097a) (w 0x28c23380050b16 0xb4427681f11272 0x1a8c10089950192 0x34133837d0be6)) (q (w 0x1b2c177801b0422 0x594367847f000e 0x69a008c00b0da2 0x10c404e8117000a) (w 0x19343a588fb00ca 0xbbc182837d0c56 0x159c054401d88fe 0x7fa00fc47f00ca))) (q (q (w 0xd4427687f702ae 0x1944185830d0366 0x10c43a5864f0c5a 0x2141c8801f0112) (w 0x742f9801100fe 0xfac01f80090d7a 0xdf41c783e707f2 0x3413380210d9a)) (q (w 0x3c361801b0422 0x11fc00386cb05de 0x2c36881650d9e 0x8144ca80ba8023) (w 0x192433d85930402 0x34133875701b6 0x1b2c177801b0422 0x594367847f000e)))) (q (q (q (w 0x20ea00ec00b0da2 0x114c0b786510896 0x1d2c25284a70c9e 0x1a2429e842f0ab2) (w 0x99c01e80050d0e 0x11fc1778211001a 0x124400581650d9e 0x1af403f86d10a26)) (q (w 0x1b0c00e810b0012 0x1aa401086cd001e 0x1dcc1c982cf059a 0x4400386cb06fa) (w 0x112c3dc40058036 0x6fc197401f89da 0x12ec1878673074a 0x18b43288463069a))) (q (q (w 0xd2c218874b0c9e 0xb3400f80a3000a 0xdf42f987730726 0x8440068267060a) (w 0x1b3c23f86cb05de 0x144c248800b02ca 0x42c00486bd0da2 0x1b0c00d8011003a)) (q (w 0x1c01086cd001e 0xb04256890e800b 0x3a407080730046 0x1d2c47d8431085e) (w 0x14307862b0c9a 0x1fc08580090d7a 0xdf42488011003a 0x3413380210d9a))))) (q (q (q (q (w 0x3c361801b0422 0x11fc00386cb05de 0x2c36881650d9e 0x223c2bc8762800b) (w 0x1c365801b0422 0x1436380a50d8a 0x1600186d10a26 0x87c3a440078032)) (q (w 0x1b4a003c0070006 0x1b42003c007039a 0x2645b80038006 0x2e002805f0005) (w 0x17427684ef0029 0x372006c2ef027e 0xc00380090792 0x57400b830c800f))) (q (q (w 0x2631485d50086 0x1400181250d89 0x1b4a003c6c9000e 0x1c10886cb0032) (w 0x49406b400f800a 0x46002800f0006 0x65a00ac00500c5 0x140124017800a)) (q (w 0x1b340ed8002800b 0x400940198022 0x1634017896a8027 0x241d689470726) (w 0x19e40b880cb0c5e 0x15b4371828f0d02 0x5c16685050896 0x148c0148803000a)))) (q (q (w 0xbbc248837d027e 0x11fc006809f014e 0x1d8c23f800d005a 0x1b2c00086d10026) (w 0x4400586cd0032 0xa000c00f000e 0x1b0c00086cf02ca 0x3002a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h44 h58 h59 h64 h76 h92 h111 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2607348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1311 u28 28) u58 58),Z2356,Z3579⟩,⟨Z477,Z1541,Z2667,Z3791⟩,⟨Z791,(R Z1814 u97 97),(R u121 Z2937 121),Z4031⟩,⟨(R u21 Z1077 21),(R u57 Z2074 57),Z3318,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1376 92),Z2377,Z3644⟩,⟨Z529,(R Z1576 u63 63),(R u120 Z2692 120),Z3868⟩,⟨Z897,Z1870,(R u121 Z2982 121),Z4067⟩,⟨(R u85 Z1111 85),Z2166,Z3393,(R u85 Z1111 85)⟩⟩,⟨⟨Z151,(R u92 (R Z1446 u76 76) 92),(R (R Z2482 u111 111) u128 128),Z3707⟩,⟨Z651,(R Z1627 u28 28),(R (R (R Z2830 u53 53) u56 56) u63 63),(R (R Z3923 u12 12) u76 76)⟩,⟨Z946,(R u101 Z1936 101),(R u57 Z3124 57),Z4138⟩,⟨(R u85 Z1170 85),Z2254,Z3475,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1510,Z2610,Z3756⟩,⟨Z731,(R u114 Z1755 114),(R (R u120 Z2910 120) u128 128),Z3958⟩,⟨(R Z1015 u28 28),(R u101 Z2000 101),(R Z3206 u128 128),(R Z1015 u28 28)⟩,⟨(R u120 Z1223 120),(R u101 Z2310 101),Z3525,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u92 Z1328 92),Z2362,Z3609⟩,⟨(R Z481 u12 12),Z1546,(R u114 Z2677 114),Z3821⟩,⟨(R Z800 u12 12),Z1822,(R u121 Z2941 121),Z4041⟩,⟨(R u21 Z1081 21),(R u121 Z2102 121),Z3323,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1424 92),Z2386,Z3652⟩,⟨(R Z533 u12 12),(R u127 Z1586 127),(R u120 (R u114 Z2790 114) 120),Z3874⟩,⟨(R u114 Z924 114),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3029 121),Z4076⟩,⟨(R u21 Z1131 21),Z2170,Z3415,(R u21 Z1131 21)⟩⟩,⟨⟨Z177,(R u21 Z1461 21),(R Z2487 u128 128),Z3715⟩,⟨Z671,(R u92 Z1644 92),(R u127 (R u120 Z2840 120) 127),(R (R Z3929 u12 12) u76 76)⟩,⟨(R Z962 u17 17),Z1957,(R u121 Z3138 121),Z4165⟩,⟨Z1188,Z2261,Z3495,Z1188⟩⟩,⟨⟨Z396,Z1514,(R Z2619 u59 59),Z3762⟩,⟨Z743,Z1765,(R u57 Z2925 57),Z3966⟩,⟨(R u92 Z1029 92),Z2042,(R (R u127 (R Z3258 u111 111) 127) u128 128),(R u92 Z1029 92)⟩,⟨Z1229,Z2330,Z3543,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1355,Z2369,Z3619⟩,⟨Z504,Z1554,(R u120 (R u114 Z2684 114) 120),Z3833⟩,⟨Z811,(R Z1844 u44 44),(R u121 Z2973 121),Z4050⟩,⟨Z1102,Z2135,Z3337,Z1102⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1431 92),Z2400,Z3661⟩,⟨Z558,(R u127 Z1595 127),(R u120 Z2794 120),Z3881⟩,⟨(R u114 Z929 114),(R u37 Z1906 37),(R u121 Z3040 121),Z4111⟩,⟨(R u21 Z1141 21),(R (R Z2194 u44 44) u59 59),Z3446,(R u21 Z1141 21)⟩⟩,⟨⟨Z258,(R u85 Z1481 85),(R u114 Z2586 114),Z3722⟩,⟨Z694,Z1727,(R u127 Z2850 127),(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z988 u81 81),(R u37 Z1961 37),(R u64 Z3161 64),(R Z988 u81 81)⟩,⟨(R Z1205 u56 56),(R Z2272 u76 76),Z3505,(R Z1205 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z1520,Z2642,Z3767⟩,⟨(R Z773 u111 111),Z1774,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3974⟩,⟨(R u21 Z1046 21),(R u120 Z2049 120),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R u21 Z1046 21)⟩,⟨(R u57 Z1245 57),Z2340,Z3563,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1365 u28 28) u59 59),Z2373,Z3637⟩,⟨Z512,Z1561,(R u114 Z2688 114),Z3861⟩,⟨Z819,Z1857,(R u121 Z2978 121),Z4056⟩,⟨(R u85 Z1107 85),(R (R Z2143 u44 44) u58 58),Z3372,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R Z1441 u76 76) 92),(R u64 Z2451 64),Z3668⟩,⟨(R Z643 u5 5),Z1600,(R u114 Z2798 114),Z3911⟩,⟨Z942,(R u37 Z1912 37),(R Z3099 u128 128),Z4124⟩,⟨(R u85 Z1156 85),(R Z2222 u111 111),Z3467,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1501,(R u114 Z2591 114),Z3746⟩,⟨Z722,Z1751,(R (R u120 Z2906 120) u128 128),Z3945⟩,⟨Z1001,(R u37 Z1973 37),(R Z3183 u58 58),Z1001⟩,⟨(R u120 Z1217 120),(R u37 Z2284 37),Z3517,(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z440 65),Z1533,Z2647,Z3784⟩,⟨Z781,(R Z1788 u33 33),(R u121 Z2933 121),Z4019⟩,⟨(R u85 Z1062 85),(R u120 Z2056 120),(R u64 Z3280 64),(R u85 Z1062 85)⟩,⟨Z1294,Z2346,Z3572,Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1312 u28 28) u58 58),Z2358,Z3598⟩,⟨Z478,Z1542,(R u120 (R u114 Z2674 114) 120),Z3792⟩,⟨Z792,(R Z1817 u97 97),(R u121 Z2938 121),Z4034⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),Z3319,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1393,Z2379,Z3645⟩,⟨Z530,(R Z1577 u63 63),Z2693,Z3870⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1873 37),(R u127 (R u121 Z3026 121) 127),Z4068⟩,⟨Z1128,Z2167,Z3399,Z1128⟩⟩,⟨⟨Z157,(R u21 Z1449 21),(R (R Z2484 u111 111) u128 128),Z3708⟩,⟨Z654,(R u92 Z1633 92),(R u127 (R u120 Z2837 120) 127),(R (R Z3924 u12 12) u76 76)⟩,⟨Z954,(R u101 Z1937 101),(R (R Z3129 u53 53) u63 63),Z4139⟩,⟨(R u85 Z1171 85),Z2255,Z3488,(R u85 Z1171 85)⟩⟩,⟨⟨Z370,Z1511,(R Z2615 u59 59),Z3757⟩,⟨Z734,(R u114 Z1757 114),(R (R u120 Z2911 120) u128 128),Z3959⟩,⟨Z1016,Z2011,(R Z3207 u128 128),Z1016⟩,⟨(R u120 Z1224 120),(R u101 Z2311 101),Z3528,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1339,Z2365,Z3612⟩,⟨Z492,Z1547,(R u120 Z2679 120),Z3823⟩,⟨(R Z803 u12 12),(R Z1839 u44 44),(R u121 Z2942 121),Z4043⟩,⟨(R u21 Z1082 21),(R u121 Z2106 121),Z3325,(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1425 92),Z2387,Z3653⟩,⟨(R Z534 u12 12),(R u127 Z1588 127),(R u120 (R u114 Z2791 114) 120),Z3875⟩,⟨(R u114 Z925 114),(R u101 Z1889 101),(R u127 (R u121 Z3036 121) 127),Z4077⟩,⟨(R u21 Z1132 21),Z2188,Z3424,(R u21 Z1132 21)⟩⟩,⟨⟨Z183,(R u21 Z1462 21),Z2488,Z3716⟩,⟨Z681,(R Z1656 u128 128),(R u127 (R u120 Z2841 120) 127),(R (R Z3930 u12 12) u76 76)⟩,⟨Z969,Z1958,(R u127 (R u121 Z3143 121) 127),Z969⟩,⟨Z1193,Z2263,Z3496,Z1193⟩⟩,⟨⟨Z400,Z1517,Z2630,Z3763⟩,⟨Z744,Z1770,(R u57 Z2926 57),Z3969⟩,⟨(R u92 Z1032 92),(R u120 Z2043 120),(R (R u127 Z3259 127) u128 128),(R u92 Z1032 92)⟩,⟨Z1235,Z2335,Z3545,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1358,Z2370,Z3620⟩,⟨Z505,Z1556,(R u120 (R u114 Z2685 114) 120),Z3854⟩,⟨Z813,Z1845,(R u121 (R u114 Z2974 114) 121),Z4053⟩,⟨(R u85 Z1103 85),(R (R Z2138 u44 44) u58 58),Z3339,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1433 92),(R Z2406 u63 63),Z3663⟩,⟨Z619,(R u127 Z1597 127),(R u120 Z2795 120),Z3892⟩,⟨(R Z930 u81 81),(R u37 Z1907 37),(R u121 Z3041 121),Z4112⟩,⟨(R u21 Z1143 21),(R (R Z2195 u44 44) u59 59),Z3449,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1487 85),(R u114 Z2588 114),Z3724⟩,⟨Z695,(R (R Z1735 u33 33) u50 50),(R u120 Z2888 120),(R (R Z3938 u12 12) u76 76)⟩,⟨Z989,(R u37 Z1969 37),(R u64 Z3162 64),Z989⟩,⟨(R Z1206 u56 56),(R Z2273 u76 76),Z3506,(R Z1206 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z1524,Z2644,Z3769⟩,⟨(R Z775 u111 111),Z1775,(R u121 Z2930 121),Z3978⟩,⟨(R u21 Z1050 21),(R u120 Z2051 120),(R u127 (R Z3263 u111 111) 127),(R u21 Z1050 21)⟩,⟨(R u57 Z1248 57),Z2341,Z3564,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1366 u28 28) u59 59),Z2374,Z3639⟩,⟨Z524,Z1565,(R u114 Z2689 114),Z3863⟩,⟨(R Z826 u76 76),Z1865,(R u121 Z2979 121),Z4058⟩,⟨(R u85 Z1108 85),Z2154,Z3375,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1442 92),(R Z2457 u44 44),Z3670⟩,⟨(R Z644 u5 5),Z1606,Z2806,(R (R Z3918 u12 12) u76 76)⟩,⟨Z943,(R u101 Z1932 101),Z3105,Z4126⟩,⟨(R u85 Z1157 85),Z2250,Z3469,(R u85 Z1157 85)⟩⟩,⟨⟨Z320,Z1503,(R u114 Z2592 114),Z3749⟩,⟨Z723,(R u114 Z1752 114),(R (R u120 Z2907 120) u128 128),Z3946⟩,⟨(R Z1011 u28 28),(R u101 Z1985 101),Z3194,(R Z1011 u28 28)⟩,⟨(R u120 Z1218 120),(R u37 Z2287 37),Z3519,(R u120 Z1218 120)⟩⟩,⟨⟨Z459,Z1536,Z2655,Z3786⟩,⟨Z785,Z1796,(R u121 Z2934 121),Z4022⟩,⟨(R u85 Z1066 85),(R u120 Z2057 120),(R u64 Z3283 64),(R u85 Z1066 85)⟩,⟨Z1296,Z2347,Z3574,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1314 u28 28) u58 58),Z2359,Z3601⟩,⟨Z479,Z1544,(R u114 Z2675 114),Z3810⟩,⟨Z793,Z1818,(R u121 Z2939 121),Z4035⟩,⟨(R u21 Z1079 21),(R u121 Z2096 121),Z3321,(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1421 92),Z2380,Z3647⟩,⟨Z531,(R Z1578 u63 63),Z2753,Z3871⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1875 37),(R u121 Z3027 121),Z4070⟩,⟨Z1129,Z2168,Z3408,Z1129⟩⟩,⟨⟨Z160,(R u21 Z1452 21),(R (R Z2485 u111 111) u128 128),Z3710⟩,⟨Z660,Z1640,(R u120 Z2838 120),(R (R Z3925 u12 12) u76 76)⟩,⟨Z956,(R u101 Z1938 101),(R u127 (R u121 Z3132 121) 127),Z4151⟩,⟨Z1182,Z2257,Z3489,Z1182⟩⟩,⟨⟨Z377,Z1512,(R Z2616 u59 59),Z3758⟩,⟨Z736,(R u114 Z1758 114),(R u57 Z2923 57),Z3964⟩,⟨(R u92 Z1020 92),Z2029,(R Z3208 u128 128),(R u92 Z1020 92)⟩,⟨(R u120 Z1226 120),(R Z2325 u111 111),Z3534,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1341,Z2366,Z3613⟩,⟨Z495,Z1551,(R u120 Z2680 120),Z3825⟩,⟨Z806,(R Z1842 u44 44),(R u121 Z2943 121),Z4047⟩,⟨(R u21 Z1083 21),(R u121 Z2109 121),Z3327,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1427 92),Z2389,Z3656⟩,⟨Z554,(R u127 Z1589 127),(R u120 (R u114 Z2792 114) 120),Z3876⟩,⟨(R u114 Z927 114),(R u101 Z1895 101),(R u127 (R u121 Z3037 121) 127),Z4105⟩,⟨(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3427,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z188 u76 76),(R u21 Z1467 21),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3718⟩,⟨Z684,Z1712,(R u120 Z2842 120),(R (R Z3931 u12 12) u76 76)⟩,⟨Z971,(R u37 Z1959 37),(R u127 (R u121 Z3144 121) 127),Z971⟩,⟨Z1194,Z2266,Z3500,Z1194⟩⟩,⟨⟨Z401,Z1518,Z2639,Z3764⟩,⟨Z745,Z1771,(R u57 Z2927 57),Z3970⟩,⟨Z1038,(R u120 Z2045 120),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z1038⟩,⟨(R u57 Z1239 57),Z2336,Z3546,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1363 u28 28) u59 59),Z2371,Z3632⟩,⟨(R Z506 u76 76),Z1558,(R u120 (R u114 Z2686 114) 120),Z3858⟩,⟨Z817,Z1851,(R u121 Z2975 121),Z4054⟩,⟨(R u85 Z1104 85),(R (R Z2140 u44 44) u58 58),Z3341,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1435 92),Z2435,Z3665⟩,⟨Z621,(R u127 Z1598 127),(R u114 Z2796 114),(R (R Z3895 u12 12) u76 76)⟩,⟨Z936,(R u37 Z1910 37),Z3052,Z4114⟩,⟨(R u21 Z1144 21),(R Z2217 u111 111),Z3456,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1496,(R u114 Z2589 114),Z3742⟩,⟨Z697,Z1749,(R u120 Z2889 120),Z3940⟩,⟨Z990,(R u37 Z1971 37),Z3168,Z990⟩,⟨Z1213,Z2276,Z3508,Z1213⟩⟩,⟨⟨Z429,Z1529,Z2645,Z3773⟩,⟨Z777,Z1782,(R u121 Z2931 121),Z3979⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2053 120),(R u64 Z3276 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1251 57),Z2342,Z3569,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1367 u59 59),Z2375,Z3641⟩,⟨Z525,Z1570,(R u120 Z2690 120),Z3864⟩,⟨Z883,Z1867,(R u121 (R u114 Z2980 114) 121),Z4062⟩,⟨(R u85 Z1109 85),Z2164,Z3384,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R Z1444 u76 76) 92),Z2472,Z3689⟩,⟨Z647,(R u64 Z1621 64),Z2825,(R (R Z3919 u12 12) u76 76)⟩,⟨Z944,(R u101 Z1933 101),(R u57 Z3111 57),Z4130⟩,⟨(R u85 Z1166 85),Z2251,Z3470,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1506,(R u114 Z2593 114),Z3752⟩,⟨Z724,Z1753,(R u120 Z2908 120),Z3949⟩,⟨(R Z1013 u28 28),(R u101 Z1987 101),Z3204,(R Z1013 u28 28)⟩,⟨Z1219,(R u37 Z2290 37),Z3521,Z1219⟩⟩,⟨⟨Z466,Z1539,Z2656,Z3787⟩,⟨Z786,Z1797,(R u121 Z2935 121),Z4025⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2067 57),(R u64 (R (R Z3288 u56 56) u63 63) 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1305,Z2348,Z3577,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u92 Z1325 92),Z2361,Z3604⟩,⟨(R Z480 u12 12),Z1545,(R u114 Z2676 114),Z3813⟩,⟨(R Z798 u12 12),Z1819,(R u121 Z2940 121),Z4038⟩,⟨(R u21 Z1080 21),(R u121 Z2100 121),Z3322,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1422 92),Z2383,Z3651⟩,⟨Z532,(R u127 Z1583 127),(R (R (R Z2776 u50 50) u53 53) u56 56),Z3872⟩,⟨(R u114 Z922 114),(R u37 Z1879 37),(R u121 Z3028 121),Z4072⟩,⟨(R u21 Z1130 21),Z2169,Z3412,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z163 u12 12),(R u21 Z1456 21),(R (R Z2486 u111 111) u128 128),Z3713⟩,⟨(R Z670 u69 69),(R u92 Z1643 92),(R u120 Z2839 120),(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z959 u17 17),(R u101 Z1939 101),(R u121 Z3137 121),Z4152⟩,⟨Z1187,Z2260,Z3491,Z1187⟩⟩,⟨⟨Z378,Z1513,(R Z2618 u59 59),Z3759⟩,⟨Z741,(R Z1760 u97 97),(R u57 Z2924 57),Z3965⟩,⟨Z1027,(R Z2035 u56 56),(R Z3210 u128 128),Z1027⟩,⟨(R u120 Z1228 120),Z2329,Z3539,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1353,Z2367,Z3615⟩,⟨Z503,Z1553,Z2683,Z3830⟩,⟨Z807,(R Z1843 u44 44),(R u121 Z2945 121),Z4048⟩,⟨(R u21 Z1086 21),Z2117,Z3328,(R u21 Z1086 21)⟩⟩,⟨⟨(R u1 Z101 1),(R u92 Z1429 92),Z2395,Z3658⟩,⟨Z557,(R u127 Z1592 127),(R u120 Z2793 120),Z3879⟩,⟨(R u114 Z928 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u127 (R u121 Z3038 121) 127),Z4107⟩,⟨(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3445,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z191 u76 76),(R u85 Z1475 85),(R u121 (R u114 Z2516 114) 121),Z3721⟩,⟨Z690,Z1723,(R u127 Z2849 127),(R (R Z3933 u12 12) u76 76)⟩,⟨(R Z983 u81 81),(R u37 Z1960 37),Z3158,(R Z983 u81 81)⟩,⟨Z1199,(R Z2271 u76 76),Z3501,Z1199⟩⟩,⟨⟨Z405,Z1519,Z2641,Z3765⟩,⟨Z748,Z1773,(R u57 Z2928 57),Z3972⟩,⟨(R u21 Z1044 21),Z2048,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R u21 Z1044 21)⟩,⟨(R u57 Z1242 57),Z2339,Z3547,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1364 u28 28) u59 59),Z2372,Z3635⟩,⟨(R Z509 u76 76),Z1559,(R u114 Z2687 114),Z3859⟩,⟨Z818,Z1855,(R u121 (R u114 Z2977 114) 121),Z4055⟩,⟨(R u85 Z1106 85),(R (R Z2141 u44 44) u58 58),Z3351,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1438 92),(R u64 Z2438 64),Z3666⟩,⟨(R Z642 u5 5),(R u127 Z1599 127),(R u114 Z2797 114),Z3903⟩,⟨Z941,(R u37 Z1911 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4117⟩,⟨Z1154,(R Z2219 u111 111),Z3458,Z1154⟩⟩,⟨⟨Z287,Z1500,(R u114 Z2590 114),Z3745⟩,⟨Z718,(R u114 Z1750 114),(R u120 Z2891 120),Z3943⟩,⟨Z992,(R u37 Z1972 37),(R u64 Z3174 64),Z992⟩,⟨(R u120 Z1215 120),(R u37 Z2278 37),Z3515,(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1530,Z2646,Z3774⟩,⟨Z780,Z1785,(R u121 Z2932 121),Z4017⟩,⟨(R u85 Z1060 85),(R u120 Z2054 120),(R u64 Z3277 64),(R u85 Z1060 85)⟩,⟨Z1288,Z2345,Z3570,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z1372 92),Z2376,Z3642⟩,⟨Z528,(R Z1575 u63 63),(R u120 Z2691 120),Z3866⟩,⟨Z894,Z1868,(R u121 (R u114 Z2981 114) 121),Z4063⟩,⟨(R u85 Z1110 85),Z2165,Z3385,(R u85 Z1110 85)⟩⟩,⟨⟨Z141,(R u92 (R Z1445 u76 76) 92),Z2474,Z3690⟩,⟨Z648,(R u64 Z1626 64),(R (R (R Z2827 u53 53) u56 56) u63 63),(R (R Z3922 u12 12) u76 76)⟩,⟨Z945,(R u101 Z1934 101),(R u57 Z3112 57),Z4134⟩,⟨(R u85 Z1168 85),Z2252,Z3471,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1507,Z2604,Z3754⟩,⟨Z730,(R u114 Z1754 114),(R (R u120 Z2909 120) u128 128),Z3954⟩,⟨(R Z1014 u28 28),(R u101 Z1996 101),(R Z3205 u128 128),(R Z1014 u28 28)⟩,⟨(R u120 Z1221 120),(R u37 Z2296 37),Z3524,(R u120 Z1221 120)⟩⟩,⟨⟨Z469,Z1540,Z2657,Z3789⟩,⟨Z787,Z1798,(R u121 Z2936 121),Z4027⟩,⟨Z1076,(R u57 Z2070 57),Z3317,Z1076⟩,⟨(R (R Z1310 u28 28) u58 58),Z2353,Z3578,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
