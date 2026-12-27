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
private def s1885779 : Store4 := (node (node (node (node (node (lf 57349) (lf 1712209) (lf 3211601) (lf 57349)) (node (lf 14362591383) (lf 105181121531399715726917660) (lf 1474612) (lf 14362591383)) (node (lf 91277957943850287122137102) (lf 201218077605934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 35738221944865) (lf 3162371) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 4899086345) (lf 14698602707) (lf 3277151) (lf 4899086345)) (node (lf 52231030448159) (lf 52232641437727) (lf 109963242962996) (lf 52231030448159)) (node (lf 1387141674136125460) (lf 2056439) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 116561924391109) (lf 3408153) (lf 116561924391109) (lf 116561924391109))) (node (node (lf 82209907429036952849055752) (lf 1540282755446259734) (lf 3408249) (lf 82209907429036952849055752)) (node (lf 123705863954577) (lf 16376463556) (lf 138553498501216) (lf 123705863954577)) (node (lf 16711590057) (lf 16712130743) (lf 16711590057) (lf 16711590057)) (node (lf 12101532526851584983048) (lf 3244331) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 14228553877) (lf 1117012018962530504) (lf 123154966773776) (lf 14228553877)) (node (lf 1384489) (lf 1908967) (lf 1384489) (lf 1384489)) (node (lf 106115557138589) (lf 8389500989) (lf 106115557138589) (lf 106115557138589)) (node (lf 6241755205) (lf 3350935) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 4630618117) (lf 15101206735) (lf 3424597) (lf 4630618117)) (node (lf 153933104447496) (lf 123709890928845) (lf 1736788) (lf 153933104447496)) (node (lf 26941055115281) (lf 15906513073) (lf 26941055115281) (lf 26941055115281)) (node (lf 12953575585) (lf 3252619) (lf 12953575585) (lf 12953575585))) (node (node (lf 13423149193) (lf 1531274456545771540) (lf 3514795) (lf 13423149193)) (node (lf 2214846481) (lf 53332690051105) (lf 109963377180726) (lf 2214846481)) (node (lf 1499191) (lf 2040053) (lf 1499191) (lf 1499191)) (node (lf 47833655336967) (lf 3244315) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 1220629) (lf 1108004270018969750) (lf 3187075) (lf 1220629)) (node (lf 123708011454621) (lf 56631493189671) (lf 123708011454621) (lf 123708011454621)) (node (lf 136352328237224) (lf 16577781975) (lf 136352328237224) (lf 136352328237224)) (node (lf 8560226109437932765320) (lf 3309875) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 5838659603) (lf 6376087635) (lf 98966515908636) (lf 5838659603)) (node (lf 127555161366664) (lf 2040041) (lf 127555161366664) (lf 127555161366664)) (node (lf 1564735) (lf 1139548161054703804) (lf 1564735) (lf 1564735)) (node (lf 14832738501) (lf 3342661) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 4764917767) (lf 15101206673) (lf 3359063) (lf 4764917767)) (node (lf 10404369013426501148690) (lf 123709890863261) (lf 2031736) (lf 10404369013426501148690)) (node (lf 12953460881) (lf 1007667) (lf 12953460881) (lf 12953460881)) (node (lf 1613893) (lf 3547567) (lf 1613893) (lf 1613893))) (node (node (lf 13691486349) (lf 9003002018649834406084) (lf 3457383) (lf 13691486349)) (node (lf 6509830173) (lf 123709823844560) (lf 109964048269376) (lf 6509830173)) (node (lf 135252682399894) (lf 16980549845) (lf 135252682399894) (lf 135252682399894)) (node (lf 12027736546106405347334) (lf 3326241) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 5704491029) (lf 136903762043093) (lf 3416479) (lf 5704491029)) (node (lf 1315075283132653572) (lf 1108016365787996358) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 4228341787) (lf 25233924200) (lf 4228341787) (lf 4228341787)) (node (lf 745549) (lf 3522869) (lf 745549) (lf 745549))) (node (node (lf 3691175943) (lf 68725718605909) (lf 1294366) (lf 3691175943)) (node (lf 3288703013) (lf 16712016041) (lf 3288703013) (lf 3288703013)) (node (lf 11732412989545260630046) (lf 16779231470) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 5436465223) (lf 3162443) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 4899020807) (lf 5704933395) (lf 3244381) (lf 4899020807)) (node (lf 85835946946058649289785356) (lf 53332690034775) (lf 105564391079976) (lf 85835946946058649289785356)) (node (lf 3959873587) (lf 1666398938913718322) (lf 3959873587) (lf 3959873587)) (node (lf 1459208065542299652) (lf 3211535) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 1187857) (lf 52232641372183) (lf 3482023) (lf 1187857)) (node (lf 87046201075363972919820304) (lf 23757373539) (lf 117661166649416) (lf 87046201075363972919820304)) (node (lf 16711688375) (lf 16443416757) (lf 16711688375) (lf 16711688375)) (node (lf 126458200129735) (lf 3211559) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 46732801122309) (lf 123709622493385) (lf 1179664) (lf 46732801122309)) (node (lf 56628540203047) (lf 66527500755017) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311925) (lf 2072827) (lf 68723839311925) (lf 68723839311925)) (node (lf 14631420108) (lf 3522871) (lf 14631420108) (lf 14631420108))) (node (node (lf 47832447049751) (lf 53332555767837) (lf 105563719991326) (lf 47832447049751)) (node (lf 7315234853) (lf 2072813) (lf 7315234853) (lf 7315234853)) (node (lf 12819292319) (lf 8389599329) (lf 12819292319) (lf 12819292319)) (node (lf 6375989263) (lf 3293515) (lf 6375989263) (lf 6375989263))))) (node (node (node (node (lf 141838207991812) (lf 12396644407632502292496) (lf 3260753) (lf 141838207991812)) (node (lf 2214780949) (lf 123709890978005) (lf 1490998) (lf 2214780949)) (node (lf 1450033) (lf 1958119) (lf 1450033) (lf 1450033)) (node (lf 4362477601) (lf 3187075) (lf 4362477601) (lf 4362477601))) (node (node (lf 4899282953) (lf 1744981) (lf 3318163) (lf 4899282953)) (node (lf 855771900802154638) (lf 12913153249393756454942) (lf 123157382692916) (lf 855771900802154638)) (node (lf 1387137825643986964) (lf 2023635) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1630279) (lf 3490073) (lf 1630279) (lf 1630279))) (node (node (lf 7674638256168252850312) (lf 1108004270019068102) (lf 3449251) (lf 7674638256168252850312)) (node (lf 123708011454623) (lf 16376496324) (lf 138553901154406) (lf 123708011454623)) (node (lf 16711688361) (lf 2023655) (lf 16711688361) (lf 16711688361)) (node (lf 12101532530700077023240) (lf 3260715) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 1237015) (lf 1794139) (lf 138548129792016) (lf 1237015)) (node (lf 10920940888539839889416) (lf 16712016103) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 139101174472885) (lf 8389369917) (lf 139101174472885) (lf 139101174472885)) (node (lf 5167947789) (lf 3522881) (lf 5167947789) (lf 5167947789)))) (node (node (node (lf 4630814725) (lf 14027432137) (lf 3473749) (lf 4630814725)) (node (lf 153933775552520) (lf 139103322218709) (lf 1753174) (lf 153933775552520)) (node (lf 35737416605713) (lf 130857723101360) (lf 35737416605713) (lf 35737416605713)) (node (lf 106115691323553) (lf 3293443) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 1155085) (lf 1531270608053633044) (lf 3309923) (lf 1155085)) (node (lf 4362346527) (lf 6510338081) (lf 123157516910646) (lf 4362346527)) (node (lf 1396149973036711958) (lf 16712114389) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 56629748359175) (lf 3326235) (lf 56629748359175) (lf 56629748359175))) (node (node (lf 5704425491) (lf 1108003719927611542) (lf 3219847) (lf 5704425491)) (node (lf 123708011454609) (lf 13208364209916567371846) (lf 123708011454609) (lf 123708011454609)) (node (lf 136352328220840) (lf 16577781943) (lf 136352328220840) (lf 136352328220840)) (node (lf 8560262138234951729288) (lf 3375413) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 2080563207) (lf 8255168603) (lf 100066027552796) (lf 2080563207)) (node (lf 385069) (lf 1908937) (lf 385069) (lf 385069)) (node (lf 35738356211743) (lf 1139548161054572732) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906480325) (lf 3211591) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 4765048839) (lf 1728595) (lf 3473751) (lf 4765048839)) (node (lf 1286173) (lf 139103322218653) (lf 2064508) (lf 1286173)) (node (lf 3691421747) (lf 811091) (lf 3691421747) (lf 3691421747)) (node (lf 46734412161093) (lf 3383707) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 9961593105864873598982) (lf 9003002018649834406036) (lf 3539303) (lf 9961593105864873598982)) (node (lf 4362346513) (lf 123709823844512) (lf 123158187999296) (lf 4362346513)) (node (lf 12953510069) (lf 16980549813) (lf 12953510069) (lf 12953510069)) (node (lf 118211393167559) (lf 3309861) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 5704425477) (lf 123709622509769) (lf 3441021) (lf 5704425477)) (node (lf 1315079681447600132) (lf 135255904026855) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1548349) (lf 1121531563521933528) (lf 1548349) (lf 1548349)) (node (lf 745551) (lf 3359031) (lf 745551) (lf 745551))) (node (node (lf 5838659591) (lf 51133398294557) (lf 92369580261406) (lf 5838659591)) (node (lf 4094042157) (lf 15638012073) (lf 4094042157) (lf 4094042157)) (node (lf 106115691372703) (lf 16779231422) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376005711) (lf 3195211) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 2751537157) (lf 5839151123) (lf 3277149) (lf 2751537157)) (node (lf 85837127663780156267462668) (lf 53332690001999) (lf 123156577386536) (lf 85837127663780156267462668)) (node (lf 3691405331) (lf 2023669) (lf 3691405331) (lf 3691405331)) (node (lf 13758963909) (lf 3522833) (lf 13758963909) (lf 13758963909))) (node (node (lf 44533509529617) (lf 1540282755446358086) (lf 3359091) (lf 44533509529617)) (node (lf 106113677910173) (lf 15906709701) (lf 123158724870216) (lf 106113677910173)) (node (lf 16711606441) (lf 2040055) (lf 16711606441) (lf 16711606441)) (node (lf 1646665) (lf 3522857) (lf 1646665) (lf 1646665))) (node (node (lf 117110136348821) (lf 136904298930389) (lf 98965710602256) (lf 117110136348821)) (node (lf 10847144907794660253702) (lf 66527500754985) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 33538661785629) (lf 16980599003) (lf 33538661785629) (lf 33538661785629)) (node (lf 1679437) (lf 3277117) (lf 1679437) (lf 1679437))) (node (node (lf 47832446984199) (lf 68725718556749) (lf 123155906297886) (lf 47832446984199)) (node (lf 3288719399) (lf 1941709) (lf 3288719399) (lf 3288719399)) (node (lf 1581121) (lf 8389599297) (lf 1581121) (lf 1581121)) (node (lf 14027448519) (lf 3342667) (lf 14027448519) (lf 14027448519))))) (node (node (node (node (lf 872488965) (lf 12396644407632502259728) (lf 3375445) (lf 872488965)) (node (lf 1543675913) (lf 139103322218715) (lf 1572928) (lf 1543675913)) (node (lf 26941189333009) (lf 1958095) (lf 26941189333009) (lf 26941189333009)) (node (lf 11806208975238779502624) (lf 3195139) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 110512261177481) (lf 51132995510293) (lf 3342687) (lf 110512261177481)) (node (lf 1318945) (lf 1843297) (lf 138550545711156) (lf 1318945)) (node (lf 1387141674136010772) (lf 2056403) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 47834058006599) (lf 3522841) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 7674638256168252833928) (lf 972895731106496662) (lf 3506553) (lf 7674638256168252833928)) (node (lf 106113677893777) (lf 57731273482311) (lf 106113677893777) (lf 106113677893777)) (node (lf 105565331554472) (lf 2023639) (lf 105565331554472) (lf 105565331554472)) (node (lf 12101532530700077006856) (lf 3309867) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 2080563219) (lf 6376104027) (lf 86871887822876) (lf 2080563219)) (node (lf 10920940892388331929608) (lf 15638257833) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 139101174472861) (lf 14020088513050138345532) (lf 139101174472861) (lf 139101174472861)) (node (lf 100344827939109294114897932) (lf 3547567) (lf 100344827939109294114897932) (lf 100344827939109294114897932)))) (node (node (node (lf 2617319431) (lf 15101206729) (lf 3490133) (lf 2617319431)) (node (lf 153933775536136) (lf 123709890928797) (lf 1835104) (lf 153933775536136)) (node (lf 35737416572945) (lf 130857454665904) (lf 35737416572945) (lf 35737416572945)) (node (lf 12953559201) (lf 3326211) (lf 12953559201) (lf 12953559201))) (node (node (lf 9887797121270329483268) (lf 1531274456545656852) (lf 3342691) (lf 9887797121270329483268)) (node (lf 2214830097) (lf 6510321697) (lf 126456051843126) (lf 2214830097)) (node (lf 1396146124410372118) (lf 16712114357) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 56630687948871) (lf 3522845) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 46732801122323) (lf 123709622509781) (lf 3342715) (lf 46732801122323)) (node (lf 864779649745649808) (lf 13208364209916567371814) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4228358203) (lf 16577650871) (lf 4228358203) (lf 4228358203)) (node (lf 8560262142083443753096) (lf 3391797) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 3691241495) (lf 1810525) (lf 105563585773596) (lf 3691241495)) (node (lf 483373) (lf 1908905) (lf 483373) (lf 483373)) (node (lf 34638576148511) (lf 1139548160517701820) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832738445) (lf 3342663) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 1122313) (lf 5839167571) (lf 3490135) (lf 1122313)) (node (lf 51131384569883) (lf 139103053717709) (lf 98967321215016) (lf 51131384569883)) (node (lf 3959857203) (lf 811059) (lf 3959857203) (lf 3959857203)) (node (lf 46734143692805) (lf 3178765) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 13825605775) (lf 9002984002601856041108) (lf 3285391) (lf 13825605775)) (node (lf 6509830161) (lf 123709823778976) (lf 138551351017536) (lf 6509830161)) (node (lf 12282405033) (lf 2007253) (lf 12282405033) (lf 12282405033)) (node (lf 127008023060679) (lf 3326245) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 5704687637) (lf 136904298930391) (lf 3383707) (lf 5704687637)) (node (lf 30239724216359) (lf 135255501365446) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738221977645) (lf 8389615675) (lf 35738221977645) (lf 35738221977645)) (node (lf 181425459019852) (lf 3408183) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 5838921751) (lf 53332555767885) (lf 98966650126366) (lf 5838921751)) (node (lf 4094009381) (lf 16712016073) (lf 4094009381) (lf 4094009381)) (node (lf 12953575607) (lf 16779165886) (lf 12953575607) (lf 12953575607)) (node (lf 6375989319) (lf 3244363) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 4899020805) (lf 14430150867) (lf 3342685) (lf 4899020805)) (node (lf 8117414157133615890572) (lf 53332690001951) (lf 100067638165556) (lf 8117414157133615890572)) (node (lf 11289668611578937106450) (lf 2056437) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14295834821) (lf 3490067) (lf 14295834821) (lf 14295834821))) (node (node (lf 82209907356971112272592904) (lf 1540282755446358038) (lf 3252619) (lf 82209907356971112272592904)) (node (lf 123705863954589) (lf 16376496360) (lf 138551887888456) (lf 123705863954589)) (node (lf 12953493673) (lf 16712130791) (lf 12953493673) (lf 12953493673)) (node (lf 44535120453701) (lf 3162411) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 12080873621) (lf 136904298930377) (lf 100065222246416) (lf 12080873621)) (node (lf 10847144912192706764806) (lf 57731273269289) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 68723570810909) (lf 2056411) (lf 68723570810909) (lf 68723570810909)) (node (lf 5436448837) (lf 3326269) (lf 5436448837) (lf 5436448837))) (node (node (lf 118209782210711) (lf 51132995575837) (lf 138549069316126) (lf 118209782210711)) (node (lf 4228243495) (lf 16980484301) (lf 4228243495) (lf 4228243495)) (node (lf 35738356260897) (lf 8389402689) (lf 35738356260897) (lf 35738356260897)) (node (lf 16040714439) (lf 3457357) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 4630585349) (lf 14027448521) (lf 3391829) (lf 4630585349)) (node (lf 153933775552532) (lf 123709890977949) (lf 1638472) (lf 153933775552532)) (node (lf 35737416622097) (lf 15906709713) (lf 35737416622097) (lf 35737416622097)) (node (lf 12953575613) (lf 3227907) (lf 12953575613) (lf 12953575613))) (node (node (lf 13422952585) (lf 1531274456545771588) (lf 3490145) (lf 13422952585)) (node (lf 2214846493) (lf 6510338141) (lf 105565330604086) (lf 2214846493)) (node (lf 134153036538004) (lf 137455464251602) (lf 134153036538004) (lf 134153036538004)) (node (lf 56630687899719) (lf 3195163) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 82814444134824463330082835) (lf 1108004270019068054) (lf 3539321) (lf 82814444134824463330082835)) (node (lf 123705863938193) (lf 57731273252903) (lf 123705863938193) (lf 123705863938193)) (node (lf 136351657132200) (lf 2023607) (lf 136351657132200) (lf 136351657132200)) (node (lf 8560262142083443769540) (lf 3522863) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 3691175955) (lf 8255152219) (lf 1277980) (lf 3691175955)) (node (lf 10920940892388331913224) (lf 15638257865) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 139100905971869) (lf 1139548161054703836) (lf 139100905971869) (lf 139100905971869)) (node (lf 14027432133) (lf 3178821) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 4764803079) (lf 123709085524113) (lf 3539285) (lf 4764803079)) (node (lf 10404369013426501156891) (lf 139103322218701) (lf 1884262) (lf 10404369013426501156891)) (node (lf 12953460905) (lf 129757943038128) (lf 12953460905) (lf 12953460905)) (node (lf 869299194305052832) (lf 3350935) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 9887797121271134789636) (lf 121510599237829) (lf 3359079) (lf 9887797121271134789636)) (node (lf 4362346525) (lf 12986944728738600452128) (lf 138550679928886) (lf 4362346525)) (node (lf 1396149973036613654) (lf 2072821) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 56630687883271) (lf 3211553) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 3557007381) (lf 119311441764553) (lf 3391869) (lf 3557007381)) (node (lf 29140078370853) (lf 13208337187768711561254) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094124083) (lf 2039929) (lf 4094124083) (lf 4094124083)) (node (lf 647245) (lf 3506485) (lf 647245) (lf 647245))) (node (node (lf 5838725143) (lf 53332555817045) (lf 138548935098396) (lf 5838725143)) (node (lf 163831125229612) (lf 16712016073) (lf 163831125229612) (lf 163831125229612)) (node (lf 34638307647519) (lf 1139544861982818492) (lf 34638307647519) (lf 34638307647519)) (node (lf 1695823) (lf 3490121) (lf 1695823) (lf 1695823)))) (node (node (node (lf 2751537159) (lf 6107603027) (lf 3178845) (lf 2751537159)) (node (lf 51131384602653) (lf 139103053717661) (lf 100066832859176) (lf 51131384602653)) (node (lf 3557187603) (lf 679987) (lf 3557187603) (lf 3557187603)) (node (lf 46734412128261) (lf 3244301) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 13825720463) (lf 1761367) (lf 3342703) (lf 13825720463)) (node (lf 6510092321) (lf 123709555343520) (lf 116561655005256) (lf 6510092321)) (node (lf 12953510057) (lf 2007221) (lf 12953510057) (lf 12953510057)) (node (lf 126457663258823) (lf 3162407) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 46732801187861) (lf 136903762043081) (lf 86871082516496) (lf 46732801187861)) (node (lf 56628540153895) (lf 1908841) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738221977629) (lf 1702428837122097210) (lf 35738221977629) (lf 35738221977629)) (node (lf 1695949) (lf 3506487) (lf 1695949) (lf 1695949))) (node (node (lf 47832446984211) (lf 68725987057749) (lf 100066161770526) (lf 47832446984211)) (node (lf 3020201997) (lf 1941613) (lf 3020201997) (lf 3020201997)) (node (lf 12953575583) (lf 16510730430) (lf 12953575583) (lf 12953575583)) (node (lf 7449862223) (lf 3260747) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 2751602697) (lf 14698586323) (lf 3211615) (lf 2751602697)) (node (lf 52229017165847) (lf 52232909938719) (lf 105565196386356) (lf 52229017165847)) (node (lf 1482805) (lf 2007251) (lf 1482805) (lf 1482805)) (node (lf 14295867589) (lf 3375385) (lf 14295867589) (lf 14295867589))) (node (node (lf 82209907429028706310520840) (lf 1540278906820018198) (lf 3375481) (lf 82209907429028706310520840)) (node (lf 106113677910161) (lf 15839592644) (lf 126458870415456) (lf 106113677910161)) (node (lf 16711688373) (lf 16712130775) (lf 16711688373) (lf 16711688373)) (node (lf 40136939708425) (lf 3195179) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 14228357269) (lf 1117015867454570708) (lf 105562780467216) (lf 14228357269)) (node (lf 10847144912193109417990) (lf 66527500509225) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 95509714830349899919622172) (lf 2072701) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6241787981) (lf 3211583) (lf 6241787981) (lf 6241787981))) (node (node (lf 12215107735) (lf 68725718556701) (lf 1376296) (lf 12215107735)) (node (lf 3154436111) (lf 16980484301) (lf 3154436111) (lf 3154436111)) (node (lf 4362592289) (lf 8120967233) (lf 4362592289) (lf 4362592289)) (node (lf 16040714383) (lf 3178833) (lf 16040714383) (lf 16040714383))))))
set_option maxRecDepth 65536 in
private def p1885779 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb2262c2150479 0x4821b6c36f063a 0x131e089836f80aa 0x1042264c3450485) (w 0x11541e944cb88aa 0x113a1cfc39f07a7 0x1d4043444f88a2 0xc8c1928370899b)) (q (w 0x134617c8366899f 0x1e4269c1130255 0xcc41ac836689ab 0x136610a822889af) (w 0x92226dc345048d 0x6cc122c2450646 0x137602781208493 0x130425a80c308f9))) (q (q (w 0x13861ac836a89bf 0x104620884550809 0x58c270c33309c1 0xe4c21d831889c7) (w 0xe4e19583528633 0x104e21884390825 0x101a1e5c3d30795 0xbcc258440788a2)) (q (w 0x10a421344318932 0x10262218408884f 0x48a1d3c44b074d 0xbe41b6443b8226) (w 0xf1421183f88887 0x11021fcc0ef03aa 0x8ca272c3cd08a2 0x5dc05144e7843a)))) (q (q (q (w 0x59c199836a8147 0x103421483ce86d7 0x10362038440879f 0xac2217c455085d) (w 0xf140774455851e 0xdae149836a878b 0xb02051c0c30145 0xd641b844e9833a)) (q (w 0x10f621e838689d7 0xfd21e0c0030782 0x10f60ea8003087a 0x10521c6c38f0719) (w 0x10561eb838f8852 0xf9e1c183e70331 0xc9a276c1d507e2 0xca41a944ef86b6))) (q (q (w 0xcac128835289e3 0x105620a812c84a3 0xe921f7c42907dd 0x102422943a58722) (w 0xe241c380028813 0xe261c883ba870f 0xf421ddc39107b1 0xf0407743918722)) (q (w 0xf461fa81d48783 0xe821ecc2f90579 0x48a1e6c3cd08a2 0x101c1d043f580aa) (w 0xe0c1c080028743 0xc1f383808707 0xf9e20a823e8703 0x105611483a1010d))))) (q (q (q (q (w 0xaf21e5c3cb0241 0x13620f5c2c103d6 0x114e028845184fe 0xdca26cc27f0451) (w 0x13d61a684f382ea 0x104626284110451 0x8a2204c40906c9 0xbe41b4440d881a)) (q (w 0xe361c6800286d3 0xb5227bc34305a5 0xf8a27cc2e10692 0xa2c11943e387ca) (w 0x136602b84d88467 0xdda208c2150821 0xd2190c3750642 0x94c124403583fe))) (q (q (w 0x94619f82508493 0xb0a1bac33509d1 0xe2c0014377865e 0xe1c280028717) (w 0x3ba023c39d008d 0xefc0774385877a 0x3be1e180ee873b 0x472080c3c70201)) (q (w 0xfc40ea411d8792 0xefe1f981d4877b 0x7521e1c3f703a9 0xff40f241d587f6) (w 0xf1e21682b883cb 0xd5a15cc42b0571 0x10e40f24357889a 0xe8e21483a283cb)))) (q (q (q (w 0xeb2023c429008d 0xf941cd43ad87ca 0x4061f281008737 0xe121dbc449076d) (w 0x11241de43858892 0xe2258002877b 0xefa1cec44b0739 0x10d420143bf8896)) (q (w 0x3be21a80ee8793 0xe2a1e1c4350785 0xf841da438b8846 0xeae1f083aa876b) (w 0xec21eec3e107b9 0x4541e043b187c2 0xd2c16a4117822e 0xf8627281208697))) (q (q (w 0x90410d81a9070d 0x85c21e421b847a 0xe8411642418432 0x9e4028808d0743) (w 0xfc61ac837287cb 0x4aa1e0c1190781 0xfde03383f38236 0xfee0ba817708ed)) (q (w 0x1960258065010d 0x22a1fec177031d 0x115a035c01700d6 0xeca062c0c50176) (w 0x108e06984038716 0xfc21ffc3bd07fd 0x2fc1fe43f182f2 0x6c029808c817f)))))) (q (q (q (q (q (w 0x58c0b0846e87fb 0x10ae1d284468853 0xc82216c3510116 0x6d416844358606) (w 0x70a168c30305ce 0xde425a41c38046 0x44422e443986fe 0x112e18284ea8893)) (q (w 0xe1a226c217044d 0x1ae035806507fa 0x4ba219c3bb0865 0x92a1cfc08b073e) (w 0x135a22bc0630346 0xd4a14ac2fd052a 0xd1416844e98676 0x13ee195823485a3))) (q (q (w 0xd6c268c32f09a1 0x13f617d830e86b7 0x73227fc3350469 0xc6c16041cd85d6) (w 0xcf417182d28a03 0x1a4039838c85c7 0xf440ea821b067b 0x104e20982ce8437)) (q (w 0x139a281c21d0461 0xa2c1b644e7849a 0xfdc06c83c08a0b 0xada06cc12f0256) (w 0x8a21e0c253041a 0x8fa134c26504d2 0x44c090450780ea 0xbbe17783528a13)))) (q (q (q (w 0x21a1f2c0b107c9 0xf3c09043a18742 0x132c21f8350879f 0x143610882b48a17) (w 0xdc61a1830306e1 0xc82268c35909a1 0xcbc1b4450f860a 0x144602b812086d3)) (q (w 0xbe4289c16506d9 0xdae1ac836a8a2b 0xd9a119c3310465 0xd4a17ec26d05fa) (w 0xbd4274451785d2 0x146606482b489d3 0xd4a28dc33f09e1 0x145219fc33f04aa))) (q (q (w 0x1541154297852e 0xb8e18182e28a3b 0xd9a28fc19d038d 0xbd428d4367864a) (w 0xba4278425784ae 0x9b426844f18676 0x14860b384428a37 0x148e1ac816706d1)) (q (w 0xc32292c15306d1 0xbac28f4527840e 0x140a103c1b3040e 0x884123419d833a) (w 0x13d61ac84f48a07 0x147e14583310461 0x4c226bc28b09ad 0x49a0bcc34702f2))))) (q (q (q (q (w 0x96c1c9452982ce 0x13402c838c8727 0x45e08b81208a57 0xd2a0cec3350339) (w 0x4c11f42e585ca 0x10fc1dd84cb025a 0xd4203dc07b088e 0x2321a5c0870856)) (q (w 0x84415b442b8856 0x14be16d83508a5b 0x672293c3050a4d 0x44405f419d849e) (w 0x81e1278206817f 0x93e174832907b1 0x14c6137827503a9 0x9821f0c3e106a1))) (q (q (w 0x14ce15982b5041a 0x2221f8c34707e1 0xd1c193453580ea 0xc54091453786b2) (w 0xefc20f82a28a73 0x75413882268a77 0x4b229ec38d0702 0x34a08dc0770236)) (q (w 0x12c211453f81e2 0x224078805300aa 0x3c601180e501c6 0x8f2211c50b0989) (w 0x6c211ec06f053e 0x14c1f6c38d07da 0x1940458087001e 0x14c0cb822a8a83)))) (q (q (q (w 0x6c41f583bf0006 0x28409783f70026 0x101c26585070a82 0x10fc14f83bb074a) (w 0xd4421184470882 0xdba0cbc06f042a 0x2ac04541b1822a 0x100c068429f80de)) (q (w 0xa6c14c83d081a3 0xefe0ab851086df 0x4aa1f5c1930879 0xb4a1fbc11300ea) (w 0x1b409742d385c2 0x154044440381ae 0x150606b80e48a23 0x150e09683170a0d))) (q (q (w 0x21a2a2c153024d 0x9c4226406780ce 0xffe1ff82028a8f 0x150a0e2c0230389) (w 0x3603a800f001a 0x144a047c151011d 0xcbc15e41518526 0x5c03980888a87)) (q (w 0x152e00980e48a93 0x2ae055806f0695 0xcf41c681af047d 0x664132844c835f) (w 0x1192226c3e903aa 0xb32232c46b02f2 0x106c14042cd8602 0x107414043018786))))))) (q (q (q (q (q (q (w 0x8fc11d833d04d2 0x8ac0f0843f0996 0x110420382150452 0x724106825e8787) (w 0xd0c275441b8396 0x74c140454d8606 0x8fc00b854a8a9f 0x12d22a5c33d071a)) (q (w 0x11b22a8c4af0266 0x11e22a9c46b0266 0xd22aac4a707e2 0x28c15a8321041e) (w 0x3ec06f40358186 0xad2051c0e301ce 0x11742558557841e 0xdac25545598952))) (q (q (w 0xdae2aa813308d6 0xf0c20b81f50779 0x8ac0f082690502 0x110420382150452) (w 0xd2c19e8530877b 0x85411482a90536 0xa6e1a88441080e 0xdae14c823d06d5)) (q (w 0x5c11f801301c5 0x3b408e401780e6 0x99c051831901a6 0x69410d83b90766) (w 0xc1c583c70046 0x1a403a833d0702 0x784265823b00e6 0x129c0bc8478823b)))) (q (q (q (w 0x1d42adc0630787 0x11aa2aec42300de 0x60c073455f8a46 0x1586003800b07fa) (w 0x11f22b1c1a70702 0x159e257856582f2 0x4722b1c1e10ac5 0x8ac2ae85630ac2)) (q (w 0xe241d2811f0452 0x8ec2208407088e 0xd4421f84cb042a 0x1576211807300d2) (w 0x37a2b0c26d0885 0x14fc06980e501d6 0x156c21140df8146 0x3d40b881848ab7))) (q (q (w 0x14fc06980ed01d6 0x5e4149847a81d7 0x157c232816709c2 0x3b41bd856681db) (w 0x1574028855b06fe 0x108c037807500c6 0x59e0b1856081db 0x110420382150452)) (q (w 0x69c1c0417186a2 0x8ec0398069023a 0x63a08ec1e10996 0x5ec2a983fb02c2) (w 0x138609984ae88cb 0x40c270845108c9 0x2c1fe80e7014a 0x8ac0b8811d000e))))) (q (q (q (q (w 0xe241d2811f0452 0x1d42208407088e 0x10fc10a842300de 0x544255417186a2) (w 0xe040ee82af05f2 0x4cc2358167044e 0x11142138441080e 0xe2c1d980df034e)) (q (w 0x111c1c480030772 0x132c10a823b023e 0x11da0a8c351087e 0x104099845d017e) (w 0x63a05fc11f0a7e 0x40c019803d018a 0x2fc07180e701f6 0x78c2a983fb02c2))) (q (q (w 0x14f413d822703ba 0x69c0d681510aa2 0xe641dc83b301be 0x20c04280030716) (w 0x5ec0b8805100a6 0x1a4039806f01da 0x854211823b00ea 0x111c1cd8389023e)) (q (w 0x10fc2658441080e 0x7cc0ea403d86a2 0x1a419e83810386 0x60c1e140bf8472) (w 0xff4037807500c6 0x1c1c4800b01ce 0x152411481e1017e 0xf41348447074a)))) (q (q (q (w 0x854115844507de 0x3161a88441080e 0x39c08180a508c9 0x3b61a884470712) (w 0x3b405681330ab1 0xff405282a9018a 0x2fc0ca80070016 0x11141f7807500de)) (q (w 0xe942a4803d04d2 0x8ac0f0826d088e 0x110420382150452 0x6c27640c586a2) (w 0x8fc04481f50046 0x8ac13481e1018a 0x111c1d282150452 0x10fc2658441080e))) (q (q (w 0xf0a062c03d06a2 0x1441b7828106f6 0x105c1c3806f00c6 0x1cc029804b0706) (w 0xa8a076c26500ea 0x99407681cf04ea 0xc20f806f007a 0x1cc06280530096)) (q (w 0x39c086820281db 0x74c0e183c301d6 0x18c05f836f0702 0xf7c1c3823900de) (w 0xc1c583b30802 0x3ae08f807500e6 0xc20f806f0545 0x155421c410d80e6)))))) (q (q (q (q (q (w 0x73c0e8810d06fe 0x854076822701d6 0x101c223838907c6 0xd4422283ef0882) (w 0x1d40258053007a 0x314042808300de 0x2ec064847a81d7 0x10409984488177)) (q (w 0x119404e81030056 0x7cc2a981610176 0x5ec136826503aa 0x3e407a83648057) (w 0x119408180e701a6 0xdac2a985510176 0xac11380bf04d6 0x132c08f821506de))) (q (q (w 0x5ec037807300ea 0x7440e782a28057 0x1544099855e8083 0x5ec015804106f2) (w 0xe1c20f83b301d6 0x10fc001838b071a 0x101c223839b0712 0x11141f78441089e)) (q (w 0x144024803d06a2 0x1cc03a804b00a6 0x314042808300de 0xe3429f80168057) (w 0xa8a00bc3b50a96 0x14c0258017084a 0x7d408f84470712 0x10fc265802b047e)))) (q (q (q (w 0x31401e8265042a 0x8fc0fa853106a2 0x12c0158017007a 0x10fc26580c500a6) (w 0x47c1a884470712 0x4a40a44041842a 0x11b429084b4813b 0x118c06385328177)) (q (w 0xd3c268846f0982 0x9ec05d829f003e 0xe9411b822303aa 0x14c025801700a2) (w 0x111c1c4843f0996 0x9b410a811f06a2 0x7d41328041053a 0x314015803d047e))) (q (q (w 0x8541a8843f0996 0xee41d980de803f 0x69c0d480030716 0xa8c0e8844d0046) (w 0x8fc0fa8441080e 0x14c0258017084a 0x111c1c4843f0996 0xd3c04e821506a2)) (q (w 0x47c062802b007a 0x276155808a8083 0x27400a82eb0395 0xe940ea81930962) (w 0x5c11f81f50346 0x314029804b0056 0x111c1c4843f0996 0x7c1138191023e))))) (q (q (q (q (w 0x8541a88441080e 0xa9412f803d0532 0x88c1a782370082 0x119a020c04106fe) (w 0xbac20d409d8a46 0x2ec04e84bc8177 0x8dc111834f06f6 0x540c881a300a2)) (q (w 0x8fc2208407044e 0x8c10a843f0996 0xd4422383a5053e 0x31400f8041090a) (w 0x994151401f8056 0x5c212823f03ea 0x10fc26580530096 0x47c1a884470712))) (q (q (w 0x7441514041842a 0xfa411f81f50332 0x10fc2658017084a 0x89c08f84470712) (w 0x8541a88441080e 0x39c07b803e813b 0xc6408c83c50212 0x35401982a304d6)) (q (w 0xee41d980b901be 0xe2c0788399075e 0x6a404583c70006 0x27401181a7037a) (w 0xe6c1d28041044e 0x7d40288441080e 0x12c00b8425047e 0xe2421f84cb00a6)))) (q (q (q (w 0x85408f8351088e 0x138c257403382f6 0x5bc18a82cc8083 0x65c06b8403025a) (w 0x9ec0998041013b 0x10dc21783bb03aa 0x47c2238389002e 0xd4421f84cb047a)) (q (w 0xf42020c26d042a 0x6a40e2838703be 0x11141f782250082 0x8f411f804b00a6) (w 0x8541a8843f0996 0x27409984828083 0x5c21b842f0776 0x111c1c4843f0996))) (q (q (w 0x27610a8351023e 0x89c04e819303a9 0x101c019823d0082 0x5c11f81f50882) (w 0x10fc26580530096 0x47c1a884470712 0xcdc0934017842a 0x5c02483790852)) (q (w 0x314028802b003e 0xe0200bc47f007a 0x13b200fc007037e 0x2240fa8007037e) (w 0x1c046402b847e 0x111c1d2829b0552 0x101c10a822b0452 0xaa019c3510882)))))))) (q (q (q (q (q (q (q (w 0x8ac0f084c504d2 0x129201ec2150452 0x10624e847507e2 0x2760af80ef07b5) (w 0x10205dc3630249 0x5c0a5404186f6 0x3fc01f40c5869e 0x4541e2810501ca)) (q (w 0xbc05c82670632 0x9cc10d402f8502 0xae405180cf005e 0x2340d381bd034a) (w 0xe9408e801f0702 0x1d4223839b0712 0x10741c5817b00de 0xc1dc83af067a))) (q (q (w 0x8ec0348383072a 0x108c039843f0996 0x854114822b03c2 0xbe1a88441080e) (w 0x9c41c081a50435 0x8a411581e1005e 0x1cc0348441080e 0x132c10a823b0846)) (q (w 0x11d2017c351087e 0xbc02a849d02f2 0x108c037807500c6 0x2b42ab845a805f) (w 0x5cc0c7816508d2 0x11d425184a1094a 0x272067c0a5093a 0x49408a809701e6)))) (q (q (q (w 0x9b40bd80cf07ea 0x5cc01a40978206 0x11d425184a1019f 0x9b42118063093a) (w 0x39c07d80970176 0x8ac0ca800b01c6 0x14c00d83fd0452 0x1d403780c5005e)) (q (w 0xe241d282150846 0x110420384470722 0xaa017c01706a2 0x9a42a484cb017e) (w 0x854114822b03c2 0x11042038447074a 0xd4422283ef087e 0x154240402b805e))) (q (q (w 0xae00b802b012f 0x12840678183093d 0x14d4251849d08ea 0x9b401783fd013e) (w 0x22403181950452 0x8ac00580e7074a 0x1104203821500a6 0x5c1a884470712)) (q (w 0x28a04fc02b0036 0xe740fb83b90596 0x38c07380fb07f2 0x49418a811501e6) (w 0x8e4073809f07ea 0x14d404481e10016 0x6c114822b04d2 0xbc015800100a6))))) (q (q (q (q (w 0xe441c483a5042a 0x10bc2208407088e 0x47200dc351087e 0x108c21f84470712) (w 0x101c10a82290456 0xff2015c3510882 0xe94114802b055a 0x8542208407088e)) (q (w 0x7741c0402b86a2 0x6b42988227055e 0xee41d980df034e 0x21419e80030716) (w 0xe2401580530106 0x109c2208407088e 0x1cc0348075088a 0x132c10a823b0846))) (q (q (w 0x232015c351087e 0x9d4017c01f055a 0xac02a82290456 0x108c11d806900e6) (w 0x101c22383a5042a 0xd4421f84cb0882 0x20e1f881468057 0x11d404183790949)) (q (w 0x5c1a7802b053a 0x15401940838036 0x6e00d802b0106 0x1bc23980c30a65) (w 0x88c24d80c5007a 0x132c22383a5046e 0x154114826d087e 0x101c10a801b092a)))) (q (q (q (w 0xd3c00b83510882 0x1a4039802e8057 0xac01984230476 0x154114822b03c2) (w 0x101c265801b092a 0x111c220843f074a 0x5e10a801706a2 0xae173820d038d)) (q (w 0x30c01a82610565 0x69421e402f82ee 0x31c2864033832a 0x2161a381308107) (w 0xf4204fc1750909 0x212051c27b04e2 0x73c2a74085813e 0x2ee17c8376813f))) (q (q (w 0xce0c981a90065 0x11a05fc0bd0a65 0xc0c169404780ee 0xd1c27940c58686) (w 0x1de03b83f2819f 0xc6200dc0e10035 0x31424740d38232 0x37e061852c81ab)) (q (w 0x14b2069c35501a5 0x10341a840e38196 0x127c073c05501cb 0x1ee089807a81d7) (w 0x4f400b40ed8a56 0x39610a80e5012e 0x64419b82ed0581 0xd442208407044e)))))) (q (q (q (q (q (w 0x854075801b0932 0x85407640e581ca 0xe34007823e81d7 0x3b609a8016801f) (w 0x12c037800f053d 0xdec249400f842a 0x36a072c0e501df 0x3c0ea40db8592)) (q (w 0x154251400f8a76 0xbb417c82be81e3 0x110420382270322 0x5c072821506a2) (w 0x129a07cc2a701cb 0x142c28340fb827a 0x5c07d80ff842a 0x99429d81f506f6))) (q (q (w 0x3a081c0e504f6 0x10fc02983a50996 0x9941a880ab088e 0x5c07d82a101ca) (w 0x14c006838c801f 0x1e4266808b00ca 0xe1c029803c80cb 0x28403b812f0026)) (q (w 0xe9420384cb00ca 0x111c220843f0776 0x4e03c80ff06a2 0xa840ea83d1001e) (w 0x40c072826504f6 0x8dc05f847c801f 0x11bc260826d069e 0x61419b854480cb)))) (q (q (q (w 0x5ac1f680d90216 0x12d4231800d0042 0x29406480c70116 0xeec1f1807501fe) (w 0x10fc2658447074a 0x12c032853306a2 0x101c115804900a6 0xd44180844103c2)) (q (w 0x130423780ff03ea 0x8dc111800f095e 0x994136834f042a 0x29c29d400d81ca) (w 0x3fc03a834b03ea 0x9fc13e84af00a2 0x360728265001a 0x34007c51b01c9))) (q (q (w 0x1212006c0ed01f2 0x4c29d406586f6 0x9dc13d80a303aa 0x3fc0fa80e504ca) (w 0x3600684808027 0x99429d806f0079 0x5e2050c27b04ee 0xa8411f847b00c6)) (q (w 0x101c26580a103ea 0x110421f84ab074a 0x3c41a88013088e 0x9dc006811f042a) (w 0xb9425f40a181ca 0x1dc04780468157 0x48c115800b070e 0x85403d811301d6))))) (q (q (q (q (w 0x111c1c883bb088a 0x1de1d58441080e 0x28407c800f0981 0x1094295822a801f) (w 0x99429d82a303c2 0x107403b8418811f 0x1ec132808f013e 0x1de2208407042a)) (q (w 0xbe23b802f094d 0x14cc05e80c908f1 0xd3c11b82230143 0x2f6072800f04da) (w 0xbc05e813708d9 0x10fc265823f00c6 0xd3c10a82370446 0x14ec0fa801704da))) (q (q (w 0xa94072826504f6 0xbe1bd8351001e 0x45401f80f302bd 0x4941ee83b10172) (w 0x2420e808d0246 0x7e404f80070016 0x101c047822b03e6 0x41d283910736)) (q (w 0xd441de84470882 0x34072821500aa 0x402004c00f054a 0x5541db838501ba) (w 0x454165818102fa 0x7d40fc81f7082e 0x2340918539024a 0x2c00083010502)))) (q (q (q (w 0x241de81e1000e 0xe44203842f0456 0x111c220843f074a 0x854017805506a2) (w 0x3407282650036 0xf2000c00f054a 0x10fc1d284070996 0xd4403784470882)) (q (w 0x6000800d00aa 0x155406780c308ed 0x14cc15284df06b2 0x12b41f884c2800f) (w 0x14cc19080cd0606 0x41c01c818502d2 0x26407b8117005a 0xe1c1cb83a90122))) (q (q (w 0x49418a800b0596 0x55c1df80af0362 0x1cc034800702f6 0x14ec0fa81f7047e) (w 0x101c265842f0456 0x10fc1f18391075a 0x88c1a884470882 0x9b41a78215046e)) (q (w 0x24c00782a504ca 0x9f413f800d00ae 0xd2a004c0e50002 0x15c004806f014e) (w 0x4c000c00d0002 0xee406d83188013 0x134075800306ae 0x5b40f0822b00b2))))))) (q (q (q (q (q (q (w 0xc04096823f02de 0x1dc150807909aa 0x394132801b0012 0x85403d800f054a) (w 0x101c22383bb0226 0xd4421f84cb0882 0x342001c00d0002 0x2c04a815b008e)) (q (w 0x15c21d81210456 0x11141c884070006 0x1ec08984470882 0x854006800106a2) (w 0x3ea000c0e50036 0x4dc24f400381da 0xe00b8003093a 0x854073400986fe))) (q (q (w 0x3600f808c8017 0x4dc2358515095d 0x23405a845e801f 0x10c40e58015004a) (w 0xcc0d1800f0962 0x132c115823b0322 0x10fc03483a5080e 0x108c02a84470882)) (q (w 0x9bc13b827906a2 0x6c10a800b04da 0x8dc12f80170002 0x241528223069e) (w 0x1d4211400986fe 0x2600080090017 0xe000800b0005 0x11ac03780bf08ed)))) (q (q (q (w 0x1bc020400f846e 0x4c07684828027 0x2c00180010846 0x4dc25940038002) (w 0x1182009c01b0936 0x54012808d0166 0x8ac0c882f30396 0x12ec0d380aa803f)) (q (w 0x8ec0d18013003e 0x12ac1d284070996 0x2c2238441087e 0x88c12f80f106a2) (w 0x41a78215046e 0x6c24d8003023e 0xfec01a40098012 0x11b2009c4a708ee))) (q (q (w 0x88c00981370142 0x4dc2544013846e 0x1a401980130962 0xd3c26c827100de) (w 0x101c115822904da 0x108c03183510882 0x5c02a82150002 0x1a009c0030012)) (q (w 0x9b4009823700de 0xd4422084070452 0x108c1a782150446 0xc00480550002) (w 0x1c285823a800f 0x40058001042a 0xe02a8002800f 0x32007c34f001d))))) (q (q (q (q (w 0xe94111800f015e 0x132c11d8011088e 0x8a40f0826d087e 0x110420382150456) (w 0x36211806906a2 0x18c2b283f108e1 0x34211806f06f6 0x400480070006)) (q (w 0xfaa000c0010016 0x14c1c64003832a 0x57420440078096 0x141a004c4d904fe) (w 0xe3c01e400b8826 0xf541eb84070746 0xbe417682bc801b 0xbec0cd82be801f))) (q (q (w 0x4e00c80888023 0x2ea00bc0f50139 0xcec225401b8322 0x9612e82ee803f) (w 0x4b2016c13f0901 0x222017c113001a 0xcbc1ec4033879a 0x401cc2d7006b)) (q (w 0x3e197800e807b 0x35201fc13d08fd 0x93c248404185b2 0x461758010808f) (w 0x92025c0c10a19 0xb6c2a040258652 0x2cc010808c809b 0x16621982ce8043)))) (q (q (q (w 0x1d4005831507cd 0x1a602884668017 0x13da01ec03d008d 0x67c0ec40738606) (w 0x1ee10f853680ef 0x23e04383cd0a11 0x1d402780b10a4a 0x24c14b84668127)) (q (w 0x212049c48506b2 0x24c11b84830102 0x120c03d81d8812b 0xcc404a81770a1e) (w 0xdfc2428093052a 0x47c0a3407b8922 0x2560b184808127 0x121403d835906d2))) (q (q (w 0xc9a03dc49106fe 0xd6419881d9043e 0x1ec00f82950676 0x1ee17f81d8803f) (w 0xf9c096831300b1 0x1232005c00b062e 0x7e00f82f909ae 0x2a02cc04f0a11)) (q (w 0x2e06b81a700ea 0x147a04cc3cb07ed 0xcc403b807b06ce 0x7c244407b8516) (w 0xb74005401f807a 0x87412682428017 0x27e2158350813b 0x15e02b83cf09b1)))))) (q (q (q (q (q (w 0xd2a050c28506b5 0x7c24540ab80da 0x93402e82328163 0x32415940b3843a) (w 0x122412680b30516 0x7c09980b38916 0x2d401e848a816b 0xd1427540b589ea)) (q (w 0x2f60fd81b68173 0x16205fc0c30781 0x32c021405982ba 0xce402d84e68087) (w 0x266089809880b7 0x122c1a481b505a9 0x31e14381d88183 0x32e10e8331064d))) (q (q (w 0x32a063c291018d 0x124c065c34506b2 0x4424340cd86f6 0xbac1ba40d185b2) (w 0x36e1bc848c81b3 0xc9418281b70495 0x3761a283730642 0x14a424040e580c6)) (q (w 0x39e024805500d2 0x39c075c3330901 0x30c15b40e780aa 0x90c03f80bd01db) (w 0xa3402d40bd848e 0xa2414181d880b7 0x7f40ba832081e3 0x2f61a281b7017a)))) (q (q (q (w 0xdb4161828f0341 0x5cc09840f3865e 0x13fa03ec34d00fa 0x8c28840f5849a) (w 0xcac146823081ef 0x15e0ae805681f3 0xaa04fc023013d 0xcec012402b836a)) (q (w 0xc4418b800881f7 0x3fe01183e48013 0x13c2080c0070041 0x82c27e410384aa) (w 0x7fc01b410585d6 0x41e26784c8806f 0x89a05cc3050171 0x13ba029c0530482))) (q (q (w 0xfc24041098442 0x42e2698403007f 0xb641a884470776 0x43603680c5091e) (w 0x36a085c06d0215 0x3c0c484930782 0xf4c21f852f08fe 0x121c168848f0216)) (q (w 0x5dc2388169021a 0x121a08ac1750906 0x1ca086c0d9021a 0x434244411785ce) (w 0x120c0bb847102d2 0x25c006410d82ea 0xb6c23f810b027a 0x416b8073091e))))) (q (q (q (q (w 0x43408a848b00f2 0x120c0bb847102d2 0x6cc083400d82ea 0x94c15880c7060a) (w 0xbac2a14073841a 0xbf4114407985f2 0xc9c084821303b2 0x39c197803d0916)) (q (w 0x110401c8350812f 0x2e42448097080e 0x7c24583450196 0x121401cc0ef06b2) (w 0x14e029822c812f 0x3e2083c35d019d 0x94c01540f984b6 0x3d610e80f48057))) (q (q (w 0x6e2079c50501e5 0x2402b40bd817a 0x15e14385188013 0x26c1b081e50a75) (w 0xf240028091040a 0x108421281af074e 0x46c0698191083e 0xb1c16281c90546)) (q (w 0x141c00a81a303ea 0xe941d684cb0a6a 0x102c05680a70776 0x104420a840f080a) (w 0x119c13f845300a2 0x416b8215054a 0x123c03a820d0376 0x98c08b820d00ae)))) (q (q (q (w 0xf4249837b090a 0xbdc004849c800b 0x43c235830f027a 0x8541bd84a700ae) (w 0x12bc106800105ae 0x12b416d8497007a 0x160028001022e 0x160028107012d)) (q (w 0x762004c03d0925 0xb5c08280050a4e 0x43c03240058002 0x1623f80050012) (w 0x400282db091d 0x1042434005822e 0x600080050013 0x2340458071000d))) (q (q (w 0xe3400380668083 0x1e020801d0032 0x4aa00cc15d09b9 0xcfa00ec14f029a) (w 0xa34159404185ea 0x1d406b802e80af 0xc2c15d830c805f 0x85c10c800280cf)) (q (w 0xffa001c22d0452 0x1aa045c27104f6 0x18c1a5406b8152 0x4b422b82ce811b) (w 0x24618b82130626 0x1202009c0710025 0x4f4240407189c6 0x120c01780d48137))))))))) (q (q (q (q (q (q (q (w 0x50c245805508fe 0xdd2017c4890272 0x95c016802f05ea 0x96c278402d890e) (w 0x34e08184b8805f 0x5a02bc0c900ad 0x4b4095801d01fa 0x760998480802f)) (q (w 0x1624480050915 0x5d4083850f03b1 0x41628181d881fb 0x10a060c2e70181) (w 0x4407e40438222 0x3f606182b48023 0x62008c011090d 0x12da019c04f0066))) (q (q (w 0x42619d8393004a 0x56404c817f011d 0xf4249805500ea 0xf401284b0807b) (w 0x504240802d0212 0x3ec069403d8676 0x94254403d807a 0xbc409d833b007a)) (q (w 0x2660b08480807b 0x34e18e83250469 0x18202dc05b0901 0xc741614061851a) (w 0x426093848081f7 0x120202ec11f00b9 0xcb4240410b866e 0x45619c8480821b)))) (q (q (q (w 0x51208bc11f0295 0x47c0594119823e 0x18608f80608167 0x3c2041c2870105) (w 0x10208dc19d040e 0x1d40474041821a 0xd44272843a80eb 0x29c1dd8016811f)) (q (w 0x23c05583e1088e 0x5e089806d06a2 0x83405c845503b1 0x23e05882530142) (w 0xa2c159818d0885 0x2ac12680b08157 0x2c408184908157 0x4760d080ba8173))) (q (q (w 0x2ae04781d70156 0x123a08fc08f090d 0x47e08f82d90a9a 0x1ee12680a100f5) (w 0x11c2023c11f008d 0x11c0bd835f002e 0x8b200bc0550172 0x3a200dc26d0036)) (q (w 0xc1c1848093004e 0x6c1b682b50a1a 0x1540a980170186 0xd3c0478129098e) (w 0x110420384470722 0x122405c804706a2 0x7c03d848a802f 0xfa00bc0ab002e))))) (q (q (q (q (w 0xa2c038401b85be 0x422023c489002e 0x11c111829300be 0x110c00b809501d6) (w 0x121a00bc017012a 0xbc423f40478036 0x1c6107848680bf 0xc6c08580910a39)) (q (w 0x10bc0c882eb057a 0x110421f83bb080e 0x35c16d8351088e 0x122411b80c1091e) (w 0x464020407b8236 0x6ec03d8491005a 0x522020c12908fe 0x934122807f01da))) (q (q (w 0xec003407b8252 0x151c0ed81d507fe 0x13403d84890342 0x7c40d184f9091e) (w 0xfbc0e281c10402 0x11141d28389080e 0xb7c1a884470882 0x121c01181030922)) (q (w 0xa940c8847f0082 0x121c00580d4800f 0x364002403b88fe 0x13a2002c48b0076) (w 0xb412e8119021a 0xec0dd80050922 0x412002c1290916 0xe8201dc2530492)))) (q (q (q (w 0x294034806304da 0xf04039803b0562 0x8341298191068a 0xee08d84890336) (w 0x92c05280550119 0xad4244831f0216 0x79c0cf81eb036e 0x121c16c81d703d2)) (q (w 0x40c248848f0076 0x2f404b4041868a 0x68410e824d013a 0x124401d83450082) (w 0x72020c0c50206 0x1c04f8483009e 0xbb423f82bb05ae 0x1244020803b090e))) (q (q (w 0x2cc04a404d8206 0x2b4026849301e6 0x38c02b845908ce 0x10415d803b046e) (w 0x1212026c24d0446 0x40c248804d019a 0x22c08081d4809b 0xffa034c0530a8e)) (q (w 0x39c010822b042e 0x120a010c0690926 0x11c200bc0b5002e 0x28c241806b00fa) (w 0x5c24980070116 0x6ac0298021090a 0xfbc0e281c103e2 0x110422283a5080e)))))) (q (q (q (q (q (w 0x6841a881db088e 0x123c011804d0912 0xbb417082bb08fe 0x40c248804105ae) (w 0xec24382a50322 0xcc0418466800f 0xc1400a802700ee 0x26c18680e90226)) (q (w 0x11c403781bb05da 0x120c002810f0916 0x5ec07e8081010a 0x5e00b8493000e) (w 0x5e00b80d9090d 0xc1415b818b00cd 0x5c11780f10a1e 0x43c17680e8802f))) (q (q (w 0x41c2418005004e 0x824106821103b2 0x5e0cf8007002e 0xbc248801f01dd) (w 0x1c2458017090a 0xd040028482802f 0x6840dd8025007a 0x1244174832903d6)) (q (w 0x122c00b84890002 0x1e06d8005800e 0x5e16b80350926 0xb400fc37d0909) (w 0x1234010c1a10376 0x7ac01a8493000a 0xb5c00b84910652 0x11fc0a1801e804b)))) (q (q (q (w 0x9406c848705ba 0x124c06a80170922 0x1424682d7006a 0x120c005847e802f) (w 0xdf424281390286 0x36424382510916 0xb8c2478005091a 0x8417480350926)) (q (w 0xca401a81eb0926 0x7e002848d05d2 0x119c05b85130909 0x7a407380ff013e) (w 0xbe408e848708fe 0x6442498079001e 0x122400b8005091a 0x12341bc801f0922))) (q (q (w 0x1600f8491000a 0x1e00f80070921 0x1c24980cb0161 0x124c05d8005800a) (w 0x3e1088042800f 0x11fa00bc10f08fd 0x384014401f85da 0x9607081168043)) (q (w 0x1a013c0e10125 0x74242402986f2 0x1740308230805f 0xce19a80f5049a) (w 0x124201ac10b0581 0xca4160403b86f6 0xd600f8034807b 0x4407b80630109))))) (q (q (q (q (w 0x111c1d284850906 0x4a4013401186a2 0x56424882db0022 0xba401e4027800e) (w 0x440bd8024807b 0x9c16d83e10226 0x154002803d0922 0x341b9401181aa)) (q (w 0x1244003837b090a 0x1404160831d0652 0x460088005003e 0x1242012c0050079) (w 0xea013c0250052 0xca012c007004a 0x9c2468005043a 0x17a008c0110912))) (q (q (w 0xc8c24183530016 0x13ec0168139091e 0x9e00282e30656 0xb6415b807108b1) (w 0x1d41f080a5015a 0x33c24784830226 0x13c0ae849106e2 0x17423380d3004e)) (q (w 0x122c002800700ae 0xc8c28b40278022 0x124419584fb005b 0x14003805d06f6) (w 0x3e2019c027090a 0x14019832b005a 0x1c01384850076 0xb0c18380fc804f)))) (q (q (q (w 0x121400283350582 0x9c12d84910072 0x260048350805b 0x3c01b801f0619) (w 0x8c22c80170422 0x21c04480a9002a 0x1bc0048447074a 0xe4242802d08e2)) (q (w 0x96424380110916 0x3e013825b0922 0xb0416183070569 0x119c00280c9066a) (w 0x1c032800f009e 0x3e013825b0922 0x33c1b282f701f5 0x16400c84830622))) (q (q (w 0x111c2208391089e 0x5741bd84850012 0x3c136828d08ce 0x9c12c825b0922) (w 0x1232004c007000a 0x1242004c0090052 0x14004800f807a 0x600080da8013)) (q (w 0x1224008848b000e 0x26002800f0012 0x43400282e90581 0x762007c0090922) (w 0x123c03f850301a2 0x143c01580bf04a6 0xdec2428047068a 0x1c0048005085a))))))) (q (q (q (q (w 0x136a008c00f0252 0xc0c19280dd04a6 0x18c1a2832106e6 0x372008c1690022) (w 0x121405f8177086a 0x18c0368471004a 0xd2008c011073e 0x44004800501ae)) (q (w 0xc8400680968023 0x3c008848f0606 0x1c1bd802e801b 0x120c008c00f0012) (w 0x8c01a400d801a 0x5e0068009000a 0x121c10682530399 0x3400a8005002e))) (q (q (w 0x10d40728088801b 0x2640c3846700a2 0xe9401f80230376 0x2400d8351088e) (w 0x7b40184015801e 0x84408880450096 0x29c056847108b2 0x8400680a508ce)) (q (w 0x5e00481bb007e 0x9b406381ef0005 0xc1c02485190026 0x42c16082c30212) (w 0x101c22383a5000a 0x7424183510882 0x5400780090036 0xf042434003802e)))) (q (q (w 0x19400680a50006 0x1162001c007001e 0x2b4242847101be 0x16c23380af014e) (w 0x340018489049a 0x1c00780db0012 0x122c000800e8007 0xb02000c0070006)) (w 0x120c005848f05c2 0x36401a84870022 0x122c0008489022a 0x280090006)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885779 : (runProg 5 (evenMask 217) (s1885779,get4 s1885779 0) p1885779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h44 h58 h59 h64 h76 h81 h92 h111 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885779 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2011,Z3690,(R u1 Z3 1)⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z2353,(R u81 Z3984 81),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨Z1154,(R (R (R Z2830 u53 53) u56 56) u63 63),Z1154,Z1154⟩,⟨Z1620,Z3317,Z1620,Z1620⟩⟩,⟨⟨(R u12 Z159 12),(R u121 Z2102 121),Z3754,(R u12 Z159 12)⟩,⟨Z734,Z2400,Z4038,Z734⟩,⟨(R (R Z1311 u28 28) u58 58),(R u121 Z2935 121),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3433,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨Z379,(R (R Z2195 u44 44) u59 59),Z3859,Z379⟩,⟨Z812,(R u114 (R (R Z2591 u82 82) u113 113) 114),Z4139,Z812⟩,⟨(R u92 Z1435 92),(R u121 Z3029 121),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R Z1842 u44 44),Z3521,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R Z2273 u76 76),Z3909,(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨Z989,(R u120 (R u114 Z2674 114) 120),Z989,Z989⟩,⟨Z1538,(R u64 Z3173 64),Z1538,Z1538⟩,⟨(R u37 Z1910 37),Z3613,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z2045 120),Z3710,(R u1 Z42 1)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2366,(R u81 Z3996 81),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1194,(R u120 Z2901 120),Z1194,Z1194⟩,⟨(R u92 Z1638 92),Z3322,(R u92 Z1638 92),(R u92 Z1638 92)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R Z2140 u44 44) u58 58),Z3763,(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨(R u12 Z782 12),Z2439,Z4053,(R u12 Z782 12)⟩,⟨Z1341,(R u121 (R u114 Z2974 114) 121),Z1341,Z1341⟩,⟨Z1774,Z3445,Z1774,Z1774⟩⟩,⟨⟨Z459,(R Z2221 u111 111),Z3866,Z459⟩,⟨Z819,Z2610,Z819,Z819⟩,⟨(R u92 (R Z1445 u76 76) 92),(R u121 Z3039 121),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z1867,Z3560,Z1867,Z1867⟩⟩,⟨⟨(R u12 Z516 12),(R u37 Z2287 37),Z3944,(R u12 Z516 12)⟩,⟨(R (R Z1038 u82 82) u83 83),(R u120 (R u114 Z2684 114) 120),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1553,(R Z3206 u128 128),Z1553,Z1553⟩,⟨(R u101 Z1936 101),Z3641,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u120 Z2057 120),Z3716,(R u1 Z103 1)⟩,⟨(R Z644 u5 5),Z2370,(R u81 Z4012 81),(R Z644 u5 5)⟩,⟨(R u120 Z1228 120),(R u57 Z2925 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1712,Z3339,Z1712,Z1712⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z2164,Z3789,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u12 Z790 12),(R (R Z2482 u111 111) u128 128),Z4067,(R u12 Z790 12)⟩,⟨(R (R Z1393 u83 83) u89 89),(R u121 Z2978 121),(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨(R Z1788 u33 33),Z3475,(R Z1788 u33 33),(R Z1788 u33 33)⟩⟩,⟨⟨(R u12 Z472 12),Z2252,Z3875,(R u12 Z472 12)⟩,⟨(R (R Z906 u17 17) u50 50),(R Z2641 u113 113),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1461 21),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z1875 37),Z3570,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨(R u12 Z520 12),Z2335,(R u81 Z3962 81),(R u12 Z520 12)⟩,⟨(R u21 Z1077 21),(R u114 Z2688 114),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1579 u63 63),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u37 Z1959 37),Z3661,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R u57 Z2074 57),Z3745,(R u12 Z150 12)⟩,⟨Z692,Z2383,Z4019,Z692⟩,⟨(R u57 Z1248 57),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3384,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨Z353,Z2188,Z3830,Z353⟩,⟨Z801,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4104,Z801⟩,⟨(R u92 Z1427 92),(R u121 Z2982 121),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3500,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨Z479,Z2260,(R u81 Z3899 81),Z479⟩,⟨Z954,Z2655,Z954,Z954⟩,⟨Z1513,(R u127 (R u121 Z3132 121) 127),Z1513,Z1513⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3579,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z531,Z2342,Z3966,Z531⟩,⟨(R u21 Z1083 21),(R u120 (R u114 Z2790 114) 120),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u127 Z1598 127),(R u64 Z3276 64),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u37 Z1973 37),Z3668,(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2035 u56 56),Z3692,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z566 12),Z2356,(R u81 Z3986 81),(R u12 Z566 12)⟩,⟨Z1182,(R u127 (R u120 Z2837 120) 127),Z1182,Z1182⟩,⟨(R u64 Z1626 64),Z3318,(R u64 Z1626 64),(R u64 Z1626 64)⟩⟩,⟨⟨(R u12 Z161 12),Z2117,Z3756,(R u12 Z161 12)⟩,⟨(R Z775 u111 111),(R Z2406 u63 63),Z4041,(R Z775 u111 111)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2937 121),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1765,Z3437,Z1765,Z1765⟩⟩,⟨⟨Z404,(R Z2217 u111 111),Z3861,Z404⟩,⟨Z813,(R u114 (R (R Z2592 u82 82) u113 113) 114),Z4152,Z813⟩,⟨(R u92 Z1438 92),(R u127 (R u121 Z3036 121) 127),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z1843 u44 44),Z3522,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨Z512,Z2276,Z3916,Z512⟩,⟨(R Z1013 u28 28),(R u114 Z2675 114),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1539,(R u64 Z3174 64),Z1539,Z1539⟩,⟨(R u37 Z1912 37),Z3619,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z2049 120),Z3712,(R u1 Z45 1)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z2367,(R u81 Z3998 81),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨Z1196,(R (R u120 Z2909 120) u128 128),Z1196,Z1196⟩,⟨Z1640,Z3325,Z1640,Z1640⟩⟩,⟨⟨Z247,(R (R Z2141 u44 44) u58 58),Z3773,Z247⟩,⟨(R u12 Z783 12),(R u64 Z2445 64),Z4056,(R u12 Z783 12)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u121 Z2975 121),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z1775,Z3449,Z1775,Z1775⟩⟩,⟨⟨(R u12 Z463 12),(R Z2222 u111 111),Z3868,(R u12 Z463 12)⟩,⟨Z823,(R Z2615 u59 59),Z823,Z823⟩,⟨(R u92 (R Z1446 u76 76) 92),(R u121 Z3040 121),(R u92 (R Z1446 u76 76) 92),(R u92 (R Z1446 u76 76) 92)⟩,⟨Z1868,Z3563,Z1868,Z1868⟩⟩,⟨⟨(R u12 Z517 12),(R u37 Z2290 37),Z3945,(R u12 Z517 12)⟩,⟨(R u21 Z1044 21),(R u120 (R u114 Z2685 114) 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1559,(R Z3207 u128 128),Z1559,Z1559⟩,⟨(R u101 Z1937 101),Z3644,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2064,Z3721,(R u1 Z104 1)⟩,⟨Z671,Z2371,(R u81 Z4014 81),Z671⟩,⟨(R u57 Z1239 57),(R u57 Z2926 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1723,Z3341,Z1723,Z1723⟩⟩,⟨⟨(R Z326 u5 5),Z2166,Z3792,(R Z326 u5 5)⟩,⟨(R u12 Z794 12),(R (R Z2484 u111 111) u128 128),Z4070,(R u12 Z794 12)⟩,⟨(R u92 Z1421 92),(R u121 Z2979 121),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z1796,Z3495,Z1796,Z1796⟩⟩,⟨⟨(R u12 Z474 12),Z2254,Z3876,(R u12 Z474 12)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z2642 u83 83) u113 113),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1500,(R Z3099 u128 128),Z1500,Z1500⟩,⟨(R u37 Z1879 37),Z3572,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u12 Z521 12),Z2336,Z3963,(R u12 Z521 12)⟩,⟨(R u21 Z1078 21),(R u114 Z2689 114),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1585,(R (R u127 (R Z3260 u111 111) 127) u128 128),Z1585,Z1585⟩,⟨(R u37 Z1960 37),Z3663,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R u57 Z2080 57),Z3746,(R u12 Z155 12)⟩,⟨Z696,Z2387,Z4025,Z696⟩,⟨(R u57 Z1251 57),(R u121 Z2930 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u114 Z1750 114),Z3399,(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩,⟨⟨Z373,(R (R Z2191 u44 44) u59 59),Z3833,Z373⟩,⟨Z806,(R u114 Z2579 114),Z4105,Z806⟩,⟨(R u92 Z1429 92),(R u127 (R u121 Z3026 121) 127),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z1818,Z3515,Z1818,Z1818⟩⟩,⟨⟨Z504,Z2261,Z3901,Z504⟩,⟨(R Z959 u17 17),Z2656,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1517,(R u121 Z3137 121),Z1517,Z1517⟩,⟨Z1905,Z3602,Z1905,Z1905⟩⟩,⟨⟨Z532,Z2346,Z3972,Z532⟩,⟨(R u21 Z1130 21),(R u120 (R u114 Z2791 114) 120),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1606,(R u64 Z3277 64),Z1606,Z1606⟩,⟨(R u101 Z1985 101),Z3670,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z2036 u56 56),Z3707,(R u1 Z36 1)⟩,⟨(R u12 Z567 12),Z2358,(R u81 Z3988 81),(R u12 Z567 12)⟩,⟨Z1188,(R u127 (R u120 Z2840 120) 127),Z1188,Z1188⟩,⟨(R Z1627 u28 28),Z3319,(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩,⟨⟨Z186,Z2135,Z3757,Z186⟩,⟨Z777,Z2435,Z4048,Z777⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2940 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1770,Z3439,Z1770,Z1770⟩⟩,⟨⟨Z405,(R Z2218 u111 111),Z3863,Z405⟩,⟨Z817,Z2597,Z817,Z817⟩,⟨(R u92 (R Z1441 u76 76) 92),(R u127 (R u121 Z3037 121) 127),(R u92 (R Z1441 u76 76) 92),(R u92 (R Z1441 u76 76) 92)⟩,⟨(R Z1844 u44 44),Z3524,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨(R u12 Z513 12),(R u37 Z2278 37),Z3940,(R u12 Z513 12)⟩,⟨(R Z1014 u28 28),(R u114 Z2677 114),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1542,(R Z3183 u58 58),Z1542,Z1542⟩,⟨Z1931,Z3620,Z1931,Z1931⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u120 Z2054 120),Z3713,(R u1 Z91 1)⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z2368,(R u81 Z4000 81),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨Z1199,(R (R u120 Z2910 120) u128 128),Z1199,Z1199⟩,⟨(R u92 Z1644 92),Z3327,(R u92 Z1644 92),(R u92 Z1644 92)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z2143 u44 44) u58 58),Z3774,(R Z270 u5 5)⟩,⟨(R u12 Z788 12),(R u64 Z2451 64),Z4058,(R u12 Z788 12)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u121 Z2976 121),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z1782,Z3458,Z1782,Z1782⟩⟩,⟨⟨Z469,Z2250,Z3872,Z469⟩,⟨(R Z824 u76 76),(R Z2616 u59 59),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨(R u21 Z1449 21),(R u121 Z3041 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1870,Z3564,Z1870,Z1870⟩⟩,⟨⟨(R u12 Z518 12),Z2329,Z3946,(R u12 Z518 12)⟩,⟨(R u21 Z1046 21),(R u120 (R u114 Z2686 114) 120),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1565,(R Z3208 u128 128),Z1565,Z1565⟩,⟨(R u101 Z1940 101),Z3651,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩⟩,⟨⟨⟨Z141,(R u57 Z2067 57),Z3722,Z141⟩,⟨Z681,Z2372,Z4017,Z681⟩,⟨(R u57 Z1242 57),(R u57 Z2927 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1727,Z3372,Z1727,Z1727⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z2167,Z3823,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨(R u12 Z795 12),(R (R Z2485 u111 111) u128 128),Z4077,(R u12 Z795 12)⟩,⟨(R u92 Z1422 92),(R u121 (R u114 Z2980 114) 121),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨Z1799,Z3496,Z1799,Z1799⟩⟩,⟨⟨(R u12 Z475 12),Z2255,Z3881,(R u12 Z475 12)⟩,⟨Z941,(R (R Z2644 u83 83) u113 113),Z941,Z941⟩,⟨Z1511,(R u57 Z3112 57),Z1511,Z1511⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3574,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u12 Z522 12),Z2340,Z3964,(R u12 Z522 12)⟩,⟨(R u21 Z1081 21),(R u120 Z2690 120),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u127 Z1586 127),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u37 Z1969 37),Z3665,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R u121 Z2093 121),Z3749,(R u12 Z156 12)⟩,⟨Z723,Z2389,Z4034,Z723⟩,⟨(R Z1256 u17 17),(R u121 Z2931 121),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u114 Z1752 114),Z3408,(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩,⟨⟨Z375,(R (R Z2193 u44 44) u59 59),Z3854,Z375⟩,⟨Z807,(R u114 (R (R Z2589 u82 82) u113 113) 114),Z4112,Z807⟩,⟨(R u92 Z1431 92),(R u121 Z3027 121),(R u92 Z1431 92),(R u92 Z1431 92)⟩,⟨Z1819,Z3517,Z1819,Z1819⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z2266,Z3902,(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨(R Z960 u17 17),Z2657,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1519,(R u127 (R u121 Z3143 121) 127),Z1519,Z1519⟩,⟨(R u37 Z1906 37),Z3604,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z557,Z2347,Z3979,Z557⟩,⟨(R u21 Z1140 21),(R u120 Z2793 120),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1609,(R u64 Z3280 64),Z1609,Z1609⟩,⟨(R u101 Z1996 101),Z3675,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u120 Z2043 120),Z3708,(R u1 Z39 1)⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z2359,(R u81 Z3994 81),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨Z1190,(R u120 Z2897 120),Z1190,Z1190⟩,⟨(R u92 Z1633 92),Z3321,(R u92 Z1633 92),(R u92 Z1633 92)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R (R Z2138 u44 44) u58 58),Z3762,(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨(R u12 Z778 12),(R u64 Z2438 64),Z4050,(R u12 Z778 12)⟩,⟨(R (R Z1339 u82 82) u89 89),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨Z1773,Z3443,Z1773,Z1773⟩⟩,⟨⟨Z429,(R Z2219 u111 111),Z3864,Z429⟩,⟨Z818,Z2604,Z818,Z818⟩,⟨(R u92 (R Z1444 u76 76) 92),(R u127 (R u121 Z3038 121) 127),(R u92 (R Z1444 u76 76) 92),(R u92 (R Z1444 u76 76) 92)⟩,⟨Z1865,Z3543,Z1865,Z1865⟩⟩,⟨⟨(R u12 Z515 12),(R u37 Z2284 37),(R u81 Z3942 81),(R u12 Z515 12)⟩,⟨(R Z1015 u28 28),(R u120 Z2679 120),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1545,(R Z3205 u128 128),Z1545,Z1545⟩,⟨(R u101 Z1932 101),Z3632,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2055,Z3715,(R u1 Z92 1)⟩,⟨(R Z642 u5 5),Z2369,(R u81 Z4004 81),(R Z642 u5 5)⟩,⟨(R u120 Z1226 120),(R (R u120 Z2911 120) u128 128),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R Z1656 u128 128),Z3328,(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩,⟨⟨(R Z272 u5 5),Z2154,Z3784,(R Z272 u5 5)⟩,⟨(R u12 Z789 12),(R Z2457 u44 44),Z4063,(R u12 Z789 12)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 (R u114 Z2977 114) 121),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨Z1785,Z3470,Z1785,Z1785⟩⟩,⟨⟨(R u12 Z471 12),Z2251,Z3874,(R u12 Z471 12)⟩,⟨Z894,(R Z2618 u59 59),Z894,Z894⟩,⟨(R u21 Z1452 21),Z3052,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1873 37),Z3569,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u12 Z519 12),Z2330,Z3959,(R u12 Z519 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u114 Z2687 114),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1570,(R Z3210 u128 128),Z1570,Z1570⟩,⟨Z1958,Z3658,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R u57 Z2070 57),Z3742,(R u12 Z149 12)⟩,⟨Z687,Z2374,Z4018,Z687⟩,⟨(R u57 Z1245 57),(R u57 Z2928 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1730,Z3375,Z1730,Z1730⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z2170,Z3825,(R (R (R Z352 u67 67) u69 69) u87 87)⟩,⟨(R u12 Z796 12),(R (R Z2486 u111 111) u128 128),Z4103,(R u12 Z796 12)⟩,⟨(R u92 Z1425 92),(R u121 (R u114 Z2981 114) 121),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3498,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨Z478,Z2257,Z3897,Z478⟩,⟨Z945,Z2647,Z945,Z945⟩,⟨Z1512,(R (R Z3129 u53 53) u63 63),Z1512,Z1512⟩,⟨(R u101 Z1889 101),Z3578,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z528,Z2341,Z3965,Z528⟩,⟨(R u21 Z1082 21),Z2753,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u127 Z1589 127),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u37 Z1972 37),Z3666,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R u121 Z2096 121),Z3752,(R u12 Z158 12)⟩,⟨Z731,Z2395,Z4035,Z731⟩,⟨Z1288,(R u121 Z2933 121),Z1288,Z1288⟩,⟨(R u114 Z1755 114),Z3432,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨Z376,(R (R Z2194 u44 44) u59 59),Z3858,Z376⟩,⟨Z811,(R u114 (R (R Z2590 u82 82) u113 113) 114),Z4134,Z811⟩,⟨(R u92 Z1433 92),(R u121 Z3028 121),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z1822,Z3519,Z1822,Z1822⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),(R Z2272 u76 76),Z3903,(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨(R Z962 u17 17),Z2667,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1524,Z3158,Z1524,Z1524⟩,⟨(R u37 Z1907 37),Z3608,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),Z2348,(R u81 Z3982 81),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u21 Z1141 21),(R u114 Z2796 114),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u64 Z1616 64),(R u64 Z3283 64),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u101 Z2000 101),Z3689,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885779 ok1885779)
