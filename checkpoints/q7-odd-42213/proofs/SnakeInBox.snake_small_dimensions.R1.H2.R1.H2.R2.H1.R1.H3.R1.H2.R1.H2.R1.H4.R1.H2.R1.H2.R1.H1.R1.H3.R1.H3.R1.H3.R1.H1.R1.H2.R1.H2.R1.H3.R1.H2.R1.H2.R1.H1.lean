import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 974899)) (node (node (lf 918828891648401540) (lf 10603749406) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 6376054807) (lf 1153058410315284712)) (node (node (lf 118209782145159) (lf 126455917625396) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311925) (lf 130307497435301) (lf 9482770506746634698944)) (node (node (lf 35736342732817) (lf 131956428636256) (lf 35736342732817) (lf 35736342732817)) (lf 1441187618913386528) (lf 132507057823949) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (lf 4094009381) (lf 5436465223) (lf 2056371)) (node (node (lf 44533509398543) (lf 12214255651) (lf 44533509398543) (lf 44533509398543)) (lf 11363716799950764670996) (lf 6376087635) (lf 14020088513050675216444)) (node (node (lf 10404369013426501148690) (lf 131953610063926) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971885) (lf 9076843046387410583718) (lf 3178761)) (node (node (lf 319523) (lf 139653412798566) (lf 319523) (lf 319523)) (lf 1679557) (lf 69826572574767) (lf 3260747))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 62128917192783) (lf 16980549813)) (node (node (lf 801725406134829203) (lf 1335403) (lf 801725406134829203) (lf 801725406134829203)) (lf 12282405033) (lf 53332690001951) (lf 14093884496544365527102)) (node (node (lf 85837127663781805736230924) (lf 14362001475) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823216705591) (lf 136904835915945) (lf 3522845)) (node (lf 125905424130181) (lf 15503843527) (lf 9372026984762365821102) (lf 3277149))) (node (node (node (lf 92918464454791) (lf 13087506460) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 15101206673) (lf 16712130791)) (node (node (lf 2080563207) (lf 15033761888) (lf 2080563207) (lf 2080563207)) (lf 4228341787) (lf 17181712592) (lf 141304358969569)) (node (node (lf 720663361889681550) (lf 16913031292) (lf 720663361889681550) (lf 720663361889681550)) (lf 140200551866551) (lf 876643) (lf 3391797)) (node (lf 127005338427527) (lf 127556637982856) (lf 132507057856721) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 7315529805) (lf 811091)) (node (node (lf 25840603766799) (lf 125354929586206) (lf 25840603766799) (lf 25840603766799)) (lf 12148170899) (lf 14430027926) (lf 8389615675)) (node (node (lf 963870386419851398) (lf 136351522422836) (lf 963870386419851398) (lf 963870386419851398)) (lf 68723570810925) (lf 9003056068993060733092) (lf 3187075)) (node (node (lf 88521357631633) (lf 126459138850916) (lf 88521357631633) (lf 88521357631633)) (lf 17248559281) (lf 139104127590605) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 7449731143) (lf 8389599349)) (node (node (lf 7674638247921714299016) (lf 1597475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148056213) (lf 68725987057755) (lf 141304224768237)) (node (node (lf 120407060603027) (lf 12885450816) (lf 120407060603027) (lf 120407060603027)) (lf 9298023808193998979228) (lf 62129454243941) (lf 3490067)) (node (node (lf 1368227) (lf 16644923512) (lf 1368227) (lf 1368227)) (lf 1613957) (lf 140203907735783) (lf 3227987))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 12396644407632502292496) (lf 2023543)) (node (node (lf 3556941829) (lf 16643981347) (lf 3556941829) (lf 3556941829)) (lf 16711606441) (lf 69825364451415) (lf 141304358887615)) (node (node (lf 103914386137229) (lf 15301640259) (lf 103914386137229) (lf 103914386137229)) (lf 69823216672799) (lf 132506789388457) (lf 3227941)) (node (lf 8412526040113556504708) (lf 15503777927) (lf 62129856946225) (lf 3244383))) (node (node (node (lf 9731907717) (lf 126454307012636) (lf 9731907717) (lf 9731907717)) (lf 132503030833321) (lf 6107619411) (lf 17114783959)) (node (node (lf 5838659591) (lf 1925288) (lf 5838659591) (lf 5838659591)) (lf 12819325083) (lf 140752589553824) (lf 141304358772929)) (node (node (lf 855771350710796430) (lf 125358687682646) (lf 855771350710796430) (lf 855771350710796430)) (lf 140200551833759) (lf 1925347) (lf 3522869)) (node (lf 11342766245) (lf 745549) (lf 9445818464107210014928) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 7315628109) (lf 2023669)) (node (node (lf 113810124972175) (lf 131951999451166) (lf 113810124972175) (lf 113810124972175)) (lf 6863008549520194945170) (lf 135254360244374) (lf 16980599003)) (node (node (lf 1261025489326342152) (lf 12214362166) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 95509714816837451367415836) (lf 108203214782563847118798886) (lf 3318163)) (node (node (lf 123708011454623) (lf 136354743648356) (lf 123708011454623) (lf 123708011454623)) (lf 581699) (lf 8855504637150434525356) (lf 3342661))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 14027448519) (lf 8389566517)) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (lf 11437512784544503578662) (lf 68725718491165) (lf 1153060609606910140)) (node (node (lf 981871590655615122) (lf 125357211287616) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956091) (lf 132506789404901) (lf 3408153)) (node (node (lf 55528894341157) (lf 17047576702) (lf 55528894341157) (lf 55528894341157)) (lf 15369543813) (lf 140203907735727) (lf 3424599))) (node (node (node (lf 11208417415) (lf 139647641436176) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 132506252353743) (lf 8121147447)) (node (node (lf 10537312389) (lf 17046683683) (lf 10537312389) (lf 10537312389)) (lf 16711688361) (lf 69825364418591) (lf 1153061709118554302)) (node (node (lf 846764701413179532) (lf 1925187) (lf 846764701413179532) (lf 846764701413179532)) (lf 96114251522628260181950494) (lf 16712081641) (lf 3195179)) (node (lf 10846928735012479320070) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 3514795))) (node (node (node (lf 15944059559941) (lf 138548935098396) (lf 15944059559941) (lf 15944059559941)) (lf 7084346957107568115856) (lf 1999044) (lf 16577650871)) (node (node (lf 47832447049751) (lf 17047027838) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 106993846205060452603936802) (lf 141304224686305)) (node (node (lf 35736342749213) (lf 131955757547606) (lf 35736342749213) (lf 35736342749213)) (lf 1581121) (lf 62129722662989) (lf 3473719)) (node (lf 11879653541) (lf 1679555) (lf 9445818463007429755056) (lf 3342703)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 13758931085) (lf 2056439)) (node (node (lf 927837190414786694) (lf 1376291) (lf 927837190414786694) (lf 927837190414786694)) (lf 11363716799950764785700) (lf 189124053827670) (lf 16846119099)) (node (node (lf 50029859676187) (lf 125356540198966) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472885) (lf 131407143297191) (lf 3449251)) (node (node (lf 864779649745649808) (lf 15772467302) (lf 864779649745649808) (lf 864779649745649808)) (lf 1630403) (lf 69826572574823) (lf 3293511))) (node (node (node (lf 1006706695) (lf 86871082516496) (lf 1006706695) (lf 1006706695)) (lf 3288719399) (lf 13893165199) (lf 2040053)) (node (node (lf 10403094675) (lf 15302156388) (lf 10403094675) (lf 10403094675)) (lf 12819292311) (lf 12839492372788972978204) (lf 69826438225983)) (node (node (lf 51131384569883) (lf 131954281152576) (lf 51131384569883) (lf 51131384569883)) (lf 35738356146207) (lf 136905372803303) (lf 3277083)) (node (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (lf 56630687883271) (lf 131407143362735) (lf 3293529))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 14027432081) (lf 7986798679)) (node (node (lf 1237015) (lf 12886278208) (lf 1237015) (lf 1237015)) (lf 136352328220840) (lf 53332690051153) (lf 141304359002353)) (node (node (lf 86441664369572614550765582) (lf 16107724912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691307167) (lf 9150666052579048063144) (lf 3326251)) (node (lf 127005338443943) (lf 15638077637) (lf 141303419363561) (lf 3424613))) (node (node (node (lf 112709673787525) (lf 11275583518) (lf 112709673787525) (lf 112709673787525)) (lf 8855301943827363070096) (lf 16376168596) (lf 16712130793)) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 107598678076773038304280644) (lf 141303956250817)) (node (node (lf 53330676293663) (lf 125359358771296) (lf 53330676293663) (lf 53330676293663)) (lf 1441187619047702576) (lf 68726792429645) (lf 3211583)) (node (lf 15637815465) (lf 1794255) (lf 958515) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (lf 1433773) (lf 1679437) (lf 1007715)) (node (node (lf 918828892453707908) (lf 13087522846) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959873587) (lf 5839052823) (lf 2056315)) (node (node (lf 819742003734659206) (lf 12080472116) (lf 819742003734659206) (lf 819742003734659206)) (lf 68723839311917) (lf 9003074085041039229124) (lf 9482770504547611443392)) (node (node (lf 53330676293661) (lf 136354475212896) (lf 53330676293661) (lf 53330676293661)) (lf 12953575601) (lf 132507057823917) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 6376005711) (lf 1859763)) (node (node (lf 26939175837705) (lf 12215148598) (lf 26939175837705) (lf 26939175837705)) (lf 12148170901) (lf 104576584825608357357961242) (lf 14020088513050138345532)) (node (node (lf 87421711769747) (lf 136351656640566) (lf 87421711769747) (lf 87421711769747)) (lf 139100905906333) (lf 9076870068535266164902) (lf 3227913)) (node (node (lf 417827) (lf 16107044971) (lf 417827) (lf 417827)) (lf 15369609413) (lf 69826438291535) (lf 3293515))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 62127843434513) (lf 2007269)) (node (node (lf 1220629) (lf 1925283) (lf 1220629) (lf 1220629)) (lf 16711606453) (lf 69825498701903) (lf 14093884494345342271550)) (node (node (lf 88521223397525) (lf 14362894422) (lf 88521223397525) (lf 88521223397525)) (lf 69823216705567) (lf 15638257833) (lf 3490079)) (node (lf 125906229502117) (lf 13893165191) (lf 9372022478413690945710) (lf 3293533))) (node (node (node (lf 9731907719) (lf 117658213859356) (lf 9731907719) (lf 9731907719)) (lf 132503030849705) (lf 16174948497) (lf 16712130775)) (node (node (lf 3691241495) (lf 15302197348) (lf 3691241495) (lf 3691241495)) (lf 8254906427) (lf 15101198496) (lf 141304358969537)) (node (node (lf 855771900802187414) (lf 17046683715) (lf 855771900802187414) (lf 855771900802187414)) (lf 140200551866527) (lf 1007723) (lf 3424565)) (node (lf 127005875298439) (lf 127557309087880) (lf 141303419347153) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 6241755205) (lf 811059)) (node (node (lf 9961593105863934074886) (lf 126454441230366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550856883) (lf 16510541974) (lf 8523833435)) (node (node (lf 188437) (lf 138550545711156) (lf 188437) (lf 188437)) (lf 68723570810909) (lf 9003074085041038983332) (lf 3227907)) (node (node (lf 106113677910173) (lf 15301697636) (lf 106113677910173) (lf 106113677910173)) (lf 17248559265) (lf 139104127590573) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 5302181903) (lf 8121131109)) (node (node (lf 7674638256168252850312) (lf 1335363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857884217955877012) (lf 68725718605853) (lf 1153060609606975724)) (node (node (lf 120407194820755) (lf 13087801408) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 66527500755045) (lf 3522835)) (node (node (lf 1466531) (lf 16912449643) (lf 1466531) (lf 1466531)) (lf 15369543813) (lf 132507192058063) (lf 3342675))) (node (node (node (lf 10134610055) (lf 15771762704) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 15101206735) (lf 8523817079)) (node (node (lf 29139004465157) (lf 16644333688) (lf 29139004465157) (lf 29139004465157)) (lf 12953493673) (lf 69825364451359) (lf 1153061709118619886)) (node (node (lf 720662262378037388) (lf 15302418532) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216607263) (lf 16712016101) (lf 3211559)) (node (lf 1368103) (lf 127008023109831) (lf 62129722695729) (lf 3318163))) (node (node (node (lf 11342520453) (lf 15771861020) (lf 11342520453) (lf 11342520453)) (lf 132504104607917) (lf 5839151123) (lf 17114783927)) (node (node (lf 5838921751) (lf 16107503728) (lf 5838921751) (lf 5838921751)) (lf 12550824091) (lf 140752589553824) (lf 141304224751857)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 140200551768223) (lf 2056427) (lf 3359031)) (node (lf 92919941079177) (lf 745551) (lf 9445818464107210014896) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 14027432133) (lf 2056437)) (node (node (lf 96217938911367) (lf 136350046027806) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 794711) (lf 16980598971)) (node (node (lf 1269787) (lf 13087719478) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 108203214755541699262988326) (lf 3326211)) (node (node (lf 123705863938193) (lf 138553766936676) (lf 123705863938193) (lf 123705863938193)) (lf 680003) (lf 9298240007368015970476) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (lf 15906349229) (lf 16040730831) (lf 7852564533)) (node (node (lf 3422773267) (lf 15033172003) (lf 3422773267) (lf 3422773267)) (lf 11437512784544503578646) (lf 12839492374438441861196) (lf 1139548161054703804)) (node (node (lf 981886983818403986) (lf 126456722931776) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356211759) (lf 136904835916005) (lf 3424537)) (node (node (lf 55528894275589) (lf 136355548954736) (lf 55528894275589) (lf 55528894275589)) (lf 1630279) (lf 132507191861423) (lf 3490135))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 123709085573265) (lf 8523800679)) (node (node (lf 12147990677) (lf 17046986878) (lf 12147990677) (lf 12147990677)) (lf 105565331554472) (lf 69825364353055) (lf 1153061708850118846)) (node (node (lf 1302559) (lf 1597547) (lf 1302559) (lf 1302559)) (lf 140200686117051) (lf 136905372803241) (lf 3244331)) (node (lf 10847144907794593103878) (lf 14027382981) (lf 13577312605488242360368) (lf 3342691))) (node (node (node (lf 24740957921293) (lf 139648446742556) (lf 24740957921293) (lf 24740957921293)) (lf 8855301943827497320616) (lf 1605780) (lf 2039929)) (node (node (lf 84023517546408279781031942) (lf 100067638165556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738222026805) (lf 15504023779) (lf 141304224686273)) (node (node (lf 2214846481) (lf 136353804124246) (lf 2214846481) (lf 2214846481)) (lf 35738356260913) (lf 62129722662957) (lf 3506487)) (node (lf 11342749833) (lf 1794253) (lf 974965) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 15906480269) (lf 2023651)) (node (node (lf 927837191354310790) (lf 1376419) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363716799950764785684) (lf 1794139) (lf 2072701)) (node (node (lf 10404224882845128286226) (lf 126456051843126) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115557073053) (lf 9076870068535266394310) (lf 3514795)) (node (node (lf 1008911880453062800) (lf 131956831289446) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1859779) (lf 62129856897103) (lf 3162443))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 16040714383) (lf 16712114357)) (node (node (lf 12013707411) (lf 15435874339) (lf 12013707411) (lf 12013707411)) (lf 12282290327) (lf 12839492374438441746460) (lf 14093884496544902529118)) (node (node (lf 51131384602653) (lf 136352327729216) (lf 51131384602653) (lf 51131384602653)) (lf 69823350956079) (lf 16175145191) (lf 3293467)) (node (node (lf 95119098552453) (lf 139654620758136) (lf 95119098552453) (lf 95119098552453)) (lf 12027664488512300269574) (lf 9372026984762366017742) (lf 3359067))) (node (node (node (lf 1140924423) (lf 100066027552796) (lf 1140924423) (lf 1140924423)) (lf 62126769446957) (lf 132506252353741) (lf 7986798647)) (node (node (lf 2080563219) (lf 1376323) (lf 2080563219) (lf 2080563219)) (lf 1531963) (lf 6510338129) (lf 141304359002337)) (node (node (lf 88521357615255) (lf 16643981379) (lf 88521357615255) (lf 88521357615255)) (lf 140200686117039) (lf 1925227) (lf 3457327)) (node (lf 127005875314855) (lf 14027366537) (lf 141303419363537) (lf 3457381))) (node (node (node (lf 112710479126669) (lf 98966650126366) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 1761367) (lf 17249018101)) (node (node (lf 100615985488007) (lf 117659824472116) (lf 100615985488007) (lf 100615985488007)) (lf 68723570860061) (lf 107598678076773038304280612) (lf 141303956119745)) (node (node (lf 2214830097) (lf 126458870415456) (lf 2214830097) (lf 2214830097)) (lf 1441187619047702560) (lf 68726792429613) (lf 3277119)) (node (lf 8560081976655523119240) (lf 1925327) (lf 1007735) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 5436448837) (lf 1007699)) (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (lf 3691405331) (lf 103367511432038389123694614) (lf 8523849851)) (node (node (lf 963857191810515078) (lf 15772057652) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311901) (lf 9003074085041039229092) (lf 9482761497348356702400)) (node (node (lf 4362346513) (lf 138553498501216) (lf 4362346513) (lf 4362346513)) (lf 17248559295) (lf 139104396091565) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 7449747535) (lf 1126035163149254834)) (node (node (lf 114910844559503) (lf 12885426211) (lf 114910844559503) (lf 114910844559503)) (lf 103915996995733) (lf 16846119067) (lf 114852565098911132447113276)) (node (node (lf 102815008792731) (lf 138550679928886) (lf 102815008792731) (lf 102815008792731)) (lf 7084401006900703232156) (lf 9076870067985174806694) (lf 3293449)) (node (node (lf 811043) (lf 16108052592) (lf 811043) (lf 811043)) (lf 13758931077) (lf 69826438291503) (lf 3342667))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 62128917192781) (lf 16443547829)) (node (node (lf 3556941843) (lf 16107044899) (lf 3556941843) (lf 3556941843)) (lf 12953510057) (lf 53332689936415) (lf 141304358985967)) (node (node (lf 103914654638235) (lf 15033172035) (lf 103914654638235) (lf 103914654638235)) (lf 34638307647519) (lf 136905372803301) (lf 3522847)) (node (lf 125906229436549) (lf 15503909063) (lf 1974385) (lf 3342685))) (node (node (node (lf 11342520455) (lf 123155772080156) (lf 11342520455) (lf 11342520455)) (lf 132504104607919) (lf 132506252353681) (lf 16712130743)) (node (node (lf 5838725143) (lf 15436415078) (lf 5838725143) (lf 5838725143)) (lf 12819341499) (lf 17181712544) (lf 141304358904033)) (node (node (lf 855771900802187406) (lf 17047249022) (lf 855771900802187406) (lf 855771900802187406)) (lf 105015642808479) (lf 1941739) (lf 3473717)) (node (lf 6715398561535624495238) (lf 127557309071496) (lf 141303419314353) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 7315497029) (lf 679987)) (node (node (lf 87420906365063) (lf 10604077086) (lf 87420906365063) (lf 87420906365063)) (lf 12282388627) (lf 135254360244374) (lf 8523833403)) (node (node (lf 270359) (lf 139650057355316) (lf 270359) (lf 270359)) (lf 68723570745373) (lf 1892455) (lf 3252619)) (node (node (lf 123705863954589) (lf 15772450916) (lf 123705863954589) (lf 123705863954589)) (lf 1597507) (lf 9298240007368016167116) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (lf 12684992677) (lf 7449862223) (lf 8121131061)) (node (node (lf 7674638256168252833928) (lf 1597603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 68725987057741) (lf 9445872513900345131196)) (node (node (lf 120409073901723) (lf 117660629778496) (lf 120409073901723) (lf 120409073901723)) (lf 35738356244535) (lf 66528037642343) (lf 3293463)) (node (node (lf 1859747) (lf 16913358972) (lf 1859747) (lf 1859747)) (lf 15369609413) (lf 132507192058031) (lf 3359063))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 16174948559) (lf 8121147495)) (node (node (lf 10537312403) (lf 16912449571) (lf 10537312403) (lf 10537312403)) (lf 16711688373) (lf 69825364418639) (lf 9445881521099734106302)) (node (node (lf 846764701413228692) (lf 15435874371) (lf 846764701413228692) (lf 846764701413228692)) (lf 96111964126363120197550110) (lf 136904835899561) (lf 3227943)) (node (lf 56628540203047) (lf 118211393151111) (lf 13577312605488510992464) (lf 3375457))) (node (node (node (lf 11342585993) (lf 131951865233436) (lf 11342585993) (lf 11342585993)) (lf 132504104607913) (lf 6107586579) (lf 16577781975)) (node (node (lf 47830836371475) (lf 16644374648) (lf 47830836371475) (lf 47830836371475)) (lf 16845856923) (lf 1859683) (lf 141304224751841)) (node (node (lf 2214846493) (lf 14362173526) (lf 2214846493) (lf 2214846493)) (lf 7084410014100092207262) (lf 1941613) (lf 3408183)) (node (lf 11879653543) (lf 12175328519692063703106) (lf 8892402629997261095088) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 15906513101) (lf 2007267)) (node (node (lf 113810124955783) (lf 138549069316126) (lf 113810124955783) (lf 113810124955783)) (lf 33538661834789) (lf 991319) (lf 17114816731)) (node (node (lf 17044376608787) (lf 117659958689846) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472891) (lf 128108608413863) (lf 3350935)) (node (node (lf 123708011454621) (lf 139653278580836) (lf 123708011454621) (lf 123708011454621)) (lf 811075) (lf 9298226494919463764140) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 14027448463) (lf 16980582645)) (node (node (lf 82814444134824463330082835) (lf 15033720928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437512780695877238806) (lf 12839366271999406604316) (lf 1153060609204256956)) (node (node (lf 981886983952621714) (lf 12885778496) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356211743) (lf 15638257893) (lf 3490073)) (node (node (lf 10773132750418740527108) (lf 138554572243056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 56630687948871) (lf 140203773452495) (lf 3539287))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 15101206733) (lf 8523800663)) (node (node (lf 12147925125) (lf 12080971828) (lf 12147925125) (lf 12147925125)) (lf 136352328237236) (lf 105784551419033653416149022) (lf 1148555360443678910)) (node (node (lf 52229017165847) (lf 1925315) (lf 52229017165847) (lf 52229017165847)) (lf 106115691372703) (lf 16175145129) (lf 3260715)) (node (lf 100617059377319) (lf 13356277897) (lf 13577312604388730732592) (lf 3375461))) (node (node (node (lf 42333143965709) (lf 10603487262) (lf 42333143965709) (lf 42333143965709)) (lf 8855234388183685070992) (lf 1998996) (lf 1693419988264583272)) (node (node (lf 100615985488019) (lf 105565196386356) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311931) (lf 1876069) (lf 141304224555201)) (node (node (lf 4362346527) (lf 138552827412566) (lf 4362346527) (lf 4362346527)) (lf 35738221944865) (lf 68727060930637) (lf 3522871)) (node (lf 15637749925) (lf 1925325) (lf 1007733) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (lf 3288702989) (lf 1062963875027648652) (lf 2023603)) (node (node (lf 1187857) (lf 12080021539) (lf 1187857) (lf 1187857)) (lf 11363716796102272647188) (lf 6376104027) (lf 14020088513050675347548)) (node (node (lf 10404369013426501156891) (lf 12214689846) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139101174472877) (lf 9076870068535266394278) (lf 3547567)) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 62129856897071) (lf 3195211))) (node (node (node (lf 4764803079) (lf 11275468816) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 1071971074416623758) (lf 16980549861)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 9076653868811560468630) (lf 69825498701915) (lf 14093884496544902529086)) (node (node (lf 85835946946058649289785356) (lf 138551351017536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823350956063) (lf 132506789404841) (lf 3440925)) (node (node (lf 125905692598437) (lf 139654889193596) (lf 125905692598437) (lf 125905692598437)) (lf 12027736546106338197510) (lf 9372026984762366017710) (lf 3178845))) (node (node (node (lf 1140924421) (lf 105563585773596) (lf 1140924421) (lf 1140924421)) (lf 62126769446929) (lf 123709085556881) (lf 7986667575)) (node (node (lf 3691175955) (lf 1597608) (lf 3691175955) (lf 3691175955)) (lf 4228358203) (lf 12986944728738600452128) (lf 141304359002305)) (node (node (lf 105014166282395) (lf 16644595832) (lf 105014166282395) (lf 105014166282395)) (lf 140200686117023) (lf 893035) (lf 3178801)) (node (lf 127004935774343) (lf 127557309087940) (lf 141303419363505) (lf 3539301))) (node (node (node (lf 112711552868493) (lf 100066161770526) (lf 112711552868493) (lf 112711552868493)) (lf 3691421747) (lf 6376054867) (lf 16712114409)) (node (node (lf 118208171532423) (lf 123157382692916) (lf 118208171532423) (lf 118208171532423)) (lf 35738221977645) (lf 107598678058756990325784612) (lf 141303419248833)) (node (node (lf 4362346525) (lf 15033262176) (lf 4362346525) (lf 4362346525)) (lf 11806208975238779502624) (lf 110016382146554406048989228) (lf 3309887)) (node (lf 385069) (lf 1794243) (lf 974947) (lf 3539313))))) (node (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 6241787981) (lf 1007667)) (node (node (lf 17043571204103) (lf 123155906297886) (lf 17043571204103) (lf 17043571204103)) (lf 12282405043) (lf 16510542022) (lf 8389615707)) (node (node (lf 963870386419851410) (lf 131953475846196) (lf 963870386419851410) (lf 963870386419851410)) (lf 33538661785629) (lf 8707908163813707907236) (lf 3162371)) (node (node (lf 6510092321) (lf 139653010145376) (lf 6510092321) (lf 6510092321)) (lf 12953559201) (lf 132507057627309) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 6375989319) (lf 2007157)) (node (node (lf 6493974569610265067656) (lf 12886237248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058197) (lf 16779010202) (lf 14020088509751603462204)) (node (node (lf 120407194837147) (lf 139650191573046) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401697948) (lf 1908841) (lf 3293455)) (node (node (lf 1351843) (lf 16643981419) (lf 1351843) (lf 1351843)) (lf 1876165) (lf 110620845065368920025317422) (lf 3211601))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 62127843418129) (lf 2007221)) (node (node (lf 3557007381) (lf 16107462768) (lf 3557007381) (lf 3557007381)) (lf 16711688375) (lf 69825498701855) (lf 141304358953199)) (node (node (lf 103914654638229) (lf 15033983072) (lf 103914654638229) (lf 103914654638229)) (lf 69823216672815) (lf 16175145189) (lf 3178789)) (node (lf 6641602578041397330052) (lf 14430036103) (lf 62129856946281) (lf 3211615))) (node (node (node (lf 92918464454789) (lf 125354795368476) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 8855446076609906966672) (lf 17114783975)) (node (node (lf 3691175943) (lf 1376363) (lf 3691175943) (lf 3691175943)) (lf 12685107355) (lf 140752589553824) (lf 141304358904001)) (node (node (lf 855771900802154638) (lf 123159664394326) (lf 855771900802154638) (lf 855771900802154638)) (lf 140200551833775) (lf 1958123) (lf 3506485)) (node (lf 8486322024707295297670) (lf 647245) (lf 141303419117745) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 5167947789) (lf 111830139851395718072385586)) (node (node (lf 113809185431687) (lf 15771877406) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 135254360244374) (lf 17114833147)) (node (node (lf 270357) (lf 105565330604086) (lf 270357) (lf 270357)) (lf 95509714830349899919622172) (lf 108203214782563847118798918) (lf 3293443)) (node (node (lf 123705863954577) (lf 131956697071716) (lf 123705863954577) (lf 123705863954577)) (lf 565315) (lf 9298240007368016167084) (lf 3293509))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 7449731087) (lf 8389566565)) (node (node (lf 1204243) (lf 14362001443) (lf 1204243) (lf 1204243)) (lf 11437260579116744491030) (lf 68725987057693) (lf 1153060609606975676)) (node (node (lf 837756402579759250) (lf 123158187999296) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356244511) (lf 66528037642341) (lf 3375385)) (node (node (lf 1351717) (lf 17046683755) (lf 1351717) (lf 1351717)) (lf 13758931077) (lf 140203907735759) (lf 3408215))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 14027448465) (lf 8121147479)) (node (node (lf 12147925139) (lf 16912769148) (lf 12147925139) (lf 12147925139)) (lf 16711590057) (lf 52232641437727) (lf 1153061709118619838)) (node (node (lf 846764701413228684) (lf 15436636262) (lf 846764701413228684) (lf 846764701413228684)) (lf 96114251527134608856825886) (lf 15638241449) (lf 3162411)) (node (lf 56628540137479) (lf 127008023044231) (lf 13577312605488510992432) (lf 3490145))) (node (node (node (lf 756683911430455428) (lf 136349911810076) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030800529) (lf 12470404365078690807826) (lf 16577781943)) (node (node (lf 47832446984211) (lf 16912810108) (lf 47832446984211) (lf 47832446984211)) (lf 9224227824150620029082) (lf 6913040483) (lf 141304224751809)) (node (node (lf 18144022470673) (lf 15772336214) (lf 18144022470673) (lf 18144022470673)) (lf 9371810785588751548590) (lf 68727060930661) (lf 3424567)) (node (lf 11342766217) (lf 1695949) (lf 9445818464106941382832) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 15906480325) (lf 2007219)) (node (node (lf 113811198828687) (lf 139648580960286) (lf 113811198828687) (lf 113811198828687)) (lf 11363464594523139899412) (lf 991329) (lf 17114816699)) (node (node (lf 32437673631771) (lf 123157516910646) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021021) (lf 127008828350631) (lf 3416479)) (node (node (lf 123708011454609) (lf 15435915366) (lf 123708011454609) (lf 123708011454609)) (lf 1614019) (lf 1957999) (lf 3227975))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 16040714439) (lf 16712114405)) (node (node (lf 10134659219) (lf 15301640227) (lf 10134659219) (lf 10134659219)) (lf 11437512784544503480342) (lf 12839492374438441861148) (lf 2089087)) (node (node (lf 1286173) (lf 15772155968) (lf 1286173) (lf 1286173)) (lf 69823350956087) (lf 128108608659625) (lf 3522841)) (node (node (lf 10773348923200854310916) (lf 139654083887216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 47834057990151) (lf 140203773452463) (lf 3178841))) (node (node (node (lf 7305658333200028598407) (lf 11275567132) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 16174948557) (lf 8523800631)) (node (node (lf 810733704834072708) (lf 12215189558) (lf 810733704834072708) (lf 810733704834072708)) (lf 136352328237224) (lf 1843297) (lf 141304359002361)) (node (node (lf 86441664369572614550798358) (lf 16107044931) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117047) (lf 16712016041) (lf 3309867)) (node (lf 96218610196615) (lf 14027382921) (lf 141303419363565) (lf 3391845))) (node (node (node (lf 86321394720901) (lf 10940039198) (lf 86321394720901) (lf 86321394720901)) (lf 8855301943827497287824) (lf 16376168596) (lf 17249018103)) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (lf 33539064504349) (lf 59930430971941) (lf 141303956250849)) (node (node (lf 6509830175) (lf 139652339056726) (lf 6509830175) (lf 6509830175)) (lf 11806208975238779502624) (lf 68727060930605) (lf 3277117)) (node (lf 11879653513) (lf 1695939) (lf 958547) (lf 3441009)))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 1695823) (lf 2056419)) (node (node (lf 26939175854089) (lf 12080930868) (lf 26939175854089) (lf 26939175854089)) (lf 93091568025196665124454420) (lf 6241869907) (lf 14020088513050675347516)) (node (node (lf 10404369013426366930962) (lf 15772074038) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139101174472861) (lf 8781695141208057757862) (lf 3383707)) (node (node (lf 303139) (lf 138553901154406) (lf 303139) (lf 303139)) (lf 1459208065340948484) (lf 69826572574799) (lf 3244363))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 1712209) (lf 2072821)) (node (node (lf 12013756563) (lf 1925155) (lf 12013756563) (lf 12013756563)) (lf 12953510069) (lf 69825498701911) (lf 14093884496544902398014)) (node (node (lf 85837127663781805736280084) (lf 139650862661696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576148511) (lf 16712016103) (lf 3490077)) (node (lf 125906229469349) (lf 14430101703) (lf 8855513644349823500462) (lf 3195229))) (node (node (node (lf 1188959098322862084) (lf 10469531676) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11216124826914795126800) (lf 16175079633) (lf 17114800375)) (node (node (lf 5838659603) (lf 14362673238) (lf 5838659603) (lf 5838659603)) (lf 4094124083) (lf 141302345375905) (lf 141304358969585)) (node (node (lf 7010483411371519295630) (lf 16912449603) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 105015911309471) (lf 909419) (lf 3375413)) (node (lf 127005875364007) (lf 114362498449544) (lf 141303419347177) (lf 3359079))) (node (node (node (lf 918820095555379332) (lf 105563719991326) (lf 918820095555379332) (lf 918820095555379332)) (lf 3959857203) (lf 6376054855) (lf 17249018089)) (node (node (lf 118209782210711) (lf 125356405981236) (lf 118209782210711) (lf 118209782210711)) (lf 35738221977629) (lf 107598678076771388835266596) (lf 9482770506747171700928)) (node (node (lf 6509830173) (lf 15772418144) (lf 6509830173) (lf 6509830173)) (lf 1441187619047604256) (lf 139104396091621) (lf 3375425)) (node (lf 483373) (lf 1925339) (lf 974931) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5c44dfc33506f5 0x270e17886b29383 0xd244e2c6850d7d 0xd6c10a49c78cae) (w 0x207c3eb435b86a6 0x1ac24e4c7f50faf 0x121a358c6b50c26 0x20ac3d646b58cd2)) (q (w 0x144c30582b49397 0x273e415876a939b 0x20724e8c4c7138d 0x185428549d3903e) (w 0x1d1c0db45078a0e 0x142e00287070e12 0x1af204cc2530131 0x23c05449d58b32))) (q (q (w 0xaca047c4010106 0x1dcc35f89d78c0e 0x1ecc38c871b105e 0x33400c47b18f62) (w 0x276623884750066 0xaca4edc63f08e9 0x277e07889dd84fa 0x278631f868f0d55)) (q (w 0x20a24f1c6690915 0x279e40d89e59056 0x195426886a10d7e 0xefc24449e98d0a) (w 0x27b61d4847693d7 0x27c630989ef81aa 0x1a744f9c9d30fe9 0x31c14d49f58b9a)))) (q (q (q (w 0x18342fb82ff13ef 0x1bbc376892e8bef 0x261437d893c93f3 0x13bc28749f993f2) (w 0x20a4415880a93f7 0x1a3c36e86ae93fb 0x224c0c8893a93ff 0x204439e4a019306)) (q (w 0x207c3c0473d8ec6 0x281640c879c9407 0x1aba503c45f09c1 0x20ac3e64a098d1e) (w 0x1ffc30747cd9052 0x18d4340471f8e3e 0x282e31c86808fff 0x644506c6e909c9))) (q (q (w 0x1a3c19086ae941f 0xdac10a43218db6 0x284e36b86809423 0x174a50ac8110ec5) (w 0x273c3af4a178a5a 0x286e2d486cc9433 0xa7a50ec54f0a05 0x148250fc1410e7a)) (q (w 0x28861e2866d03b6 0x1f3a511c3c50a41 0x280c3b047cf8fa2 0x289e34286ba944b) (w 0x1af2514c3a108e1 0xf1c2474a2b8d0a 0x852516c669091f 0x69c0dc81bf131a))))) (q (q (q (q (w 0x28be1e384888373 0x1dfa518c3370d7d 0x1b6c5044a339056 0x28d629589789413) (w 0x1dfa51bc82b1035 0x9041584a39939e 0xe842394241848a 0x28ee22f84ea848b)) (q (w 0x1aca51ec27d0539 0x17e414b4a3f8ada 0x198c4bb42978542 0x20ac3f942a18cbe) (w 0x242a521c7df1483 0x1ac2522c63b0c6a 0x1c443964a478afe 0x1cb651c837e8e23))) (q (q (w 0x1aba38dc71b0e7d 0x207c3fa473f8c7e 0x292e4e485d49493 0xfb43ab87cb0f45) (w 0x33c00c4a4d8402 0x29461e38018949f 0x1d6218cc3190d5d 0x20323acc2010e2a)) (q (w 0x26ea529c761103e 0x1f344e34a558caa 0x104c1f147cd89ba 0x207c3b04a5787c2) (w 0x232c4ae801894b3 0xe84066847292bb 0xd861b0821494b7 0xdfc52eca331051)))) (q (q (q (w 0x166429489f494bf 0x2942530c6850ade 0x20444074a518732 0x19d4532c78314c7) (w 0x1f7a534c37f14cf 0x29b63ea8a6b9056 0x802537c691094d 0x18fc50447578eae)) (q (w 0x2906520882894e3 0x29ce2cc86c3142e 0x170a53aca410d79 0x1bf42f74a77886e) (w 0x29ee09484a694f3 0x29f63298a5d13a9 0x1d8415987170ed9 0x19443168a3d04fa))) (q (q (w 0x21dc441801894ff 0x2a0625781409107 0x11d2541ca3906f5 0x28544104a858c72) (w 0xc2c350829b142b 0x2a1e31880c7095e 0x1a82544c8111041 0x3545274a8b942a)) (q (w 0x12bc2b786a6949f 0x1b5c36f897512e2 0x20841bd833712ee 0x1d8c38b87190f02) (w 0x24b413e829b0ec2 0x18cc0ed82d1122a 0x2a3625786a08e33 0x24b238cc71911bd)))))) (q (q (q (q (q (w 0xc2c17f89750dde 0x2a460188472951f 0x14240f48231038e 0x1c644b483a70a06) (w 0x6a447d80c7151e 0x5fc33086390d02 0x1c6452784748e33 0x218a38cc6390352)) (q (w 0xf1431c871913b2 0x145402a81a90732 0x289414d47198a2e 0x2a3e4e7881a949f) (w 0xdea549c3370561 0x2a0c1584a958efe 0x207254bc657066e 0x2a661bd8a039406))) (q (q (w 0x189254dc3a70a11 0x1c744134a9d8d32 0x1c662498718953f 0x1fb61f68a050fd9) (w 0x1540d4839913b1 0x1dd454f869e9543 0x2a8e34786ca953f 0x1dbe41788110edd)) (q (w 0x143a988090e15 0x14241188592954b 0x9f414c4aa78a06 0x2aae40e869e9553) (w 0x129a556c60309f5 0x9f41584aaf824e 0x852559c6571563 0xdba18bc3170646)))) (q (q (q (w 0xdbe0b3816105d2 0x302389c7150e25 0x1f443d942898512 0x1ece342869c8e2b) (w 0x1892559c3371565 0x1a143504ab58d22 0x2ae616888de956f 0x2aee48c856f1241)) (q (w 0x1a8255ec56f12e1 0x28941bd4abf9532 0x1002561c29b1583 0x17bc2f584310b0e) (w 0x8ac2f44ac58732 0x19744ef4ac78bde 0x17a4563859493bf 0x92c0f681e4958f))) (q (q (w 0x2b2634b82148497 0xe04565ca030d3d 0x1a7a566c3010c62 0x1c5c5554acf8aee) (w 0x2b462e4869e9557 0x2aa39bc71d0e6d 0x1c2c0024ad38136 0x18dc281470b8e1a)) (q (w 0x2b56206869c8e1b 0x1dd256bc25506fd 0x76410a47758e3a 0x1da638e876895b3) (w 0x2352552caa50401 0x1d4c1004adb85a2 0x2b7630582b08ea7 0x13e256fc32b0da9))))) (q (q (q (q (w 0x1e7c1f64ae18c06 0x280e50186a68f3f 0x2aba3fcc7fb0ff1 0x1c743fe4ae38d2a) (w 0x2a4a38ec7890baa 0x1cb45494ae58cae 0xa42396c657066e 0x162c2824a93817e)) (q (w 0x195c07182b695cf 0x2bae30386be95d3 0x1c1e38487070009 0x2b22384c34915d1) (w 0x49c2004ac98ad6 0x1cce408873295d3 0x92a576c68f0d99 0x1804157424b8352))) (q (q (w 0x28cc3d642af856e 0x1eb60618474856f 0x2b7a519c3b10a11 0x48c0a64adf8d06) (w 0x2bc631c8aa095df 0x2bce14d86070d41 0x1c5e38b8761103a 0x1b5413d832b1585)) (q (w 0x11ca57ac6950c4a 0x48c0604af78762 0x2bee1468af9819a 0x2bca57ec3630da9) (w 0x2bce31888250ece 0x58257fc1270299 0x2b0414c41618172 0x2c0e2b7869c9603)))) (q (q (q (w 0x2c1617682eb0c49 0x2c1e2bb83090d3d 0x1f1e1f68a050f8d 0xca234bc69715f9) (w 0xa6a193c327040e 0x28e415743299432 0x14545054a0586fe 0x198450545158cc2)) (q (w 0x58c21c8ae895fb 0x276221cc39902ce 0xa6c06388730c72 0xad43b5882b0ebe) (w 0xf144bb865d01d6 0x1541cc81a90396 0x1bec49f83010c62 0x1c644c386ed137a))) (q (q (w 0x76c493827d0a2a 0x105c282476b91e2 0x11ca574c50913b3 0xb3c4784b09873a) (w 0xf923b5c76b121a 0x2bc44324b0b8052 0xe02578c719018e 0xad2586c30502fa)) (q (w 0xc0413e8af10652 0x1b5c4c281cb0c62 0x76c48b86e3125e 0x1dac370871911c2) (w 0xb3c47e4b0f8a2a 0x245c32e80eb161e 0x1b8438c88e103b6 0x1b844b385150ed6))))))) (q (q (q (q (q (q (w 0x2c3e38c85150ed6 0x1b84588c2cf11c1 0x2c4e38c85150ed6 0x1f434f856d046d) (w 0x1b5420082150d06 0x9744248af50d2e 0xdec1c088870656 0x2194193817d1382)) (q (w 0x208412581e91542 0x1d8c40f88110f02 0x9f4578829b0ec2 0x2c4c47e86310602) (w 0x1541cc86610352 0x1b7c4c085190a2e 0x24bc36b898512fe 0x76c48b81d90dc6))) (q (q (w 0x1b8458783cb11c2 0x1f638c85150ed6 0x1f52125c5fd09f1 0x19ec03e43279056) (w 0xcf435f407d8a2a 0x10542f5451589a2 0x29d42e745178bde 0x17f62cc86ba8a33)) (q (w 0x1d8608b81191499 0x174a193c3271051 0x204441747639482 0x14cc27985208ed7) (w 0x2a243ec48298cc2 0x1232550c69f14eb 0x2572578c67101f2 0xd5c3674af581f2)))) (q (q (q (w 0x852589c671161f 0x1f7a189c3130636 0x144434f87df946e 0x28de31784ef0ade) (w 0x293258ac4370b81 0x1fda58bc5a30b4a 0x14443f185cf1022 0x1a142cc8a368fef)) (q (w 0x2c6626889c6946f 0x143a58dc9c90b9d 0x20443ec4b1d8c06 0x1dae3b587e28fb3) (w 0x2a923f2c7fb0fc9 0x45c08a80870112 0x21e0b7815702b2 0x1f6a044c56f0d3d))) (q (q (w 0x2a2440741178ff6 0xbba3edc6a102df 0xe7427e42ef824a 0x2a263748b12901f) (w 0x1492589c0490a41 0x1c4c0024b1f8cda 0x2c86333851c8e27 0x27a2591c6550a29)) (q (w 0xd9c1b049e9867a 0xdf452e86c286c3 0x13bc28843678b32 0x2c961e483e286fb) (w 0x2c9e41987150909 0x173a594c5990b9d 0x1e2240ec81d1492 0x13bc28947898f16))))) (q (q (q (q (w 0x246048843c9493 0xf8a595cac90d99 0x41a596c45f0a76 0x1f8a083c109001e) (w 0xe8c28141099022 0xc5410a47e38b02 0x1e2c3a24315863a 0x20463278a548e8b)) (q (w 0x145252ac3c91659 0xc1442d45158d0a 0x16c45644b2d924a 0x1b3a597c6d30d9e) (w 0x181c34182b30656 0x145419e8a5e9663 0x1a5c5088b2e94bf 0x1b3a508c6670b52))) (q (q (w 0xd8e564821506c6 0x1b4636886190da5 0xa4204cc43b0131 0x159c2e142918356) (w 0x16ee2b385ba8b87 0x16fa1e8c39907a1 0x159c2de45bf8ace 0x7960d481e48b7b)) (q (w 0x17020f3c1a903cd 0x15942c645c18ace 0x16462b285908b1b 0x163a2c9c5650b25) (w 0x15942ca458f8aca 0x71e0d381c68b2b 0x29da0e4c1a70391 0x198c50546d38ace)))) (q (q (q (w 0xbae1758a9294ef 0x15f2549c5671629 0x6840e8457d8aba 0x74e0d081d283a3) (w 0xeea237c39308dd 0xe441de43bb8722 0x6d60cf81b4877b 0x169a1cfc38f073d)) (q (w 0x158427845a78abe 0x6de0cf81b689e3 0xc822b0c62d1479 0x3f451643218c82) (w 0x28f63218a9a945b 0x28ca54dc63d15cd 0x194c4ea4a338c86 0x28c632b8a3095cf))) (q (q (w 0x1ec228ac6550a29 0x82456247b18cae 0x10e60c68438958b 0x270a51bc529146d) (w 0x19345394b158c7e 0xd9e329836694e7 0x2c5a52fc65514bd 0x17ec5984b178abe)) (q (w 0x23e009808e9663 0x12285c19f0a15 0x1ca405a40058e1e 0x2d639580b48e1f) (w 0x802394c74f0401 0x1d54100472b8ea2 0x9263ad82488403 0xfb23a7c79b07d9)))))) (q (q (q (q (q (w 0x1e841f647518f3a 0x1d6e3d183ec8eab 0x11ba1f6c7a507d9 0x1eac237479b8f52) (w 0x128e3dd84a288df 0x183a278c7d309e1 0x201c307479d9002 0x1e8e402860e8f43)) (q (w 0x128a307c8030c1d 0x207c3ce44a39056 0x9263fd82488f3b 0x1d0a39ac7d10e69) (w 0x1f4438747438fa2 0x1d063c587408e1f 0x1e4a05ac78b0169 0x205c394478b902e))) (q (q (w 0x1d3e40b874e8e53 0x1caa3c9c8190f7d 0x20643a8472b9032 0x1c8e40487228ea3) (w 0x1d323a4c8090e91 0x20243cb474d9012 0x1e6e404879a8f2f 0x1d52100c7ef0401)) (q (w 0x1f2c39247558fde 0x1c9e3e587268e4b 0x1e3a39dc7cb0e75 0x1f2c3cc478f8f96) (w 0x1e963e587b88f33 0x123d4c7cb0f85 0x1f2c3ad40058f96 0x1eae4aa80188eb7)))) (q (q (q (w 0x621fbc3f70031 0x22a400c4397872e 0x1eee4a980188f73 0x621c6c38d0031) (w 0xe6c00c43998732 0xfc61f880188737 0x621fec3fd0031 0x252c00c47bf91ba)) (q (w 0x1f2e49580188f87 0x623e8c9610031 0x256400c47d392ca 0x1fee4a180188fdf) (w 0x62400c9130031 0x251c00c4803929e 0x201e47c8018900b 0x62404c8450031))) (q (q (w 0x5c200401990c2 0x205e4568400802f 0x1002006c00d0801 0x230c40b40138026) (w 0x1eae46187aa8803 0x1ee2175c1ab05d5 0x23043dd47b9833a 0xe36455838c8f77)) (q (w 0x13c21cdc1ad0735 0x226c3df44f1834a 0x1f0e45c87c28f7f 0x1f423e5c8a70f95) (w 0x234c3e947d1919e 0x1fbe46387ee8fa7 0x20023fdc8b10ff5 0x22f440148019146))))) (q (q (q (q (w 0x201645a88049007 0x2022403c89f100d 0x215400c48099076 0x205e3298a368033) (w 0xe02047c007011d 0xcf4534481994ce 0xbfc1808870903f 0xa0413f8aa49057)) (q (w 0x151c1d383e49077 0x5c4ae484588be 0x21864d4800d0026 0x1482044c62f0111) (w 0x22b60ed88a98cde 0x1644461c2330d5d 0x22409c869c91bb 0x20b43a289d302ae))) (q (q (w 0x13441a48b19106a 0xa6a47cc56f0d0a 0x244e13e867514a6 0x2062495ca6506f5) (w 0x24ac33a494385fe 0xf8a4a3c33d1257 0x17aa4a5c45f0aaa 0x24024a7c53d0b52)) (q (w 0x249a4a9c9070b32 0x29a24aac33d066a 0x299c4e0495984ba 0x14ac297899a92c3) (w 0xc04182885892cb 0x237646e86aa946f 0x294e314862b1325 0x2996315862d11fd)))) (q (q (q (w 0x1a3c238841711b9 0x23e2534c63f13c2 0xca44ef48f98c5e 0x76c28e49df84fa) (w 0x2c662cb86bc954b 0x1a72599c78d073d 0x1f5c4e984fb0c06 0x1a3c3674b358c5e)) (q (w 0x2ce606e870a966f 0x1aba59dc5710b99 0x1a445574b3d8d06 0x30607b80c0967f) (w 0x2d0606e82850565 0x1dda5a1c669166d 0x20a188c3110402 0x3fc24540838832))) (q (q (w 0xd2426386c28833 0x33c06a838c968b 0x2d260698474968f 0xefc35a4b4b8c82) (w 0x2e406a8a50969b 0x21842538475090e 0x232c3208b4d1452 0x10625a7c6690d1e)) (q (w 0x4c3e94b518ce2 0x2b25a9c9b1001a 0x143a5aac07700d2 0x2d662778b578b32) (w 0x67c0d284fb116d 0x39e0738b3896b7 0xaca59cc3c510d1 0x3f45174b5d81c6)))))))) (q (q (q (q (q (q (q (w 0x2d863a2815696bf 0x257c5b1c56f09f1 0x2d961c783951292 0x1dea5b3c6850111) (w 0xd3e16e834f0402 0x1a82247c0fd091d 0x2dae17d8b698d12 0x25724f7c64713dd)) (q (w 0x2bd25b6c0f701fa 0x8f435e4af58202 0x8f43614b6f8476 0x3fc2464b718476) (w 0x2dd61e6801296e7 0x19b45bbc3c5090d 0xe7c389879096f3 0xaba011c38f0046))) (q (q (w 0x144a5bdc23b0472 0x8e41be40418082 0x45c4094b7d847a 0x10601f804096ff) (w 0x17ba5c0c405073d 0x13bc27c4b838b52 0x158c2af86ba970b 0x2e261e2851a970f)) (q (w 0x1a7a524c64d1491 0xdea5c5c57b0436 0x191c5a44b8d8662 0x2e46570869e971f) (w 0xdea5c9c035072d 0x2e2a5cac2f5065e 0x1c125c5c57b155a 0x1c1636786d50b52)))) (q (q (q (w 0x2e4a5cbc0d50fa1 0x3fc15e4b93834e 0x2e6e34686bc9733 0x204a5cec0e30569) (w 0x5c1cc4b9f8fca 0x1d6c3f5857c9743 0x1fae3f885a68afb 0x2e323f8c35b0d99)) (q (w 0x4c3fd4b8d85ea 0x2e8e4b78017001a 0xd425d2c09b0151 0x2bd424543518ef6) (w 0x404246477b8ce2 0x2e9e33883c715eb 0x1b025d4c3c70d69 0x2974360c6c30bf6))) (q (q (w 0x1a4c35946c386fe 0x2eb63b586c09757 0x28c25d7cb6d0911 0x273c4f282b30c0e) (w 0x9941ad8b2a9763 0x1afa132c6e704d6 0x29d427c426b93ca 0x15e4202869d14eb)) (q (w 0xd041594b2b8c5e 0x2ed62cb86ba9767 0x14ec5dbc3c507c5 0x113422b88609773) (w 0x2ef63b789d09777 0x33c23a4bbf8e12 0x2a6654c8ab69783 0x16b42914bc3866e))))) (q (q (q (q (w 0x2f1e0098b92978b 0x2f26365861f0a35 0xac45e5c7750fd1 0xdae1b58b2e979b) (w 0x2afe2578305157d 0x1e7a565cacb06f5 0x2d4a25ec4c3097a 0x1af2597c9b1002e)) (q (w 0x27944e24b538cae 0x2f4639a8110979f 0x159c2b586cb1361 0x34c06a801897a7) (w 0xefc1e38ba097ab 0x5c00987ee9743 0x273c1594bd7934a 0x195c5d84bd98efe))) (q (q (w 0x2f6e06783989763 0xf925eec2030b21 0xe021d2c459074a 0x280e18185771406) (w 0x121a5efc3c50911 0x18c1f14be1877e 0x2f9622783e297c7 0x10025eac0cf17a9)) (q (w 0xe6c1cc81ab156a 0x2ec619b8bb0956b 0x148428d824f03c9 0xe9603483a497cf) (w 0x18e031846307c5 0x119e1f18a5708cd 0x2fa61f1802b07b9 0x16fa5f5c0cf08ed)))) (q (q (q (w 0x1141ef4bed84a2 0x1a1453e837e97df 0x2fc6080848894fb 0x29a563c5af158d) (w 0xcf43614bf3811a 0x1b7c3404bf5898e 0xecc1f14bf78cbe 0x2fee071888497f3)) (q (w 0xdfa5fec4330b81 0xcd41594bff96fa 0x10c1dd4c0181c6 0x301624b893a9807) (w 0x301e071833502b1 0x196c19981cd0561 0x302e0e782b49813 0x1d5c3a9800501ce))) (q (q (w 0x1094210850e981b 0x38c19a82ae884b 0x303632d8c0c981f 0x1adc28d807d0a39) (w 0xc0434f407d8cbe 0x304e22584e89823 0x23e260ac79d1059 0x18e423b48f981e2)) (q (w 0x15bc3428518982f 0x30662bf86aa8a33 0x2e4260dc7f90ba5 0x16a41324c1d8ade) (w 0x15e435242658cce 0x2c4e0238b128d4b 0x307631983011839 0xc042b78a750d4d)))))) (q (q (q (q (q (w 0x14bc4754a758c66 0x1b745764c1f91c6 0x30862cc86c095db 0x23aa611c33d098e) (w 0x1afa612c8e50a5a 0x1c6428e4c278bea 0x13cc38647198a36 0x19544e24c298a66)) (q (w 0x30b624988de9857 0x30be06a80cf0f7d 0x17f2618c31f13fd 0x18bc5b145fd8ca6) (w 0x29042e64b6389de 0x30ce2cc85fd1483 0x17c261ac3a708e1 0x125446f4c3788be))) (q (q (w 0x30ee3b586bc9873 0x30f6277852909f5 0x30fe270838b09c5 0x68c1584c418896) (w 0x1bec27242b18342 0x11c401984749887 0x236a623c639188b 0x312e4948c4985a2)) (q (w 0x23dc626c2cf11b5 0x1d141a48156989f 0x31464e884c7106a 0x311c23a80b90719) (w 0x124c4a24c538c72 0x2b4656886bc98ab 0x1e04416881b06f2 0x9f4180879d0e3e)))) (q (q (q (w 0xcdc34283950726 0x14542688b2698af 0x19741c9839101e2 0x31663238474964f) (w 0xcc06b4c5b968e 0x11d462ec4710172 0xc2c295891298bf 0x18fc321895f1292)) (q (w 0x18b442f8c5f018e 0x11ca62fc65111ee 0xe34630c0d10752 0x2de44a68c5f0252) (w 0x256c62d84951282 0x11d2094c91118a6 0x2202629c48b0c22 0x1b3c598835d01c6))) (q (q (w 0x2cc634289630cd2 0x251262dc2cb11b5 0x2dfc27c4c5f892e 0x31963788a0698c7) (w 0x14bc631cc630ce9 0x319e1ca838f0c56 0x1c7c54a4c698ade 0x1b944b18685066e)) (q (w 0xe4c27184e102d6 0x2a56180827d072a 0x16d4635c3c10a35 0x16a43654c6d8cce) (w 0x2d843da4c6f8cce 0x2d8622584e28f6b 0x1212638c66d1711 0x1ed61c983910f6a))))) (q (q (q (q (w 0x31ce00b800d0719 0x19b42464c7588a2 0x31e6406867498ef 0x1ac263dc6850f3a) (w 0xc7c3574c7d863e 0x31d622d8c7498ff 0x255a640c3a708ed 0x1b42641c6fd18d2)) (q (w 0x1bd462f4c858b5e 0x2de44a64c878d5e 0x321a645c52b1913 0xbc4185895f0c7e) (w 0x1e7434180c71226 0x19d4406839304fa 0x321e1ca862d0ca2 0x2cc2646c63f0d65))) (q (q (w 0x1a144ab89630dce 0x2504646895f16ca 0x1a0c40a8775092a 0xe3c3eb84f90ada) (w 0x19d4406879d1292 0x2cc61c98651072a 0x16c437386690fe1 0x2d94342895712c6)) (q (w 0xc7c18d831312be 0x1a0c643885f1662 0x19d440687d70f3a 0x22ac24a89411916) (w 0x19441ca839312a2 0x23dc316891104fa 0x1ab22d8c94918b6 0x162c31e868f063a)))) (q (q (q (w 0x2e4068838c8d5b 0x2cc63218c810fe3 0x190c5988c5d1901 0xb522d8cc5b0b62) (w 0x31642d8c5b10ce6 0x1af22d8c5b1168e 0x202c41886750bea 0x16642878a6b0fca)) (q (w 0x122c336894d0a5a 0xe541c884951282 0x12544a04b318ca2 0x31762798a3c98b7) (w 0x122a643c3a70a0d 0x1da414d4c8b81b2 0x256c623838c991f 0x1da43ee4c918b62))) (q (q (w 0x325627f829d1927 0x122a64bc4931281 0x15445fb4c998cc6 0xa6c39e813e9937) (w 0x18d405c84748e7b 0x1c7c3af829a993b 0x328631a8474993f 0x1a02651c27d16b9)) (q (w 0x329e29f8ca58cc2 0x16c44ad8c9d1921 0xc2c063873c9923 0x2a1239ec27d0c62) (w 0x5fc39e88f7168e 0x257c42f8945095e 0x9540fd473d8226 0x32a60e581af193b))))))) (q (q (q (q (q (q (w 0x11d2655c55711b5 0x244431c873d0fe2 0x1cf664885b112b6 0x31d23f8cbd906f5) (w 0xba43674c7592a2 0x1a1451842e985da 0x255c63a8a9485db 0x28c632b863118ae)) (q (w 0x1664573876b0a1d 0x236a63ac3950722 0x14e43404cad8a82 0x13443da4caf8cc2) (w 0x14cc65247b58692 0x24a45188c4e9963 0x257c094873d1892 0x24442d8895b1922))) (q (q (w 0xe4407584848253 0xd246514a318726 0x1a0433189409893 0x9f431887a29923) (w 0x1a1432b83950726 0x1b8432f8a0a8f47 0x1cf409489631967 0x2a12094c5b112b6)) (q (w 0x32ac094473d8186 0x122a094c5b112b6 0x198c029c48700a6 0x164265ac1290b63) (w 0x198c3404cb7882e 0x32ee3a187729973 0x123265ec2cf11ed 0x1a0265fc0510cc6)))) (q (q (q (w 0x1412660c6630dee 0x6342724cc38afe 0xba40078133198b 0x1392663c6610dc2) (w 0x331c25286cf02ba 0xdb2663c6e10cc2 0x1b3c27285b7032a 0x4d409784a50d96)) (q (w 0x4a400782e9198e 0x1732174c6e10cc2 0x1a021b6c4f91392 0x27263308635195a) (w 0x251464bccb5192d 0x1e8c47b42e985d2 0x1e8e37782cd12be 0x24a419b80eb0f61))) (q (q (w 0x28c425f87150f46 0x315a3d1c65d097e 0x24a462787b18c62 0x1bec518c95f12ae) (w 0x1e8c4a286ed0dee 0x312a3d1c9630cba 0x23dc4e4895f0f62 0x282a4e4c65d189a)) (q (w 0x282a656c6610a7e 0x1e8c4e489570a72 0x250448882e912c6 0x2d92174c661196a) (w 0x2fb436747a3822e 0x2d9632f89c98d96 0x12945b287b512c5 0x1154225845f0026))))) (q (q (q (q (w 0x2544272816b09c2 0x3c44a2865d0226 0x24a2078c9411102 0x1bec4b1895f164e) (w 0x220407886e10dda 0x258a078c9451282 0x1bb437b86fb1462 0x117c54a47b58dc2)) (q (w 0x23dc31887b112ae 0x28c6625865d189a 0x14a4593cc351291 0xacc3b887e50a1e) (w 0x281c4ab859901d6 0x9f41ca8391066e 0x257c31a8c4d11ee 0x25344a287b51462))) (q (q (w 0x32d44a0865d05d2 0x6446214a319222 0x2fb4518892897db 0x32d4174894501e2) (w 0x2d92518c9110252 0x57460984e908be 0x32ac34086130d9e 0x1ed451889630cbe)) (q (w 0x1974094894501e2 0xba44888cb51282 0xba61d3850281e3 0xa6a078cc9701e1) (w 0xa6a274c27d0c62 0x190c64047b585fe 0x310e31f8a289463 0x320634984a50265)))) (q (q (q (w 0x325e078849712b5 0x306265ac19109c9 0x12544ad4c198c7a 0x10545ba4cc781e2) (w 0x4d407e84e70922 0x3c30c8693094a 0x65418f86b10e7e 0x32d209ac6f512a2)) (q (w 0xb9c39f44918dea 0x320437a8491025e 0x252209ac135001e 0x4c4ab858918ce) (w 0x1acc1e686f10ada 0xb9c31f84890d5e 0x3204098813301fa 0x3002098c951001e))) (q (q (w 0x143c30387e90eea 0x2534296859918ea 0x3194336896312ae 0x18fc19a80531412) (w 0xe44173812d1102 0x4d44948131072a 0x2cc44ab412d8ca2 0x278c4b18c65066e)) (q (w 0x4bc07e81351252 0x143a096c00f025a 0x14b42cc8675173e 0x23dc336862d129a) (w 0x258c4ab8b4b00a6 0xe541c886db0de2 0x4c64a089450ca2 0x1cfa099c61900a5)))))) (q (q (q (q (q (w 0x4cc09884e5028a 0x25146638941025a 0x4a4078895b192e 0x32ec159412d9222) (w 0x17d433a413582ae 0x516328833715ce 0xdea1e6c0c31461 0x50c42f449182fa)) (q (w 0x251c22f830509c6 0x5d4634852b12ae 0x2d7c61a88811292 0x19b44b1894d08ea) (w 0x250402986110cd2 0x257c3148651092a 0x325c4a2812d12b6 0x139e488812901e2))) (q (q (w 0x2c9a39fc27d0535 0x13940298c830c22 0x139c4948651020e 0x4b44af8c97128a) (w 0x244409480f112b6 0x22045af8c5a9103 0x220609480f112b6 0x31a46418a0712ad)) (q (w 0x14c3088c351292 0x19444408191020e 0x4b44af84e71252 0x256c0948c97128a) (w 0x316a096c91101e2 0x3c44ad812d145e 0x5d41bd40f18252 0x236a096c3350253)))) (q (q (q (w 0xf1c51780451296 0x25043238475168e 0x4c63944e7892a 0x202c33a488192a2) (w 0x2dd65cf86749663 0x30d25cfc4f30a11 0x2d644a64c5b8c8a 0x4c5a68b7912c6)) (q (w 0x257c4058a6b14de 0x125463486751282 0x31645a384710742 0x3c44a883910c8e) (w 0x14bc31589110ca2 0x139c4ab8c5b1292 0x2d1e19b837889cf 0xa6a618c63f1861))) (q (q (w 0xe4c63d4c5994b2 0x4c44af4c5b872a 0x25241c6852b18b6 0x311461a80b701ae) (w 0x25344b1861108ea 0x27ac5bc8b4d090e 0x138424a8941077e 0x18b413e865109ae)) (q (w 0x2202098c8f70896 0x4cc4a0438d94de 0x217c06683fd092a 0x30c3af829b0616) (w 0x1a0c23a8c450e3e 0xe4c45584a70c26 0x24a242fc62d072a 0x116c54a84e11906))))) (q (q (q (q (w 0x18b43288c6912ae 0x2a563218c3494df 0x217c4408a6f1292 0x139c47b827d0262) (w 0x217e07889110ca2 0xe32537c3ad08e1 0x4c442f895f1886 0x4c648884e701e2)) (q (w 0x150c33683c50a45 0x139e32b87b0871b 0x258c4af89571252 0x1b8437686f70df6) (w 0x4c44ad84e10f63 0x1ec0a7485f9222 0x2b3e1818ace829f 0x313a62dc18d09c5))) (q (q (w 0x217e098895b10be 0x319e13e83370565 0x256c37b85531415 0x23744af4c698262) (w 0xfe45b2896318ae 0x18cc4a6865b12ae 0x1e8c3074b659292 0x18cc5b286830d22)) (q (w 0x15344a689490cb6 0x18e434085270a82 0xb4447b892904fa 0x255c1ca8393059e) (w 0x2444098895b18d2 0x1ec465e460f91b6 0x4c44ad89110c1e 0x112c440413191b6)))) (q (q (q (w 0x2202098c85f0262 0x217c078844b094e 0x217c22a81310c32 0x3244098cc5501e3) (w 0xa62307c6391956 0x296414c47a38602 0x2f9c65f85208f63 0x217e29f83c50cc6)) (q (w 0x22060988b791281 0x1dd464c80d90565 0xe442948b590fd2 0x1b5c4b183370cae) (w 0x253459386ef1252 0x244413e860f1102 0x183e09889410c72 0x323a440c6391869))) (q (q (w 0x13e43ee8b278f5a 0x22044a4856f0a52 0x9f41ca838f0602 0x257c31886391222) (w 0x25046448c4b0c1e 0x13cc42f460f8262 0x183e3078c4e90bf 0xc043188b270f41)) (q (w 0x24a44af86570d0a 0x2fdc37c86eb12c6 0x23dc13e863914ee 0x24441ca8393189a) (w 0xe4e30789570aa2 0x4c61c981311281 0x317a1c9c44d0bdd 0x3c6098895b01e2))))))))) (q (q (q (q (q (q (q (q (w 0xf8a098c5b30bd5 0xcac15e460f8782 0x24a622f83e49223 0x11c24afc6710579) (w 0xe445ab4b278c7e 0xda415e4391872a 0xc041bd4b578cd6 0x1a603483de96cb)) (q (w 0x1b941f78451158d 0x312e12685c0958f 0xf9421b804907a1 0x199c28d4c4d87ba) (w 0xd041a38a4c989f 0x315e01a81c698ab 0x143c289824303a1 0x31a627988ac98bf))) (q (q (w 0xaca048c44f0121 0x2eaa639c5f90be6 0xa225d5c215062e 0x2dc0b04c75819e) (w 0x112c22a801282c3 0x8cc172821498f7 0x2f5a172c6af0d56 0xa425ebc9a5001a)) (q (w 0xa6a148c0bb0546 0xc2c54642a39076 0x99c0fd483b8d0a 0x31a2033c0670376) (w 0x185451441bb8a6e 0x94c21d85be951b 0x31a616788988877 0x1e8e0cf81a30f45)))) (q (q (q (w 0x227431883011582 0x1e8e31887a29583 0x17d43bf89e51645 0x320e24988b29903) (w 0x24aa644c5990a21 0x2322647c30502e2 0x5c41bd4c91892a 0x32ae06787b8992f)) (q (w 0x22ea65ac2c11131 0x6841d983c51492 0x2d0e1958b429493 0x68457282b111a2) (w 0x1ee265dc6510346 0x32f60068013002e 0x125445d8b79115d 0x20d44e7880b028a))) (q (q (w 0x6840d18ae50eea 0x13cc0df8a3c997f 0x14b429788bb116e 0x234444c8cbf0a4e) (w 0x1b6c46488c5114a 0x228437686f10dea 0x3ac4574cbf996a 0x68c0d08cbb056a)) (q (w 0x19452a4cbb8ca2 0x226445d88c50f72 0x11d4295852f019e 0x190454a89ef116e) (w 0x2c9c315880e998f 0x1f5c6638a95116e 0x6940cf8cbb0eda 0x203e65a88a1197e))))) (q (q (q (q (w 0x33c3dc8c7b09c1 0xc6434889f108ea 0x229465f8641117e 0x31a44644319901e) (w 0x3ac15a43198632 0xac65a182b0901f 0x232418c84971165 0x684572431998d2)) (q (w 0xac445749f18346 0x2b9415a88d101d6 0x2e22158c1a30342 0x2eb42884b4389e6) (w 0x2eb63b786bc9713 0x32260d281a11911 0x32ee34284bf0d75 0x22ba65fcc691921))) (q (q (w 0x234406c8cbf13c6 0x20543ba89f1056a 0x232432881a30342 0x27c665a88a118d2) (w 0x211451880651955 0x14ac44c88c5116e 0x27bc5bc88bb0a5a 0x27c433a84971166)) (q (w 0xc6446686290ca2 0x32d44508c691192 0x229218cccbf115e 0x2f1218cc3190596) (w 0x2dfc5ad49f183b2 0xc6444c4bc58cea 0x22dc2b78b5a8633 0x2d6c2b788c498d3)))) (q (q (q (w 0x149c2a68553116e 0x2d6e18c889d0c62 0x32ae18c87a31139 0xc6444e863118d1) (w 0x32d645b852f18d3 0x229444c82d11921 0x22da65fca591956 0x331e462852f1462)) (q (w 0x14821c9c5af0725 0x1a022d7c1dd0792 0x332631c865f0dc6 0x2262665ca591955) (w 0x1254666c8c90592 0x333c40788a0999f 0x32fc3b681a30342 0x333e20a83e4997f))) (q (q (w 0x203a668c4150a05 0x1f2407c1a30342 0x8d42c84cd38b52 0x273c40742358836) (w 0xbc406182970ebe 0x199435784751142 0x67c3768a0b0c32 0x233431f8319113a)) (q (w 0xbc4357441b997e 0x32fe0618b08901f 0x22642ab841b1905 0x203e31f880e8837) (w 0xe742b684ff116d 0x335619e837a9907 0x27841198361166d 0x22fc0ce866b1412)))))) (q (q (q (q (q (w 0x101c25c4a098c7e 0xbbe14582ee99af 0x228220dc41b1921 0x106c32e864f199a) (w 0x324629c8cd28837 0x61c560c3191581 0x22cc4688337119a 0x33045fb88a10dd6)) (q (w 0x22642a982c914ee 0x333620d88af0c72 0x226466682d11149 0x14a45bc88ba999b) (w 0x33344628a95116e 0x1ee2669c41b115e 0x11d462280cd0b62 0x61c54b82ff10a6))) (q (q (w 0x332c46686ed1166 0x68c0d08ab30eda 0x228453b8319113a 0xb4445286390592) (w 0x332e44c841b115e 0x1d9408b8a9518d1 0x234436b88cd0f46 0x29dc16888a51996)) (q (w 0x33344628319113a 0x334c44c841b115e 0x32ac6498b5a8f47 0x1b8c46688a518d3) (w 0x203c3d84ccb8dae 0x2334158868f0eda 0x2294450865b18d2 0x68c66582d10592)))) (q (q (q (w 0x18cc2a088bb033e 0x22643d1854d116e 0x2c9a3d8c319113a 0x13f4466880f873a) (w 0x14443f087d716b6 0x1ec446885990ca6 0x150445b88bb0c66 0x226466987a30a9a)) (q (w 0x22740d2819f0342 0x1e8e66688c50632 0x28823d8c8bf1979 0x2dd46444a2189e6) (w 0x193418c889d0c5a 0x2d6e3d188c90a5a 0x17ac2f884330b85 0x16cc20987b08b87))) (q (q (w 0x71c13185eb0be2 0xc5c2828503006a 0x291c30f86910646 0x22fc0ce857f1832) (w 0x2282191c63d0632 0x273c44c82b11442 0xc7c14c88a50ebe 0x22bc0cf81a305e2)) (q (w 0x1e8c464862d0836 0x146a2f5c319113a 0x8543d883cb0b72 0x17ac358858b0b12) (w 0x1a444688b5b1176 0x186430f868f0d26 0x106c45788bf033a 0x31e23d8c323118a))))) (q (q (q (q (w 0xa6445d8a590a5a 0x1ec435782f10bd6 0x68c31e8323118a 0x1e8c464862d033e) (w 0x27c2191c319113a 0x231445d8899078a 0x2284297852b0ce2 0x273c40682b10cea)) (q (w 0xa64452875f14b2 0x68c178831f062e 0x22bc0cf88bf033a 0x1e8c464862d0836) (w 0xc8c45b8319113a 0x23243168bc48563 0x17ae18c889d0f46 0x11c4061839d1929))) (q (q (w 0x1ac42b6863f08ea 0x68c19188b70562 0x232431681a5033e 0xac618c889d0f46) (w 0x232424b8a091165 0x192c45088d10f46 0x1e8c46482b10ca2 0x35c05b848c8563)) (q (w 0x11d45148ba10647 0x22bc45f819d188a 0x186418c82b10836 0x23220cec6910c26) (w 0x1aaa3d8c7a3092e 0x18fc2388c351906 0xa743b28117034a 0x68c3d188c90c5a)))) (q (q (q (w 0x214c063819d033e 0x67618c889d0562 0xa740d2c0c313b5 0x2324316819f0346) (w 0xac618c889d0f46 0x18fc23883d909c1 0x6763d888b3033a 0x2332429c7b11165)) (q (w 0x2a5445b419d833a 0x281c45948bf8a56 0xf3465a47b18f62 0x20343b487d7053a) (w 0x18b40cf81a3102a 0xc6444e87a31192 0x27c63d888c5033a 0x29ac3248a49090d))) (q (q (w 0x32d429787d50cea 0x18b420d88af116e 0x1ec44628319113a 0x2a543d188c9033a) (w 0x1dac2fe419d93e2 0x22dc2b785ea8f63 0x28c466388cd118a 0x125c45986f50dfa)) (q (w 0x30c3d188c9033a 0x68c3b68a59053a 0x1e8c464862d033e 0xad22f5c319113a) (w 0x68c0d085eb1916 0x19b4325841b115e 0x23244628b5b1176 0x1bf420d88af0f46))))))) (q (q (q (q (q (q (w 0x214c16288a1033a 0x2284338848a8bd7 0x68c0d089cf15ca 0x214e20d88af114a) (w 0x1d7c65582b11199 0x2b044ed88cc8563 0x3fc43a833d02ea 0x273c4298ae51142)) (q (w 0x68c0d080c30562 0x17ac452841b115e 0x2b0459388cc8563 0x1ee419e81750752) (w 0x2e9c07f80f910ea 0x22ea3dcc41b115e 0x19d43dc8bdf117e 0x22843258a59101a))) (q (q (w 0xa743af89cf15ca 0x6840d1819f0c5a 0x1e8c4648319113a 0x2294158841b115e) (w 0x45c65a419f8bd6 0x22946558a950eca 0x1b9437488cd118a 0x232424b88b30db6)) (q (w 0x67c468819d0f46 0xe54278419d9132 0x68636e86ac833f 0xe420d1c6610e31) (w 0x195c5a242b18ca6 0xe462948b588633 0x301a1cac6471781 0xfec563441b82ea)))) (q (q (q (w 0x17ae318883a89e3 0x29a2356c6511225 0x60c55f47198db6 0x1ee62038b2a8f47) (w 0x51241dc17917e9 0x18b44a141458a5a 0x21d6325894690a7 0x207a44cc65112c1)) (q (w 0x18bc5c8481f8c96 0x228610c8b8a913b 0x1c12452c25b1405 0x80c13c47058cce) (w 0x186c291427784ee 0x194c1c842798a3e 0x147e32a8cba8723 0x2282291c62d0d59))) (q (q (w 0x1b4426461b8c5e 0x1944ae46ad91da 0x194c5c448a191da 0x22ce00b8bc6915f) (w 0xa7211ac23502a1 0x1b6c55148b78366 0x105e20b86b09177 0x18cc14e8c9309f9)) (q (w 0x231656e8510917f 0x2672464c23d0476 0x2ff2466c64f0cb2 0xec0e848d1849a) (w 0x117c0ca84ea9227 0x3545ed49438dfa 0x25da4b0c475128f 0x225a260c4c70982))))) (q (q (q (q (w 0x13062608885097e 0x27c63258651124d 0x1b1e36386c50c49 0x280e32786511229) (w 0x280c491865d12e5 0x282655680889407 0x288611c82430ba5 0xde2523c35d0d9d)) (q (w 0x195c13e8a4997b2 0x1242444abf866e 0x27f433a4ac1808a 0x1d8e3b186c093fb) (w 0x1aea034c3a900d1 0x2932563c68b0992 0x2b760ce84c9099a 0x2b96413878906f1))) (q (q (w 0x1ffa595c61508f1 0x21a3ffc6630dd6 0x6743b04087833a 0x2c5e0ce8b168ec3) (w 0x1c4a383c19d0e0d 0x6743854713833a 0x160ce80048e17 0x1d623abc19d0ead)) (q (w 0x6743a94759833a 0x1ca60ce87288ea7 0x802395c19d0e55 0x6745264201833a) (w 0xc460ce8310949b 0xd3a011c19d0045 0x674073434f833a 0x2d160ce8c0c81cf)))) (q (q (q (w 0xa8a5acc19d18a9 0xcf4094419d833a 0x2e9c05b87be8253 0x2a145ef82a3988e) (w 0x239447688d716b7 0x194c325865711be 0x64c2724b898caa 0x30b25c8c6ed1717)) (q (w 0x2d6e61188e516b6 0x20f45ad8b9111c1 0xe9c5934b5b84ba 0x19d429788e31723) (w 0x20345ad88ed0c5a 0x215c5c48ca311ae 0x4a418088ef05fe 0x20b40ba878106fe))) (q (q (w 0x1efa5adc33d0eda 0x2e9c6228bc1819a 0x125446f863f13b6 0x215c5c48ca311ae) (w 0x4a418088ef05fe 0x2f1619e876d0f02 0x237c66085e109c1 0x1abc35886831646)) (q (w 0x1afa2f0c6eb0c6a 0x23842638b23967a 0x23b431a86eb0bc2 0x2e245ad88eb178a) (w 0x4a4178830111de 0x178619e8781105a 0x2cf624b873d11d9 0x3343df8ba705a5)))))) (q (q (q (q (q (w 0x23bc42b89db188a 0xa4c1b8830105fe 0x237c24b88ed0c72 0x18045754b5b8926) (w 0xa6c2f98c2695d7 0x4a43bf89e515d6 0x131c19e8b3d16b6 0xf822f0c5e114b2)) (q (w 0x5e45614b3d8752 0x131c35f85f515d6 0x14ac48d4b5b867a 0x1d543e04b899232) (w 0x26e25e3ccd7178b 0x271424b8bd993b6 0x2d6c061833d098e 0x25a462e896a97b7))) (q (q (w 0x2d0e29a8b4297eb 0x2452603c0050ead 0x308e46f8c0d8592 0x1cf65ed873d16b5) (w 0x13cc0ed85370a39 0x23b40ed838c96b7 0xe364b9899d1246 0x68c30a87ad1585)) (q (w 0xb2448d4bdb8a82 0x192c32b838d17b6 0x1cf42f986550ca6 0x131c57586c10b2e) (w 0xe362f0833d02f2 0x178641a878906f5 0x5e60bc833d071a 0xe3611882270bd9)))) (q (q (q (w 0x13bc2cc8529115d 0x17c38387208e7b 0x1d4c3a681d08e0f 0x197c33089a08e43) (w 0x340098804915f 0x14425edc97f002e 0x2eb45584c278c16 0x31560e685a5068e)) (q (w 0x317633880f90915 0x31a6325864d1341 0x12d256cc1a915b1 0x142a641c74f0f7a) (w 0x142e14c829b0042 0x167c35d84230b99 0x204c3fc880b13ca 0x7741e785209913))) (q (q (w 0x8f42d34c938cda 0x32561b086d48b4f 0xacc4e0ca391381 0x9c1ef4cab866a) (w 0x32ee1d48473196b 0x9f432e80eb0565 0x269413688e8997b 0x332e3378b5a998f)) (q (w 0x1594321853505d1 0x19bc55242e98ad2 0x333624a896e954b 0x2752663c52d198d) (w 0x190c28149d58d0a 0x334e2b48565074e 0x2c5a28cc5990a31 0x335e35e89c50996))))) (q (q (q (q (w 0x1f6e34287db0ce9 0x1b3266cc5771499 0xe4266dc9b10cbe 0x28f44c64cdd97f2) (w 0x1fe450b843f19ba 0x19d4405881314d6 0x18b432d85690b32 0x1b343348ccc942f)) (q (w 0x26a46638a171362 0x7dc168891f120a 0xe240fc81f10596 0x159c2b58255058a) (w 0x23a413689a50706 0xe0e2a78cd283ef 0x15a42b586710c49 0x68a1c4c647050e))) (q (q (w 0x159c37d8bdb0a7e 0x15a41ff83fb07ea 0x12545bc8ba28d9b 0xfec1fa86cd1352) (w 0x1a43d546cd87fe 0x9d40f2846101f2 0x14942a1853b00a2 0x2f7c1e2866d18e2)) (q (w 0x125424b8ba312fe 0xfd410785670412 0x1a62b483ff07f6 0x26a40fb8cad1331) (w 0x7dc4cc86cd00d2 0x9d664689ac83ef 0xfd62828c570a05 0x14721fdc66715d9)))) (q (q (q (w 0x1a44d441ed83da 0x159c2a081ec80d3 0x7b603486610ad2 0x25fc37b84650bd1) (w 0x9c413985390346 0x159c104806903da 0x7dc2b48565041e 0xcc05c839880d3)) (q (w 0x8260ba881e83db 0x1aaa138c3011359 0x9ce2b2856b0c7e 0x83c4c681b90a09) (w 0x6e62b485650426 0x83e2b485671549 0x9d21ffc63f1889 0x15942b582f10602))) (q (q (w 0x119636a89b084eb 0x14962b3856b0da9 0x6e64c686450371 0x15ac195833708c9) (w 0x19a44d844658ace 0x9542328b470bd3 0x251a366c1f7126e 0xcdc2f44a17878e)) (q (w 0xb0448f846588ca 0x7dc49b825506fe 0x193433a88150f12 0x21aa2f4c0691332) (w 0x25bc2f4817d171e 0x14ac0fb8937092a 0x6e431580691332 0x14ac669898c8373)))))))) (q (q (q (q (q (q (q (w 0x2a9620c888e8bd3 0x1b3448f81750ce2 0x206440a878906f2 0x95413a85e90cea) (w 0x18b403489990c9a 0x7dc49b81b9120a 0x19a436541b9999a 0x284a2f4c5670ad6)) (q (w 0x1b2a366c65f0c6a 0x197c2b3856b0dc2 0x273c08582b29427 0xe04232877f1586) (w 0x9f4318830112de 0x247c4828493030e 0x24dc12a82c9059e 0x26b4509897f03ee))) (q (q (w 0x284e0dc89a90d9a 0x196c576c2c9123d 0x26a403489991426 0x28941bc4a138372) (w 0x14662948518944b 0x315e0dc82cf1351 0x9540758275157d 0x306a13ac1f7126e)) (q (w 0xdfc361878509b6 0x1a04376897f030e 0x95413a896f0cc6 0x18d403489990b32) (w 0xb2448f81f7126e 0x95428c8529135a 0x26c403489990ca6 0x24140dc89a91426)))) (q (q (q (w 0x9c414d44db98ae 0xacc4b7810b0ffe 0x2664329827d04ea 0x2bb40fb893700d2) (w 0x1dfc3c089cf14b2 0x9bc425818506fe 0x24dc12a84db134a 0x6e44d48a131362)) (q (w 0x315c482863303ee 0x9c619b8aec80d3 0x263431b81f10a09 0x284c4d8827100d2) (w 0x15a42b281b91352 0x1a647481f7126e 0x23a20dcc18706fd 0x19d2034c06903f2))) (q (q (w 0x1d243a941f78c56 0xcac36841f9836a 0x167452642718ace 0x136e16488e884eb) (w 0x25ba3c2c2d111d1 0x18d43554a139972 0x2bb62b2856b135a 0x336a541ca831979)) (q (w 0x159c2b5832b066e 0x9f43d6829a9837 0x24141808631123e 0x2bb43c28937059e) (w 0x32f45094aed89b6 0x2414576875f139e 0x1e1449b8c1b059e 0x284e47484db123e))))) (q (q (q (q (w 0x284a576c6850d3d 0x2c42854a138c72 0x73c13e829b0566 0xc045598acf0112) (w 0x1da43ba86850c62 0x275441689d3106a 0xa4423a40b1866e 0x15ac31284db0426)) (q (w 0x284c2b4867b0cee 0x26942a988e88427 0xdcc57344db8426 0x1fcc41880890b9e) (w 0x1f8453587e513a6 0x19de34285990ade 0x19ee2b985711499 0x84c33f867917a5))) (q (q (w 0x15ac2b286aa8cf3 0x19f6109867f0cfa 0x2414058c6530161 0xb241678999123e) (w 0x19e410989510a82 0x26b43c2893709b6 0x2b9404442138cfa 0x84e10988e889b7)) (q (w 0x25fa33cc0c51689 0x168c35d467d892e 0x117c33e467f8986 0x15942b385550bda) (w 0x19f610989a900d2 0x1aee14680f515f1 0x19f64d2867d11d1 0x138a3c2c3311735)))) (q (q (q (w 0xda436a49a588c2 0x284e334852486d3 0x2b96343849d0d39 0x2be648286470c49) (w 0x2f4e34482f90d3d 0x306e4cc8543041d 0x149c296820f1331 0x9c636d8270841f)) (q (w 0x315e10984951351 0x19f4109820f1351 0xcf4552420f91d2 0x19c429289b1154b) (w 0x32361958465123e 0x32e649b86f504e5 0x299a646c9ad191a 0x18ac29783790c96))) (q (q (w 0x1b6c4c682f11362 0x18fc1398a950d66 0x84c4d485650ad6 0x25bc6468cb90cfa) (w 0x299e4d6897f18ae 0x247c4d886711549 0x17a2138c46504e2 0x5ac2714aa58db6)) (q (w 0x19d440a878906f6 0x2634178862b0a5e 0x18fc54a84610d66 0x15ac12e884b04e2) (w 0x26c4325867d0aca 0x9c610989a9154a 0x32e2646c21b1499 0x299c62b896f04e2)))))) (q (q (q (q (q (w 0xda2138c9ad12fe 0xda633585670ad6 0x306a533c6850bf9 0x19d440589e50bfa) (w 0x14944d8864b0d0a 0x9c431488e90656 0x19c410989a90cfa 0x306e1078c5712de)) (q (w 0x18a432589fd1389 0x149415c89e29973 0x83c60d8cb91362 0x84c4d482710ce2) (w 0x299a107cc5712de 0x2de44cc852d13fa 0x18a41958a131362 0x315c4b7867d04e2))) (q (q (w 0x26a4107891f0ca2 0x9f457c42b98426 0x122c06c82b304f6 0x26a432885690ad6) (w 0x96c1bc45258426 0x14b4638899895f3 0x26a42b485670a4e 0x19a429245678426)) (q (w 0x32e440a89b10eea 0x194415c85670cea 0x315c4b7820f123e 0x84c4d482710c52) (w 0x1c8c3a9420f8cfa 0x61c5b2427180be 0x26a424b820e8573 0x1845f9420f8426)))) (q (q (q (w 0x212c0a480cd0f56 0x5f40c2888f10d6 0x23a4034816b02ea 0x317402987aa80c3) (w 0x5144cc40698ce2 0x18944f28a630cda 0xdec152877f0f06 0x247c2918337120a)) (q (w 0x24dc061806100d2 0x1bd41ff847505e2 0x26c431f82730d66 0x15ac62b896f154a) (w 0x84c4d485690aca 0x125c4bf89ad0cfa 0x2632030c2131352 0x14b4297899905d2))) (q (q (w 0x84c4d4806100d3 0x1cac3a540618cfa 0x1a7420385cc8293 0x1fe440689d30aea) (w 0x33344d442739026 0x19b44cc42a58426 0x1194174c9d50a4a 0x192c33e8389123e)) (q (w 0x119603082131352 0x119449b82cb11d1 0x2054405877513ca 0x184314864b0cea) (w 0x119615282131352 0xa922b2c56f0b99 0x1dd429243898712 0x247c3288675102a))))) (q (q (q (q (w 0x19a4509832b0712 0x18431484651362 0xe2615282131352 0x26320a4c14903a5) (w 0x18a4044829b079a 0x84c4d4867d00c2 0xd0c1398a4c88cb 0x25442ad86b90696)) (q (w 0x84c4d4867d0c52 0x132c26980610d0a 0x2de44cc4525841e 0x3fc447852513aa) (w 0x192c33e86710916 0x279403082131352 0xe0c4c645259016 0x23a435c85cd0ade))) (q (q (w 0x10fc33e8061041e 0x21ac0ca84e305d2 0x1194180830b126e 0x2c1c292891f04fa) (w 0x1da44e989e50ff2 0x203440588130eea 0x192c3428675102a 0x26a433e80610c52)) (q (w 0x2414152897f0426 0x17ec232420f8712 0x274c53186750c02 0x18a43c0878314b2) (w 0x24dc18082131352 0x26c415285e90dd2 0x2414030897f041e 0x43c29142e98712)))) (q (q (q (w 0x5d44478369123e 0x24dc18082e906f6 0x17a450986e90656 0xe24482820f1362) (w 0x26a4030897f054a 0xcc43ab40618426 0x125c030420f8676 0x19f403482131352)) (q (w 0x31f2030c2131352 0xbc0a840698dea 0xa9630185108427 0xba611f82470a21) (w 0x174a1b4c1c903f5 0x25621c1c42d0846 0x1b6c59b4389830a 0x11960c784ea8847))) (q (q (w 0x1a7a275c57b0d3d 0x17344d145258d12 0xc3c10087768ab7 0xbf40d88296861f) (w 0x13ae18184ea8acf 0x15a629d845f07b9 0x1482292c2f50a49 0x10a42e641e383c6)) (q (w 0x168436044298842 0x1a3416e86be8ad7 0x19f633582bc8bd3 0x1dde37886f3125d) (w 0x2c3a077c0ef0e1d 0x3b438747ab8cd6 0x1bc448340ed822a 0x187c281470f91fa))))))) (q (q (q (q (q (q (w 0x199c2db88ba9097 0x13cc298850290d7 0xd6e030835a911f 0x23a10ac0610429) (w 0x18418b408f80c2 0x22ee0308aa6862f 0x10e2189c0610625 0x184508443980c2)) (q (w 0xd86030836091d3 0xd8a18ac0610629 0x184006436380c2 0x4e0308012801b) (w 0x99200bc061002d 0x1845d0426580c2 0xb9603082e4920b 0x2eaa48fc06118f5))) (q (q (w 0x184459493780c2 0x25460308c949167 0x201a030c06115b1 0xccc3ab496f801a) (w 0x117c22a859092ff 0x1a3c19084e10d56 0x2cba190c6410db6 0x200a4c6c4550896)) (q (w 0x266600680170026 0x26a637486e71301 0x25be00b801312dd 0x15240de85830a09) (w 0x3400b87be8b07 0x26c618086a6935b 0x2e7a508c6070531 0xbf43ab4a138a6e)))) (q (q (q (w 0xc1442b4aa585e6 0x2b660c28836954f 0x852587c4ef09f9 0x7ec5b2c26304d2) (w 0x65443f4b9f8aaa 0xd7c10a4ba1831a 0x165c4fd435f86ca 0x75c04980569757)) (q (w 0xbf40d882988127 0x2fce12c837883af 0x74a4d6c0131359 0x12c0b14c1b847e) (w 0x31c605b880698af 0x72263dc5a10d79 0x7ec5aa80ad045e 0x6ec5498b5a98fb))) (q (q (w 0x169c1bc4b5b8cde 0x118463e45a78d7a 0x2dbc1bc4c7d80da 0x331e2d085ce992b) (w 0x15242bf863d1095 0x3d44ae484b9832 0x2a4c28e4ccd81f6 0x336e21d816499a7)) (q (w 0x22254dc1bd1535 0x16b428e49f393e6 0x33763788c188b5b 0x141258ec5991639) (w 0x2c0a66fc57f0a92 0x1540f34ae195c2 0x1ff63c487fc99c3 0x77435e85970a39))))) (q (q (q (q (w 0x261c4978805066e 0x33965b78cc699c7 0x1a341418c151735 0x339e30386bc982b) (w 0x1442674cbcb06f9 0x33622cec59d039a 0x15ec56e4cd98aea 0x33b612186bc99d7)) (q (w 0x7ea677c12710c1 0xde40c282550d5a 0x1dd46394cf186f6 0x33d622a88dc99e7) (w 0x33de32f86e10d01 0x16b21b1c36b06c5 0x32521b5c21500c2 0x9646634c958676))) (q (q (w 0xf9421883d0998f 0xcec3904cf987c2 0x32760e58c9c99f7 0xd3a61dcc3b06f9) (w 0xd9415e434f847e 0x33fe0ed8b5b19fb 0x246a2f8c4570be1 0x52a680c6590cba)) (q (w 0x73c603414b824e 0x99c1308214980f 0x33fe3378cfe9a07 0x25fa12bc2570d85) (w 0xcf4610497f865a 0xd9e12e83669a0b 0x188c14585ad0429 0x16b6337835f057a)))) (q (q (q (w 0x1c82683c221061d 0x3426198833b04b6 0x337e0d38cdf118d 0xa725dacbb50345) (w 0x1a02685c29b1a0e 0x182c2874d0d8a7e 0x6860d0835a9a1f 0x9e2688c54b0d01)) (q (w 0x64443c4d138b56 0xeac0e285089a2b 0x330e31e8cc2838b 0x25e21fdc5b707f5) (w 0x147268bc9810a5e 0x70450945b78b6e 0xd6c1fd43ab8756 0x239218ac315063a))) (q (q (w 0x14b44c4431d8a56 0xf04689435b931e 0x85403085b687f7 0x161410a40618cce) (w 0x16de2d58c6a8b0b 0x2baa177c2ef0429 0x5f44324a1394ba 0x344e34886b298d7)) (q (w 0x2ed630f86831769 0x138258dcb1b1879 0xd7c1774d198896 0x3082177c6b30b16) (w 0x105446e458b8ede 0x77c67e4d1b8d56 0x347612c8aa499fb 0x107213ac59b04e9)))))) (q (q (q (q (q (w 0x16241d1845900f6 0x284e5098ac280f7 0xa6a67ec66f19f9 0x289613e8337144a) (w 0x2d0a017c02f0105 0x14ec1fd40838cda 0x2d0e31b8cb087f7 0x291a563c655158d)) (q (w 0x18a43d94a478dd2 0x32c631b8d108f67 0x337a633c65718cd 0x19140e24cdf835a) (w 0x1cfe316873e838b 0x22da2dbc53b0b6d 0x14b459448b78c66 0x146632985189653))) (q (q (w 0x275233bc5290ced 0x19ac4a849d58ca6 0x2c1e3188b0692a3 0x19fa077c28501dd) (w 0x11ac07642858ca6 0x75e31981d681db 0x26c233fc6311821 0x18bc58149b18c62)) (q (w 0x167632d859c9607 0x31524b0c64712c1 0x157466c4c118cae 0x19ee2ae867a98ab) (w 0x232213ac55f04e9 0xd0460a48c9839a 0x2c6e2948b1a982b 0xbba63ec19318f9)))) (q (q (q (w 0x18f466f42ef8c7a 0x3be23580ee8c7b 0x3052235c65b1191 0xc5c17748c98cae) (w 0x18d43768ca685df 0x2cdc43582e4982b 0x33660b584e490d7 0x1abc35886930b09)) (q (w 0x16cc2f74585862e 0x2a6c10a45b3889a 0xbbe177861f0d26 0xaf266fc4d11a09) (w 0x33ba310c6190c42 0x16240b38163012e 0x7541b286210d66 0xbfc437818d05de))) (q (q (w 0x170204bc8cb05e2 0x24c1f18279086a 0x24e1e481dd00ae 0xdea0eac2250b9d) (w 0x120c1c842259426 0x20bc3ba810918ce 0x2f2c63342ef906a 0x308423f84810a1e)) (q (w 0x13bc2cc852905de 0x168436142ef866e 0x120e277899c86cb 0x238a2c4c6eb195d) (w 0xcdc46b431d863a 0x33be1e483989427 0x34464ca852b1341 0x347e47f852b1201))))) (q (q (q (q (w 0x22f251aca3512f5 0x2c82690c8b90a56 0x6a40d688d30b52 0x5c006839a9643) (w 0x25941ad4d238026 0x187c30a86ae86b7 0x219c297886c92cb 0x33d667a83e49a4b)) (q (w 0x186311828b00c1 0x349e463852f1171 0x1d5a5adc25116b5 0xbcc17e820f06ca) (w 0xa5c0d9819c86cb 0xd92694c6330ace 0x83c11243659a3a 0x264460a89789a57))) (q (q (w 0x34be3768a0a9a5b 0x2372698c9b31302 0x30544704d338d22 0x276a69ac49311da) (w 0x18fc6864d37819a 0xc544ff4d0d8cc2 0xec45488a32862b 0x1bd450084e49a73)) (q (w 0x278269dc93b1306 0x230e31f868f1186 0xdfa232c46108c9 0x2786107837b1a3a) (w 0x276a68ec4951a69 0x3440a84d3581a2 0x14d451e407780ee 0x8c40e4415189e6)))) (q (q (q (w 0xd4610083509a7b 0x2d5c19582251375 0xb244c14b57857a 0x245a69fcd1d0926) (w 0x218269fcd3f0926 0xc926a0c6911886 0xa2c4568c430872 0x8cc1af82bd0c46)) (q (w 0x34646a086af0d56 0xb2446581db0cde 0xeac0358cf48517 0x34646668d410752) (w 0x150c50382c90516 0x35041e088ac8517 0x10e62a186af12ca 0xcf40948c810449))) (q (q (w 0x1b3a4b2c17509a2 0x26ec34788c306c2 0x224c21c82f112ca 0x2424465866f0516) (w 0xa2e31f82c91276 0x3444ae88a10125 0x350458a8093846a 0x21bc0c68afb16c2)) (q (w 0x25e16482ff012e 0x2d846a080930d65 0x24e164818d15f6 0xa344568c4519dd) (w 0x31ec69442358c46 0x1e0430389e514b2 0x5f41bd8ac30efe 0x24c195863310de)))))))))) (q (q (q (q (w 0x25c67f82bd1322 0x76c33780d901d2 0x20444dd895b134e 0xb2446582351366) (w 0x34d466643618c7e 0xb2417f809710de 0xda61018368812f 0x99c42644399896)) (q (w 0x6bc02c805b03f6 0x31ec14b81111a52 0x181c4f28a590e66 0x2b0c3bf87810f06) (w 0x21bc319817d06f6 0x24c4c8832b06be 0x76c3378cff057a 0x26ec465895b134e))) (q (q (w 0x150c04b82c91366 0x18fc164881106c2 0x120408840938a86 0x1e0c5ab8733012f) (w 0x7ec678817d00b2 0xc5c114822d10de 0xd7c319809305e2 0xaf467e89910656)) (q (w 0x8d46228ccd19fe 0x232c0ed866f0a86 0x18fc16489091276 0x2c52049c6f10db6) (w 0xf8c30f8bfd17ba 0x6ec456827914ae 0x31144ae88a10792 0xbfc4378d3703b6)))) (q (q (q (w 0x224c4b285430592 0x1b6c37889bb0126 0xb24484893b0516 0x150469740938c7e) (w 0x34fc04989230cc2 0x124c4c140939a3a 0xb1416889228377 0x83a049cd1d0126)) (q (w 0x704519422984b6 0xe6445641c189e6 0x2d6c665422d8736 0xdec1148380846b) (w 0x199c36d886a8453 0x7f4552428b8d1e 0x24a0fec9e10452 0xcf41124093892a))) (q (q (w 0xd7e13f829a862f 0xe9c1b0c46107c9 0x1cce06688068903 0x24dc092814f0b21) (w 0x4961338261042a 0x25720a7c0cd15dd 0x334c4144267819a 0x7ec130812509e6)) (q (w 0x7ec13785410cc2 0x1dc0a7880503ba 0xa6c14e82f1035e 0xe02092c541116a) (w 0x21ae17e82970432 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994134176776196),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,342311506240749574),(23,108313439338637),(32,108203214755541699262603271),(41,16510541959),(48,631419546256301607894142754978),(49,1085495066833854599),(51,8560068465856640852101),(52,1139540463197888669),(59,846764701413154949),(61,1139536613564719249),(62,9408961004756541432034),(65,130857387729111),(67,389300641935207681905832873525591345864708),(68,14020088513050473963580),(71,4422080338314117699579800034803847),(72,1071970524056510609),(73,9335092931772841115668),(75,10330604571072852557832),(76,131401304367238),(88,314474553079777614694311190581),(90,130869245464505973024653331),(96,7932901679850289528979),(115,1787965339640979460),(118,129660504112334830194294803),(119,15827698258648691277843),(120,1491011),(131,117659959279767),(132,3449191),(139,3481957),(146,1038062448931069989263280688977435258388513315086153924361529946685460),(148,1441221704109490207),(150,1441187618913443871),(152,77380144848956864486310063),(153,16846086279),(154,2393557084698662332589892580884502),(162,945899833727092297571810943031),(164,32040297616812779986280454),(165,8080394567646874599564),(167,846764701547470995),(168,15504023716),(176,720663361554112654),(183,3121529),(188,4685909879624235917343),(206,419247152002633912475140212974032112369668),(207,224307217989731),(208,9408979014204631015586),(209,9187550532977523703905),(210,2072597),(218,1315079681447600132),(219,1315106069726666756),(220,1441205211435089968),(221,136354475212887),(224,1044962122512277637),(226,1044961022799421573),(227,810742502202318980),(228,1026919682631049348),(232,1324087980348203014),(233,1324114368627269638),(234,111225344864159680141066285),(235,11363649248705133297709),(241,74357498236005667501957255),(242,819750800968704134),(243,1035927981531652230),(246,7342691439533838475398),(251,1693419988264484965),(252,32038674276312695781498884),(254,1000352270494138392211066626080),(256,1806001728584532012),(260,38387859407305049750503455),(263,14905541226988472623148),(265,7268863929742976516229),(266,102266259734690),(274,2576153250165031468994611160285204),(276,1000352270494138392211066683424),(278,574474000446768720772995268740),(282,76775645023141754001875113),(288,11437512780695877312527),(290,1679508),(292,128452426897000134244352014),(293,107598788793268476805161028),(299,314470018906806646047871598609),(306,9408924972108614082722),(307,9150292207624044707960),(309,15237582629114894598206),(312,262460819450183652363227676676),(313,933444573054567718107344601165),(314,279808000370424893023302664236),(315,1080969475564830864),(316,1071984270166769830),(322,14093884496543895789647),(324,815236205016940691),(325,9408979022453518639266),(328,102266796662933),(331,1387141674136010772),(336,136905774579798),(337,9187446923243830829205),(338,108203399286036679835312166),(343,1396149973036613654),(344,13208440776058102145091),(347,2810177),(348,11806479210458210877493),(370,77380587633871624294744226),(372,108203214755541699262930991),(373,100067639189659),(374,14093884498192558989367),(375,2576158207668988381890030942478389),(391,307041168638452088749129302044),(392,307041168527758110209454997532),(393,869298643609600157),(394,9408979022453518377122),(395,2576153250165031459983562205552660),(396,14093884489946423025695),(398,1035953269896061033),(400,1148557008503054517),(401,74356870898063082087686276),(403,3137893),(404,11474397264393022095380),(423,311992928795602618697113722910),(424,311992928758686608703401328670),(429,1080990369707925609),(431,11363716799951167463444),(432,1044958821762605192),(433,77380661402831870080860319),(434,8194407950801318875095517702299680),(435,2576145825245948775514051426123793),(436,4706083583113257596556229586518148),(437,4990069519723467428909853051265186),(438,2353039321721917269672125079879748),(439,628931575111713238986182017166),(446,108203214782563847118823462),(449,13577312602189103489072),(452,299617157098894247123717963793),(454,8892402627796626940069),(456,13208440776058035019846),(457,9445881516150992003248),(458,1482899),(459,887298196832829572),(460,896305396087570564),(461,124804368744580),(463,178125984538628),(466,127557107327109),(469,1099005318040723589),(477,1468220762757849094),(478,1468229558850871302),(486,1875989),(488,1035945575865442438),(502,15053020595190753755202),(504,923326993851793540),(506,604186074354943536044875022504),(507,932334193106534532),(509,132506654990502),(510,986377388634980484),(511,2072709),(512,119860593524899),(523,1153060606586691772),(524,135254360121503),(525,10551960984264655495182),(529,1148557009711014078),(530,108203214755541699263078479),(532,13577312604388730724423),(540,2832521351001025697565294186248716243516326020),(541,131957436235919),(562,140752589152401),(563,72544109475047531231707272),(565,108210298305266000844955695),(567,1837518131762454546),(576,1044961022732017800),(577,1117019159478968419),(583,135254359924871),(584,1441187619047702557),(593,124826092304153396034289690),(606,119688342092277903713206338),(608,1144031963700273247),(621,309521886228262374873621823536),(627,38388006967726499579748405),(628,11363757332347545362452),(629,114852565098911131977130029),(632,77078319244940828349309135),(643,1062977070777794724),(645,51177630844841242047513453179290402822),(650,14093884498192089227295),(651,9445818464106941358256),(652,38388006967746293205024816),(655,14093884498193632993367),(657,4464580473187998277652),(658,14020088509751603241019),(685,111230030337156604477898832),(688,11363739315200122454036),(690,111225787599531549473415248),(691,11363649248705133256724),(692,1085494518890414276),(693,14093884491595489198127),(702,2271899778577775274351287710793772),(705,9003096601389706879145),(706,77380587606848376122130589),(708,1139547611298930919),(709,11474446833129337110590),(710,1135039063399366860),(711,1135039063399366828),(712,1080994217999302828),(713,1135039063399170220),(714,1135037413527748780),(718,108203030288100962167349295),(723,4259940559476217273453168278638742062718500924),(726,4888635188480499354405059534512278),(727,9076843046387410346119),(728,16711868551),(729,9445818460806728515759),(731,1108018014988288207),(733,1144046262788341966),(734,1144046262788341934),(735,1080995317645164718),(736,1144046262788145326),(737,633902075796053850299794063534),(752,1724914395572043808),(756,14093884494344268259387),(757,14020097521897922011165),(760,9445818463007429730480),(763,1387154319325175837),(766,14093884496544566927454),(775,1044962121103302792),(781,114861087508177387602190381),(784,1130507972356915350),(798,1139536611148849264),(827,108505778346419773397311553),(828,3456759802610970293228846919682433648594952196),(829,279807395833728110513388732462),(830,9408695262138332397718),(831,14020088513050138124341),(843,1148553160883134623),(850,940872213290279993158461399100),(854,136348636741648),(856,140754468831420),(858,17114521798),(861,100615985537171),(864,1720444884026638398),(865,38387453479834795660148768),(867,9482775005948148465842),(870,140204713124072),(872,140754603065534),(873,1144045712428294318),(898,631425591586668718407550501054),(899,2435051291319650533380),(900,1396185707164516383),(901,1787965337157812228),(902,9187541525778134745284),(903,9482765963555997745204),(904,3318039),(905,1842008532686258180),(906,3514711),(907,126035128903311657187844116),(908,1148557009308385505),(909,3514653),(910,11843318661460032880688),(911,124826092412252981700476978),(912,32038674285319895036256262),(913,3252489),(914,3318025),(915,3318031),(916,1751958533056086060),(917,1769972931565568044),(918,38385793097219529056239648),(921,6641535013599545688116),(922,3514649),(923,3547417),(925,3318043),(926,38387564200851427920691238),(927,11363739317949035880468),(928,3547421),(929,3514655),(930,3547423),(932,3252517),(934,3252519),(935,14352044320389790793794),(936,14499618272979467206722),(937,1783483730447679532),(938,14794766178158820032578),(939,1819512527466643500),(940,1842030525603495980),(941,14942340130748496445506),(944,2150128559605231334346751075393563),(945,314470926191642825358326612016),(948,3547445),(949,3137895),(951,3137847),(954,3547447),(955,1157564208629153856),(957,1117010917369872504),(962,14093884494345342033979),(964,3547457),(965,3187015),(967,3318085),(969,3219805),(971,3252551),(972,3318087),(973,1787978535861379090),(974,126035018231867610875183154),(975,14610298737421724516418),(976,130568490055422470280331314),(977,37783433390982034291671069),(978,3318105),(980,3318109),(981,1153061709118185655),(982,1998869),(984,13245334269153927553118),(985,14020097521899533074524),(986,93091568047714663261249556),(988,37783433336941040001228877),(989,80273342496875),(991,92368775725188),(993,1026900988382969956),(995,12950091770787864870978),(997,864771401797632064),(998,2576175533993503016825790451154975),(999,3514721),(1000,1134987379439861884),(1001,1143994578694602878),(1003,3416421),(1004,3449189),(1005,314474553374993101358482817084),(1007,3121511),(1009,9003096603039176081613),(1010,3481959),(1013,15053047628335000698926),(1014,13540387581146570522690),(1015,1080944183911415920),(1016,292173496603584993957834391574),(1019,2393604140929220610521119093817382),(1020,3481969),(1021,963850593599782998),(1022,3023169),(1023,1139547611097530583),(1024,819735405523927094),(1025,1035908187637710950),(1026,1008886589873487968),(1027,810728206269186100),(1028,657604719426961424),(1031,2072645),(1032,139654620700759),(1035,38388006967746293205008422),(1036,299617157098853693286259228704),(1038,14056927951404959334448),(1039,314473344264642967556124311583),(1044,1121523316177813670),(1045,1134992872366907445),(1053,4685968444011913281567),(1058,132506520920200),(1061,9445872508951535845545),(1065,299617156655956188533887336477),(1071,9187519006129790566568),(1072,1117012568181407864),(1077,96725429056282854917668884),(1082,314473344264642967556929617951),(1088,2040037),(1089,711649014467035166),(1095,9003096605238333579460),(1100,299616552193046385068060434461),(1102,940942028867007175288410374204),(1104,1116972981131706488),(1106,37783212016539602115731488),(1108,8560329705973257527462),(1111,136905774579814),(1113,981897982156251301),(1115,11363649242107861958661),(1117,623995533130310267332200071364),(1119,257522057164172478927826354196),(1122,7261870196599025378302320429162534),(1124,38387674912839417496821815),(1126,136354877857879),(1128,1144046262788169905),(1134,77380587633871627583520972),(1140,77380661380308374385868959),(1148,2576175538829464527169595507990557),(1154,8043748802220791185540),(1160,9076622340864584368191),(1161,1324087980348203017),(1167,123709689569415),(1172,1085495068646211720),(1173,299617157098853693286393544736),(1185,132506252222621),(1187,896315842521899142),(1189,1085491218543353992),(1191,77380661380311127124476073),(1192,9408965508352879984802),(1193,8855473082259450224692),(1194,1144014365272825887),(1196,2454463750954141672437497559515153),(1198,1116972980930379896),(1199,7932955736241568268438),(1200,109413554995334),(1207,981897982156111924),(1215,14905446628856175190060),(1222,1144038015041675390),(1228,1035947774888738918),(1234,15100805265),(1236,1157565304919687264),(1238,119860593524904),(1240,14020088505352482988085),(1247,11806208974138932199455),(1248,11474167580812160262173),(1249,1139548161054703677),(1250,14093884498194169839678),(1251,14093884498192558907423),(1252,77380661420849021933371598),(1253,3383639),(1254,7261870196598804012851693875413014),(1255,3383607),(1256,14093884498192760234015),(1257,3416445),(1258,14093884498193834369086),(1259,11437535333329435811862),(1260,73753035317191154129739940),(1261,2072724),(1262,11437512784544503603222),(1263,287228385538451353318900097044),(1265,17114521750),(1266,3383679),(1267,3137917),(1268,314474553190408551085539557407),(1269,14430101654),(1270,16375775365),(1271,1482885),(1272,139650191532151),(1273,13614260143428863828028),(1274,2535603292889062664220725840937040),(1275,11363716799950764785693),(1276,1157562001754161216),(1277,108203214782563847118823494),(1278,1724945185656176744),(1279,1148557009576534204),(1280,9150310206077084893214),(1281,136353804632183),(1282,19647332212727234408218646),(1283,17181843681),(1284,63145550647122476797166260155119534116),(1285,140754200477928),(1286,140202833617056),(1287,140202833617055),(1288,11363748355934951743524),(1289,819747499681521727),(1290,3121461),(1291,968383333439651989),(1292,2548021),(1293,77380661420849022000488638),(1294,9003074083391570215081),(1295,19275672069133640936976286897315938316),(1296,13577312602188096593959),(1297,9076843046387410722982),(1298,314471831225602389870454898708),(1299,14093884498194169970782),(1300,1999053),(1301,14093884498194169970750),(1302,140202162249863),(1303,14429634695),(1304,1876116),(1306,8486529217774857560160),(1307,810733703222796349),(1308,2629943),(1309,140753663434912),(1310,127558718603428),(1311,1139548161054310509),(1312,14130714927699797540944),(1313,3023207),(1314,136905640345652),(1315,9408965512753745240223),(1316,292173496603584993957834522646),(1317,13171484234767120597040),(1318,262470492037476332793191841836),(1319,11843332145867213127700),(1320,968383332164452484),(1321,138553766912117),(1322,1085494518889906311),(1324,3416373),(1325,13758603411),(1326,3137857),(1327,38388006850631808615448607),(1328,314474553190503135476223541328),(1329,3449209),(1330,125356406153333),(1331,14093884498193834369118),(1332,1153061709319897316),(1333,3383655),(1334,2941285),(1335,16376438989),(1336,140204712927420),(1337,314473344153958015459305963568),(1338,2535581006341135292622127065735221),(1339,140754200363223),(1340,72846562326919316090921136),(1341,137453651599507),(1342,314474553079777614144353992736),(1343,36572293687334791498874900),(1344,703187724824897537175839735820),(1345,26296534932603932728795168),(1346,2039956),(1347,4612235510911798231069),(1348,9408965501208202059959),(1349,11400650854583918886972),(1350,1859789),(1351,3121463),(1352,13154689157),(1353,1144046262788087982),(1354,229),(1355,38385793119740276106379296),(1356,314474553190408538990710325280),(1357,9335097462319832473769),(1358,9076897086833690108082),(1359,11474437830878757224508),(1360,13171538285660035973180),(1361,1153061709319946478),(1362,14905446628856040955950),(1363,756690507694350397),(1364,11363716799950899028004),(1365,15385147574505182167100),(1366,107598936367221066481573924),(1367,137453651615901),(1368,11437512784544503603238),(1369,11437553318590417379366),(1370,5132058769975276998248388126359684),(1371,14020097521899197399100),(1372,136903560536150),(1373,8855464076159572877366),(1374,8855400994427634491478),(1375,38385793119740276307787798),(1376,14429528199),(1377,287221736446443471758726266900),(1378,633898146676441616215547707565),(1379,1720444884026613847),(1380,1148555905367113890),(1381,309521886338974364513270726688),(1382,37783433354935644281241632),(1383,114852565098911132782436397),(1384,520014597561169297226174272228399463759921),(1385,4219251282054889275498432847478918),(1386,114852565098911131373248581),(1387,1441249191900200992),(1388,702640711069343772),(1389,136902151143476),(1390,2576128491667288936085707345477676),(1391,1148553160882610239),(1392,63145550647122476797166260155119796292),(1393,140202430685341),(1394,14020088509751603486811),(1395,14093884496544566927422),(1396,9003056068993060806820),(1397,1720444882952634419),(1398,14020097521899197530172),(1400,118210789040275),(1401,15790975927630359339028),(1402,1108003719122182279),(1403,15369142405),(1404,11806425149670295044141),(1406,140754200363239),(1407,8080520668986331078804),(1408,287221736446443471758726299680),(1409,14020088513050473963612),(1410,1108019663919866011),(1411,14020088513050473570349),(1412,1212485),(1413,1044949475913932933),(1414,1441220604597764125),(1415,107598678058758090038738980),(1416,136904231526496),(1417,9076843046387410083975),(1418,139105000063037),(1419,314470321470415540720478142508),(1420,14094388902452215595070),(1421,287236245327382478658266857508),(1422,886403456061535570322036416582),(1423,8781690634858913120422),(1424,1085495069048594558),(1425,7748514370368613165128420757848126),(1426,1044962121102721159),(1427,2072772),(1428,111225861422538290866479152),(1429,15235317908),(1430,9297978754048064987190),(1431,1144034165945630846),(1432,1855549574849921128),(1433,213310356627460),(1434,126035128867289459990429732),(1435,1153061709319946430),(1436,968383331761438748),(1437,111225344864159682825683021),(1438,127556637491333),(1439,139102919057565),(1440,1396180759832092691),(1441,140754200355045),(1442,421967749342159459622661963987299036446724),(1443,11806488200064943972400),(1444,16376045725),(1445,16980025501),(1446,17114521807),(1447,9408979024651467792504),(1448,14429905055),(1449,14093884496544365264951),(1450,7674638256169058181253),(1452,2576128490155799620174094440783916),(1454,11437512784544503578655),(1455,14429708423),(1456,15101190304),(1457,107599010140684363347304516),(1458,1085469776657326242),(1459,14020097521898996146236),(1460,14020088509750529458235),(1461,14020088509750529450013),(1462,9150553421901131186296),(1463,14093884496544902029359),(1464,14093884494344268161071),(1465,1108003719122182303),(1466,1616858794599284840),(1467,16510673111),(1468,1892567),(1469,1396146124343336982),(1470,108203214755541699464142895),(1471,3088741),(1472,178126320082948),(1473,77380661380308928101482672),(1474,107598678076773038438522948),(1475,1720444884563615838),(1476,8486529194685113376822),(1477,140752589136017),(1478,11806488233050628382752),(1479,1482909),(1480,2072805),(1481,108312969494662),(1482,11806479192865621934111),(1483,9297974246605583335548),(1484,74356870862035935812698271),(1485,14093884494345342009403),(1486,11437512780695877238815),(1487,72844643581776435227148424),(1488,1013398437381013534),(1489,981902380337037398),(1490,4219251282054889266484086431613062),(1491,14429905031),(1492,17114521735),(1493,108207678930658481849278534),(1494,11474446838078146199614),(1495,9150553443342144798840),(1496,15237582613718174720022),(1497,93696437024585678579974166),(1498,7748501989758851963508057539616862),(1499,1044962121573073032),(1500,1085494518219407496),(1501,1117025213370474616),(1502,11474446839726003904543),(1503,4686035998005652668447),(1504,756691059061342340),(1505,314474553190408538990576066592),(1506,12876304794493026664514),(1507,2515281262251981717995589676318748),(1508,77380661402830224840515782),(1509,2941239),(1510,13245293703768039637030),(1511,15237582630764162039870),(1512,1932061833804546056),(1513,14020088509751603191861),(1514,99515802632220),(1515,1080983771162443888),(1516,136349374972024),(1517,1008926177124515936),(1519,15503909014),(1520,16510542031),(1521,1044949476047986823),(1522,1044948926292172936),(1523,609136625549358428175966994566),(1524,127557309087877),(1525,134153573408915),(1526,136904298733727),(1527,936857587298787463),(1528,118210789040263),(1529,11806425149670295044143),(1530,8560253110688288637014),(1531,1148554810553671912),(1532,127557308579911),(1533,963857187447693335),(1534,1144046262788169902),(1535,59489443474633438990124932787513712672),(1536,11437512786193771020319),(1537,1468220762757849127),(1538,136352327540800),(1539,17614360195764928077432756408097587204),(1540,11437445232199360462895),(1541,93696104915636158038458375),(1542,1121513966301528118),(1543,1396151622304055327),(1544,4686022490505305563183),(1545,140752589545632),(1546,139104932913377),(1547,16711712916),(1548,1153060609606951141),(1549,1324114369768120326),(1550,7708197100478707247403394881036341),(1551,1080989266169765993),(1552,14093884491596093440062),(1553,136903559659574),(1554,1080990365681393769),(1555,108203214782563847118413862),(1556,1121526065091354820),(1557,14093884498192559169598),(1558,14362673249),(1559,99517077823622),(1560,140204712665245),(1561,314473646385435442613838397520),(1562,1999077),(1563,9445818463007429894320),(1564,14362673273),(1565,2576168112700718207387145928687654),(1566,107598678099293235598630948),(1567,15101198529),(1568,15101190337),(1569,2072781),(1570,1998981),(1571,2039941),(1572,11437553347727475515423),(1573,1144046262788145329),(1574,8818588628804915822788),(1575,9408911461862038323398),(1576,314474552489265612859512143894),(1577,14429634708),(1578,309519165997544756919495245870),(1579,7010483411371519238279),(1580,15385107008019447037972),(1581,123709018071197),(1582,14429905043),(1583,7261830582517546880698291272990726),(1584,1286277),(1585,299617157098871729127997325380),(1586,16980517089),(1587,11437553318590417379350),(1588,139653412757623),(1589,1008892084880941089),(1590,1148545463832297679),(1591,1153061709118578919),(1592,6641507992001781465140),(1593,1396180210076278806),(1594,99516138307731),(1595,127008023036054),(1596,1873563973359403112),(1597,115457101795695841719599151),(1598,4706083596713820645676997105918097),(1599,9445872513900344778909),(1601,262472305979671133941301526556),(1602,1153061708514320574),(1603,129757943210148),(1604,933445177517486532621052477519),(1605,16510541847),(1606,2150158270771006118243477641109550),(1607,2535600817613557656686692804059165),(1608,1148554810352263394),(1609,8560329705974398263431),(1610,945882908765622199109221318703),(1611,11806208975238779363357),(1612,16711868566),(1613,140204444647665),(1614,8560050448707338248231),(1615,2474746160557239841457292339200020),(1616,16980582548),(1617,11437512784544503603231),(1618,1153058410180968679),(1619,140754200461543),(1620,8560050433308336906277),(1621,292173496529775496914805170198),(1622,17181909223),(1623,1153058410181042407),(1624,140754200477925),(1625,140204444549345),(1626,936857587298771077),(1627,1080994217999245484),(1628,4686036011203080994878),(1629,13960265861),(1630,1396163717401862197),(1631,565269),(1632,9187577559523157352663),(1633,9335137996365948010660),(1634,140752589152413),(1635,111225861386506744799698991),(1636,140204444549313),(1639,1067480668794552456),(1640,73753035317191154398240964),(1642,11806488200064943783967),(1643,4259615217133407037068699517697311712884391967),(1644,17181712417),(1645,72544367756477362286616730),(1646,1139548160853319905),(1647,115457101755155196991250463),(1648,1035937327917416615),(1649,2341843274281184659698384999520105355206405566543610773559),(1650,7748791630851748451635522859499567),(1651,14093884494345342009395),(1652,93998336402091954316025894),(1653,172884213794315999365151217887529065201710),(1654,115457101795695838296924199),(1657,1950122964242849814),(1659,1148554810553598177),(1660,8560325195776425787526),(1661,2576128482599459764189059174686726),(1662,8523220018653901873302),(1664,126456051982423),(1665,837766848812695697),(1666,115457101755155197461012511),(1667,307041168638452088749129244700),(1668,2576145826151573220057150113767430),(1669,419248481433552829839782970026420777222164),(1670,140754468937959),(1671,108203214782563847118569523),(1672,9371981942711529709673),(1673,1139544861982810300),(1674,1013416030306050078),(1675,8855464099249048592480),(1676,17181712591),(1677,77380587633871627583520977),(1679,8486529193585601749044),(1680,1035953269560516713),(1681,124809201172684),(1682,8855464061865653248028),(1683,1080989265834221673),(1684,51177428023221085793878941840464576518),(1685,549917408791691628220373091261464644419604),(1686,9335092958163335151712),(1687,1139547611433074913),(1688,76473634969701022371283040),(1689,77380587606847829990662348),(1691,16979828883),(1692,127558718603397),(1693,9335169459981761642526),(1694,1067478468093321348),(1696,1139548711078707320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b63ba88350d7d 0x230e04982ad05a9 0x24de19a81751505 0x34b427983ab19c5) (w 0x49469b85f50c66 0x5f4424886500da 0x1b3413e816b030a 0x150434089f90dda)) (q (w 0x34b24b2c69b0cc2 0x17d43198ce309e6 0x34dc0c4812500ee 0x16412e88651092) (w 0x4441bf82f105fe 0x9f432e89651506 0x296419b85891a62 0x1dfc3b987350eda))) (q (q (w 0x319c3ba8835139e 0x27e436686ed130e 0x198431f85410d02 0x22a03bc0eb0d36) (w 0xe4217809f0e4e 0xdfc0fe86c116e2 0x5d426881590222 0x1dfc41a8077110e)) (q (w 0x273c3ba87350e86 0x25f463383370ee6 0x34c437689f9130e 0x15042c486cd0d02) (w 0x197434d88c30cc2 0x24c24a863f01d6 0xbc459140778926 0x18cc3ba89df106a)))) (q (q (q (w 0x13441a48991197a 0xc5469d89bb152a 0xb4446589830dea 0x1974249807706e2) (w 0x1de24a863f0126 0x34bc045c49311f9 0x1dc48486610a82 0xab41694077892a)) (q (w 0x23b2049c0770126 0x1de03b809f892a 0x1dc092c6ef1a19 0x2e8442e40778126) (w 0x62624a89828127 0x10040098017072d 0x1da0fec3b1075a 0x29ec00b4077834a))) (q (q (w 0x19f4364851c862b 0x10be12e883c8763 0x10cc00946c991d6 0xe5c59344138826) (w 0x1fae3ac87ea8e4f 0x1892065c0cb116d 0x1a02461c1ab035a 0x18fc63f49658aa2)) (q (w 0x212c34881fc93c3 0x11341f1484b9832 0x2d94098821493f3 0x15fc30f86931536) (w 0x31c39f41318a92 0x4c6098884a8a93 0x13822bfc0b701ad 0xca465e469388aa))))) (q (q (q (q (w 0x212e0fe84708653 0xe041bd825b12fd 0x12e65e284b89467 0x295e2cd83b513f5) (w 0x156a54dc599158d 0x183a2adc55d0abe 0xa5461e444f889e 0x2bbe12c87208c1f)) (q (w 0x24c257dc54f1479 0x2362591c9390a5e 0x3ac6334b579a2a 0x2d9630582e896b7) (w 0x1261f2804907b9 0x20d25b8c2ff192d 0x11fc6104bdd99e6 0x31fe53589e50722))) (q (q (w 0x320622684570019 0x255a64bc1931349 0x4c466e4ccb8562 0x4c637885c50c7a) (w 0x24ea31ec2a903f5 0x1d72379c6eb0de6 0x23c2666c25f0e52 0x105c2c84a139426)) (q (w 0xf142a18520882f 0x334e1808aca8b23 0x269c66ec2c911cd 0x25b45bc899699c7) (w 0x247424b8ce299df 0x5be0b7867499e3 0x262c49a852b0cfe 0x18b430986431512)))) (q (q (q (w 0xffc48184711356 0x2e9c3dd89ef0752 0x31742b1855d0c9a 0x2dd44fd4ce399c6) (w 0x33c4671897c99e7 0x33bc4d7891d12da 0x24d416288e699c7 0x240c33f893499df)) (q (w 0x33be19e8cee99e3 0x11c429586431315 0x2de41d48675132e 0x158c35e882f14c6) (w 0x33bc314864b0abe 0x14c07f87bb111a 0x33744d386710916 0x25b46718c5d1356))) (q (q (w 0xffc3dd498b923a 0x19c424580f90202 0x1eee4c5891d12da 0x262e0ba833d19a5) (w 0x13724d5c53f0a35 0x1bdc4da44c5898a 0x172433f44dd930a 0x1da44f288270d7a)) (q (w 0x9f414d8a250ebe 0x334e32b86850c62 0x9d266ec3a71851 0x73461d4ce38362) (w 0x79261dc657068e 0x79628e851b00aa 0x346a624c6571891 0x18fc348845f152a)))))) (q (q (q (q (q (w 0x1ff42e84cef89c2 0x1ff6108812e8ba3 0x24b267ac2ff10e9 0x26fc4934cff892a) (w 0x20e24dfc93f112e 0x210a41cc18502ea 0x5ce41c887f02e6 0x33ba3fec0150ff9)) (q (w 0xb1447648398dea 0x343624a82c71087 0x34561ff80d713b5 0x345468dc19509c9) (w 0xe5a68ec6f5002a 0x310c5d3890515e2 0x237c41c8b2707fe 0xb1468682bf1a3a))) (q (q (w 0x20e61a58c7a857f 0x26641cb89050ad1 0x4c00b800d17ae 0x343630884869333) (w 0x33bc3938d190025 0x64408147278dea 0x442008c1313d6 0x1bd467782bf0e4e)) (q (w 0x5c00687279886 0x3462609c6f519de 0x1a9a609cc130dea 0x1b02351c6a30bea) (w 0x141a261c4c30b3e 0x313a353c3a70a9e 0xe5a68ec5b50796 0x1522696c10101f2)))) (q (q (q (w 0x28e463945498616 0x28e619b8a9906f6 0x108a524c97f1491 0x14cc28d44238cd2) (w 0x212a698c66109e6 0x185c23a484b8c86 0x34ee1cc84869a6b 0x1f4a69fc2d10f7d)) (q (w 0x108e19583370846 0x136e19b868509b5 0x298c3ec824b0ce9 0x17ec63c424b8c56) (w 0x18ac44e869f0fae 0x19d2125c24b1042 0x1e0c4e78a6318e6 0x111459d4c798efe))) (q (q (w 0x9ae135877e9677 0x14226a1c2ff02f1 0xc040bc45098a66 0x41605b810482f3) (w 0x1482194c27d0651 0xf146a2c1a9035a 0x23ea6a3c8b10cda 0x1bdc6574d49892a)) (q (w 0xeec3cb87529a97 0x30f459484290432 0x6b40d48b1e8853 0x2ca62a087be963f) (w 0xde26a6c54d0f7d 0x18fc4614d4f8602 0x27f435e4d518d1e 0x27f631486850c96))))) (q (q (q (q (w 0x13526a9c4111905 0x1a5446147c78f8e 0x2c7e1e28b1e9aab 0x2c00a83bf1569) (w 0x19a46a84d578022 0x35662138a4c9aa3 0x6b40d385471479 0x356e1a489d48a8f)) (q (w 0x164c0d681a715d1 0xb3c3df4ae98a0a 0x3576008800b002a 0xcf44008b9910ed) (w 0x2c0d58015066e 0x2e6619581a90022 0x6b40d3820515d1 0xaaa6a6cd4d15d3))) (q (q (w 0x2e6a6afc89f17aa 0x18dc6a64d618682 0x358e31c84709a9b 0x358c6b2c49712b9) (w 0x4400580151acf 0x2e1453683909ad3 0x121c40183b30a52 0x2c00a88d316f2)) (q (w 0x233c2b7862f0022 0x2d346aa840094db 0x18e433187c314da 0x124c3fd83a1074e) (w 0x35a41ce84971196 0x29b6008800b002a 0x310c3318d57090d 0x5431a84930ff6)))) (q (q (q (w 0x359453680110016 0x29b6008800b002a 0x300e2888c030a1d 0x12b43ac8791073d) (w 0x6b40d38a3c8f23 0x5469f4a3d8a96 0x282a69fc0110016 0x14742908a930dc2)) (q (w 0x82c0d681a90b8a 0x2ca453688b50cc2 0x2ca6008800b002a 0x166434289f30b9d) (w 0x20024f9c56f0a52 0x200c45580b10592 0x34fc3e5889b1652 0x3556008800b002a))) (q (q (w 0x3554469865f1185 0xa6c65f8b849187 0x209c41087690fb2 0x9f446186830112) (w 0x200c29482c91002 0xc04317856f1652 0x5469f87cb1136 0x201c31c80110016)) (q (w 0x2c00a88cf1aba 0xc146af48c38022 0x440d582f10602 0x353445c4b29834e) (w 0x2c00a85c51186 0x105c59348c38022 0x51c27244178d62 0x276c20b82a7064a))))))) (q (q (q (q (q (q (w 0x84410285c5147a 0x22d446186ed1a7e 0xe9c20b414794da 0x11d2108c205164e) (w 0x844192c641054e 0x2de445e42118b8a 0x18643418b9915ce 0x202c4f28cb70d66)) (q (w 0x1f0c693862b0cea 0x8142e28b27152a 0x192c24a87fb0c82 0x51c4ae86db11a6) (w 0x22d410886f50f96 0x2c00a801114da 0xb2c3df4205864a 0x149c5748d268423))) (q (q (w 0x2572192cd270c8a 0x2c0a38417892a 0x842320c011002a 0x84600a80110016) (w 0x230e1ce856f0495 0x257454a84710f86 0x4400a800b028e 0xc142e283250c8e)) (q (w 0x51c4ae8205119e 0x4400c82110f96 0x19f2102c00b002a 0x6141c042118656) (w 0x19b42c8432584ba 0x6a429688bd1136 0x2c0a3895d035a 0x81251ec011002a)))) (q (q (q (w 0x2b445a34205971e 0x2b463148685066e 0x143c205868719c5 0x19fc5e9824b09f6) (w 0x1f5c4e98a6b1362 0x2034405856f09de 0x193454a86750f86 0x1f2c1808b791006)) (q (w 0x814403862d1156 0x19a424383b3147a 0x19043fd8d51119e 0x54005814712ba) (w 0xd5c36848ab8022 0x2f840c885bf0206 0x4400a8a0d16f2 0x1ba4334848b0416))) (q (q (w 0x2c32087fb0b8a 0x22d44558011002a 0x16642b2435794da 0x2de454a88030f86) (w 0x152442a8c5b087e 0x21dc40987f90ed2 0x19d440a87751892 0x18b41ab88d30c96)) (q (w 0x257451e8205100e 0x1fec53688b5028e 0x4400a800b0c82 0x159439388ce8acb) (w 0x19043fd8a6d116a 0x159600880150016 0x19c407f83550579 0xd2c021842886ab))))) (q (q (q (q (w 0x16644ea839106fa 0x2d842e08b1f1006 0x29ac3eb88c10416 0x204c3fc880b13ca) (w 0x6ac0d483551106 0x21540ca856f17a6 0x2a543e180890616 0x192c33a880d13a6)) (q (w 0x19043fd8a3d0c5a 0x25741ab88d30d0a 0x81440385c5028e 0x159440082bf119e) (w 0x22d400a80110016 0x2754401435594da 0xaf45cc82d9046a 0x21dc40080ff0ce2))) (q (q (w 0x2240948ad11172 0x6a40d586850602 0x20344e988150f12 0x1f2c33a880b13ca) (w 0x192c32087fb147a 0x18b41ab85c511a6 0x25741aa8205100e 0x4400a800b028e)) (q (w 0x64c5b08ad28353 0x202444d846100da 0x2dc44ac825510aa 0x54c0ba8209067a) (w 0x1e2453688b50416 0x28f43e58675102a 0x234c32586410ff6 0x814403862d06ae)))) (q (q (q (w 0x2c0a3895d06aa 0x138a0c9c011002a 0x82e23081ab831e 0x29b445a83891012) (w 0x19043fd8a3d0f96 0x18b41ab88d30c96 0x25741aa8205100e 0x4400a800b028e)) (q (w 0x20020a3c19310ee 0x542118b990ce2 0x233c0a380110016 0x234c1aa87cb0352) (w 0x22d432087fb06ae 0x54005801114da 0x64e3318486828f 0x6a6296859913f9))) (q (q (w 0x19a4102c1471a75 0xb662ab86cc846b 0x1fc21aac6d714ed 0x121a1abc27d0602) (w 0xe5c23844238ce2 0x1702214c611028e 0x1596290851b049e 0x812320c7971805)) (q (w 0x191c23842058852 0x215629f8be68853 0x2c1c18481b11421 0x12545d148778c66) (w 0xff41f883f7040a 0x11c431c895d028e 0x21521fbc147072e 0x153445d48558cc2)))))) (q (q (q (q (q (w 0xc346728a4c8a9b 0x22ae25884ab05f6 0xf2c31284a5002d 0x1b6c67744a589e6) (w 0xf7466888ba9183 0x83c2b5875692b3 0x3154186869e9423 0x22ac0444a3d8eb2)) (q (w 0x15bc34287b31912 0x202c4f2880d13a6 0xdda455c8130ff2 0x1e2427782e916fa) (w 0xdde4058a6b102a 0x29b627782e917fd 0xfda568c6e11989 0x5c569cbd7001a))) (q (q (w 0x1a8a48fc455123e 0x2cba574c78113a6 0x261a229c45308ba 0x12c4526445d8926) (w 0x26ec167890c963f 0x89c11885c2965f 0x2cbc47842278406 0x2a4601a8a908b87)) (q (w 0x2c0631883011601 0x22fc1138529136d 0xe9c4ca81c909de 0x11c414981af073a) (w 0x7d423a80c30062 0x1994457892704fa 0x282a113c6390cc2 0x24fa113c22703ea)))) (q (q (q (w 0x26ec47888af85a2 0x261c24081c8965f 0x1f4c09584a696fb 0x22404684530d06) (w 0x8bc4ca80a7015a 0x21440c78b7d037a 0x1da43c08827064a 0x7c44938aa914b2)) (q (w 0x6bc0fa82c903e6 0x18c437b89b70526 0x261c37689bd0602 0x181c04440a7844e) (w 0x1da44118299015b 0x15bc61e87dd022e 0x2a4405341f18c62 0xd40188c16814f))) (q (q (w 0x122a229c9bb044f 0xa8424787d301ee 0x29c229849312ee 0x26ec2e188f1165e) (w 0x3dc07e87d2814f 0x114e64c89768543 0x1f4a22ec6ed08b9 0x25dc1138d370b62)) (q (w 0x7d453b445d88ba 0x1abc30c86809523 0x249c4aa8a8305e2 0x2a444bb81f50592) (w 0x22bc31c817508ba 0x7d644b88f11376 0x249c4aa827d1601 0xb4449f81750592))))) (q (q (q (q (w 0x26ec0d781f5137a 0x26fa0fac89711e2 0xa5c52c87810592 0x6bc168893f05fe) (w 0x21cc44b816d018e 0x170c47880a703ea 0x125c4c340a79376 0x19b41e5848683eb)) (q (w 0x31a40fb89948797 0x1f5c4068bdf1a22 0x268468884ef09fa 0x265431581af17be) (w 0x2f84459445d873a 0x2f402987d289fb 0x184430984fd094e 0x117423a80350742))) (q (q (w 0x29c54a845c89fb 0x14ac27788be88bb 0x273c3a68b9d03a6 0xd143af82170ea6) (w 0x158413e81c9067e 0x74e0d7829314fe 0xdc0e982a91219 0x249c4f888970fa6)) (q (w 0x36469682a1016e 0xd427e80c308ba 0x29c4d788d3073a 0x2caa01aca95132a) (w 0x7ac3e98591016e 0xf141f08029008a 0x149c688866d17be 0xf7422f81f483a7)))) (q (q (q (w 0x80c369838c83d7 0xd163238bea842f 0xf141eb82170392 0xa403287d303d6) (w 0x24a40fa40298aaa 0x23c401a85550052 0x30f2014c0a7152a 0x26f42b7867516fe)) (q (w 0x31a459389b70c56 0x6bc0148b791342 0x23c401a81d3132a 0x25da014c0a7152a) (w 0xa60538029092a 0xd618281810701 0x29e31b84f30a11 0x1da441180ad053d))) (q (q (w 0x18c461e87dd022e 0x178c1f240ad8ade 0x2e430c84a68303 0x1ffa0e9cc530916) (w 0x86414b41eb8aa2 0x2ec1cc41f58436 0x31c56140318062 0xcdc10bc27d02fa)) (q (w 0x2e0a14fc3050c62 0x74c06b438d8dca 0x190c23a8c450afe 0x117616488d483a7) (w 0xc8a27ec5870be1 0x28a465d84730c22 0x125c48443238742 0x161e24988fa8a13)))))))) (q (q (q (q (q (q (q (w 0x164648283bf0019 0x170e65586071595 0x2a622f8cae90069 0xc9c4ea46d3867a) (w 0x1ffe18286d2864f 0x28dc56586070fe1 0xe42457c62f0ade 0x16d413c48b38cee)) (q (w 0x25562ab8680920b 0xb4448582d905a5 0x17f24dfc8d50592 0x1e5c3a884bd0d16) (w 0x19043a949f18f2a 0x29fe37589648c83 0xa0c21587610621 0x2d7420d81570722))) (q (q (w 0x1d14084837b1676 0x9643bf87f30eea 0x2ec441a882f04b6 0x38c18c883b098e) (w 0xcdc32b890311ee 0x55e2948599030e 0x123c07b8c47100d 0x24023b0c6630916)) (q (w 0x7ac483815716f2 0xb24479876110f6 0x34bc47e89bf121a 0x23542ab890b0cc6) (w 0x23fa0abcadb11ea 0x55e48581571722 0x310c54a8a0711b9 0x242c3768a0b0c32)))) (q (q (q (w 0x1d8646a8557148a 0x1d8447e81570b0d 0x161e00380d682af 0x23123b0c33711e5) (w 0x25ba403c7750212 0x358a22dc45108b6 0x1854648483b873a 0xf144e448c5995e)) (q (w 0x33dc6868613077e 0x1a724dfc6630dc2 0xd0c51e8c55096a 0x1d543e387c10696) (w 0x23ca34ec68507da 0xf3c5f8475596a2 0x29162948b848f83 0xecc1e283911201))) (q (q (w 0x2b6e56d89089523 0x20ba4b2c63912c9 0x195c35e8835100e 0x27c64f88c02900f) (w 0x592574ca6b13ca 0x2a5468f4165824e 0x2dc2454b2b96f2 0x19b43218475165f)) (q (w 0x16062c0888e96fb 0x11ca447cc4518e1 0x125c47e43db87b6 0x190c27988ba96ff) (w 0x1b9c63748bb874e 0x1f3626387cc9747 0x1b525f5c34913f9 0xcdc5a94bff99b6))))) (q (q (q (q (w 0x18a432587da96a7 0x302e0208c0a8fb7 0x33ba638c4f31201 0x3522648c8fd0e1e) (w 0x1a6c0ab89091656 0x19a40d08b36997f 0xecc28741a18dba 0x1482304c609090e)) (q (w 0xf142798535049e 0x16ee2dd85c10cda 0x55c48484231a91 0x275c5a944238d36) (w 0x108c479833713af 0x36432589cf13ca 0x55c4848d490912 0x299465f8b310d36))) (q (q (w 0x55c484864b152a 0x2dd454844238d36 0x23fc65f8d490846 0x24243258a9514ca) (w 0x1c82211c69b02ae 0x2de44a940438086 0x24246a485c50846 0x23f2211c69b02ae)) (q (w 0x55c48484970e32 0x24342e28a950d36 0x34644b744238846 0x35246218c129523) (w 0x23d434d81571212 0x55c4848b7f0846 0x55c28444238d36 0x310c5484b318d36)))) (q (q (q (w 0x23f4211870f1922 0x116c27044239662 0x1c3e1e78c7688b7 0x190c1d380cd08f1) (w 0xf1c0c985089523 0x254c4a588d49663 0x2cac59889fd11fa 0x19b448689090692)) (q (w 0x108c48586690cc6 0x1145d388f3078e 0x2cc651780fd10f6 0x23f423886390a11) (w 0x2cc40294b378742 0x2dd61a48cb89663 0x28a2521ca430b99 0x3443994c138c72))) (q (q (w 0x32644478a848e67 0xe62447c6390b62 0x64c2d88c99016e 0x1426447850898ef) (w 0xea425380bd07f9 0x122c0298c918b22 0x11cc30886131a1a 0x32fe122889f08ea)) (q (w 0x17a452683030699 0x1a1435f8a27048e 0x122a2f4c75b0efa 0x1cca3beca290c22) (w 0x334642c8cc59662 0xecc4808b1713f5 0x2ee425582fb061a 0x241c3d9869f0646)))))) (q (q (q (q (q (w 0x202c45589d314d6 0x10742b68675101a 0x9c485868508aa 0x15fc68a8033005a) (w 0x23fc5328cc510b2 0x2cac48188f71096 0xfbc44789090c96 0x1df405b83f30806)) (q (w 0x223c4848b7f197e 0xc36007858685f7 0x7b623881ed094d 0xce2bf80331969) (w 0x25bc2c889eb0896 0x142447e8cbf113e 0x122217dc13705f6 0x110c34e40338066))) (q (q (w 0x173453389d5080a 0x274c3f9883109f2 0x29ac3f2883f0fae 0x15bc1c881970fc2) (w 0x23dc48386ff12a6 0x242c47e86b71206 0x1d52191c90109de 0x21d4495887b066e)) (q (w 0xc8c37e88f5060a 0x13840b580330766 0x192c595847b09c6 0x299447f849b197e) (w 0xbec5bc813703a6 0x108c485850911fa 0x19d2019c88f1212 0xcc22f89071156)))) (q (q (q (w 0x240c47b84231216 0x299447f864b1656 0x23f409b82fb03a6 0x334444789090a12) (w 0x184c2534033997e 0xbee3148aec83a7 0x25bc191c6951391 0x10c422a8b7908be)) (q (w 0x19a4374848709c2 0x32421f7c033121a 0x11d423986130742 0x122c59884870e66) (w 0xcc4868669113e 0xe843998472880b 0xfbc5bf44319662 0x944551450995b6))) (q (q (w 0x94634786cf05ca 0x8d2172c4231215 0x14c6228475016e 0x2a1211ac66913c6) (w 0x241a2c3cc4718ee 0x8d6019890d046a 0xcc48686e508b5 0xfcc11a8b3708b7)) (q (w 0x19342cd8cf2846b 0x1e345bc874f1202 0x11cc2bf801b073e 0x241c2b7824b073a) (w 0x278c243845b0766 0x28dc25784ab11fa 0x19a448188f710b2 0x100c5958033121a))))) (q (q (q (q (w 0x161c484862907e6 0x142447a82e5113e 0x10c411a864311fe 0x18fc36c8250846b) (w 0x1b545358baa85cb 0x24ac33a832b1016 0x299434a8a370c9a 0x1644485890111fe)) (q (w 0xecc2118b79152a 0x101442c817d090e 0x161c4848b2b046a 0x19a444f850911ea) (w 0x2b7a11ac033121a 0x27ec350892b0b2e 0x2a5420288ff146e 0x8d4019890d0cd2))) (q (q (w 0x202c535880d13a6 0x108c48586290cea 0x2cac5bc89010c9a 0xfbc42c88f502fa) (w 0xecc24b88fd080a 0xcc4868669090e 0x8d42c38908846b 0x274c44e4235913e)) (q (w 0xcdc1bf43ef8fae 0xea46968bde880b 0x34143b583908847 0x14841ea80a68863) (w 0x13cc2a581ef03e6 0x10443ad445b8cc2 0x1a7c35084cd041e 0x209c5638a270d7a)))) (q (q (q (w 0x19543af876913ca 0x31c43145098d0a 0xebc03c841c8b37 0x36c070870a80f3) (w 0x12ec1f484b681b7 0x19bc1e481e281c3 0xa2615d828883c7 0x10dc54987e3002d)) (q (w 0x2b2434c88a90a3a 0x19bc27982870c4a 0x81c10680150c8a 0xaec06782888577) (w 0x1914279866f160a 0x8cc06782aa8513 0x77c10a81c30a0a 0x54322828709e6))) (q (q (w 0x258445441c38512 0x13cc00780150386 0x77e11687be8387 0x8ce0a38547118d) (w 0x77a144c3f70fdd 0x13cc11981e3038a 0x51c46341c38386 0x14dc299809e828f)) (q (w 0x70c29b88df0386 0x12941d68478838b 0x2bdc1cc80f918ea 0x19bc0e283cf128e) (w 0x14c40a38645050e 0x8ce57881df8386 0x2bd2102c2050fdd 0x35457b42878cde))))))) (q (q (q (q (q (q (w 0xaac11982048557 0x77c0e18531050e 0x134436141c3838a 0x190c0fe8502838b) (w 0x1bc0138c1683bf 0x14ec1ee83e108c6 0xa2429d83e080df 0xf92102c399072e)) (q (w 0x31c2119c3a108ae 0xe9c3538a1d037e 0x10443f641bf8c86 0x18a43ed869f0b4e) (w 0x1a8424e86850c96 0x274c40a87890d0a 0x19d440589e5101a 0x32e421686290c96))) (q (q (w 0x191c44f428793fa 0xad2155cb290602 0x289a15dc2b31836 0x51a123cc2b048e) (w 0x18d42c444379642 0x70629b81c088f3 0xc2252c6df1189 0x1a543d54031834e)) (q (w 0x12de3188bd2834f 0x255225dc6611355 0x18d453f45038c72 0x151e32b8d608a63) (w 0xa2a058c4e70161 0x196452b44e78c7e 0x169e2af87ea8b13 0x2662322c65118f1)))) (q (q (q (w 0x101c5e3469d8802 0x17c618285f08d4f 0x182236cc65b1815 0x196417745ff8bfe) (w 0x1826318898a85df 0x17a2399c52f1155 0x14ac4c945e9970e 0x117c1c64755933e)) (q (w 0x1df62cf8a268ed7 0x16023f1c55d19e1 0x1a5463745818746 0x9941c647eb8dca) (w 0x1146228843c871b 0xc2417d82231551 0x274c40a87690c52 0x12d43d947ed901a))) (q (q (w 0x1a143148c55147a 0x1ece3a787bd07da 0x14543deca5d0251 0x1fce10c84fa8fdf) (w 0x254227fc56f09fd 0x212e103820d0b7e 0x27da44ec6851605 0xaca44fc6310616)) (q (w 0x288a16fc2df05ba 0x22a633684f30a6a 0x15b44f28b190bd9 0x24ac565877f0a4e) (w 0x22ae314868506f6 0x5f419b85e116a5 0x231606684748bc3 0x249c48788b31231))))) (q (q (q (q (w 0x2a541ad48c7924a 0x71619e81c492a7 0x33024aac1ef07c5 0x2f443b3496f8aa2) (w 0x1dd441889d69317 0x266619b87e90fca 0x161a4d5c27d1585 0x154c66049f7919e)) (q (w 0x61412e8404943b 0x1fc464b882a9447 0x242c13e82d1127a 0x25d432e80eb059e) (w 0x23bc164892513ee 0x20ac0b589a49057 0x273c3bf8a23109e 0x25d4167890b16b6))) (q (q (w 0xb24492833713ee 0x20ae47782d1127a 0x140e32f86e10a05 0x20ae477882b137a) (w 0x26d426b84dd140d 0x29ac4e644dd9056 0x20ae40a880b0eea 0x213e34a812717fd)) (q (w 0x2e0a485c6950d9d 0x13bc63149cd8dce 0x281a4fbc62b0a56 0x97401a4a578dca) (w 0xa0c62a8aca806b 0x16842cf84ab0bf2 0x3ac2f08a390fe2 0xc1432a8685066e)))) (q (q (q (w 0x83c63d4a6582fa 0x27944e98acf147a 0xfb4114877f0f02 0x12c418286850eb6) (w 0x1d3c59942298956 0x29fe1e48be2947b 0x2a8e3ab878f1701 0x2b1e17a82830fe1)) (q (w 0x15bc4ea81bf11fd 0x1dfc56589e50ada 0x23d43f8837b0bf2 0x55c342867315b6) (w 0x31ec4ea8148837f 0x1a144e789e5055e 0xf8c02a8c7c9593 0x95441f84610902))) (q (q (w 0x2b243bf837f1446 0xdc03281bf0606 0x21644628c610512 0x155c67b890d14ca) (w 0x23dc4818ac70c72 0x19cc56d88f50b8a 0x2354479865d01d6 0x6fe24988fd02ae)) (q (w 0x5ac0c289a5107d 0x23d424988fd037e 0x11ca0dfc67315b6 0x11740df43af875e) (w 0xb243b0890c837f 0x23d431c855719ee 0x23540df867315b6 0x117637b8a06837f)))))) (q (q (q (q (q (w 0x28720dfc1bf120e 0x23540df88fb0c72 0x9745c5883e8903 0x195c4808a7d115e) (w 0xcd4071890d16f2 0x155c47f88f3137e 0x55c0ba8cb10592 0x198c3398adb11ea)) (q (w 0x120448381bf11f6 0x26fc26d890c8ec3 0xb242ab88ff11e6 0x63451b86631962) (w 0x63c41f825d02ae 0x21ec0df88fb09ca 0x19cc56d88f50ec2 0x55e46a8481120e))) (q (q (w 0x55c37080331219 0x2dda019c1bf11f6 0xcc04541578cc6 0x28ea019c88f11f6) (w 0x2aa045c6fd0322 0x19ac20c41bf831e 0x125411a88fa8903 0x2732019c0331212)) (q (w 0xdaa11ac26d0a7a 0x13cc30986990b06 0xc8e1fc832289b7 0x1cfa34cc30b0e7d) (w 0x1d863ee87690f5a 0xe3241fc4270a1d 0x2b521c6c45f0a76 0x33c5cb48598816)))) (q (q (q (w 0x223e333890a90f7 0x1db452c810f09d1 0x194419b8c670fe2 0x15f2457c30104fa) (w 0x1af42168a4d18f6 0xd64189457d938a 0xd6621183e08627 0x17f246ac70f0511)) (q (w 0x31143e548f3963a 0x23aa47ac647072a 0x124c4b848f785a2 0x23f6166803291f7) (w 0xa2247fc6fb1959 0x27b2480c0d1019a 0x39c25e490381a2 0x154453b88de897b))) (q (q (w 0x23dc16886f90926 0x238437c8a3a920f 0x241e47b890705a2 0x1aba484cbbd1891) (w 0x25941c3890d8c32 0xca21c3c6350df2 0x30b447049bf8692 0xc2c4e6c857032a)) (q (w 0x27b62a886f914ee 0x1be42a88a771399 0x287624988e0939b 0x31c194834916ae) (w 0x27b446b88df139a 0xb1c47888ef0c62 0xdc41c38cc914ee 0xb442a886f9120e))))) (q (q (q (q (w 0x154647b838791fa 0xa2247bc30b0a45 0x3184448814f16be 0x1dd44368c49032a) (w 0x148c40a82f10616 0x25c431686510cea 0x23f624b8981092a 0x33bc6218d1917ad)) (q (w 0x2ecc5a249078dea 0x42c40a87ed0eea 0x23f433a80c50192 0x18b432889571346) (w 0x26d43428c1104fa 0x254c24b8981120e 0x30247ec9b71336 0x334091848b0c3a))) (q (q (w 0x318414440c181ee 0x922060cb5f0182 0x9042d281cd08d6 0x23f44d94241868e) (w 0x2d345eb42498aa2 0x26a433483230d26 0x125424b89711302 0x1a5453d8a5088d7)) (q (w 0x26cc23582488c3b 0x12544b842498aa2 0x9242a889b316f2 0x31243b789c68493) (w 0xb7c11f8d0688d7 0x301a47ec2b50566 0x19444ee82b5047e 0xb2c475490784fa)))) (q (q (q (w 0x2562124c2490066 0xb14475495789e6 0xf92124c2491242 0x32ec01383c50ab2) (w 0xebe1d48455075e 0x40608080f90511 0x10f20b7c16f05f5 0xc2c0b7443d877e)) (q (w 0x256642b85598c5a 0x281a4d1c6170579 0x19344b549c78dfa 0x271c124464f8c9e) (w 0x27b629d8d46939b 0xa5a532c4b71499 0xc2417d82238446 0xd0c1a58a4c85f7))) (q (q (w 0x2e9c5ea847494f7 0x12544b34a7d8c8e 0x2b5624b88e09593 0x25aa56dc9cd058a) (w 0x12544b44adf892a 0x8e206802295db 0xd3639587790699 0x6f627981bd15f5)) (q (w 0x29c28283ad0b25 0xeb629984f30c6e 0x10362808ccf0b25 0x7cc20683a70e19) (w 0x14cc27986cd075a 0x142448a440d837a 0x1da44138587159e 0x18dc23a80c3052e))))))))) (q (q (q (q (q (q (q (q (w 0x248448e88a301e2 0x14cc28e8597035e 0x18c40f484f30cc2 0x243c16780330602) (w 0x249c492868505a2 0x2df41fb440d881a 0x103403b89151926 0x2484167853309e6)) (q (w 0x2ec312440d8382 0x24546498a8507ee 0x14141d686a900ee 0x18dc33081c1081a) (w 0xb3c5a1853309e6 0x24521d6c921037a 0x1d7c1e789e50a3e 0x9ec14782991002))) (q (q (w 0x7a426d88290c4a 0x14140ef81c1035e 0x68c2cb85d70b56 0x249448b86310602) (w 0x1bac37b836b124e 0x243c0de83ad0dbe 0x198416782d10066 0x228c29984f30c6e)) (q (w 0xaa423941bd9686 0x235a0a8c151074e 0x17441c041bd837a 0x77e54e80168383) (w 0x142a0f4c4f31a71 0xfd213dc29b018a 0x89c0e343ad8b26 0x29c0e18c290462)))) (q (q (q (w 0x1e043038c588387 0x181c33f4227959a 0x1dc3768966879f 0x70e1d381c2881b) (w 0x6f226dc4dd1309 0x1a1430441c38386 0x142e50a867e8a03 0x6f60de82c90385)) (q (w 0x24520e1cb791229 0xb2448b8b790926 0xc9410588408a3f 0x1824413887d0f12) (w 0x24642b7868516ce 0xcc1808921037a 0x2494168890f059e 0x164e164851f182a))) (q (q (w 0x15042c98cb3124d 0xfda28fc2c90a3e 0x1c3a2c9cc61118a 0x147c46b40fd81fa) (w 0xa6a2e8c2c30b57 0x18c430686050a16 0xf3c14d450b8602 0x175e64b883c879f)) (q (w 0xc044138789064a 0x23c43708ca68c1b 0x18e4180860d16ce 0x164c2308a7e8c1b) (w 0x183630688e28d53 0x16ac30682c711b1 0xca306c1bd0a3e 0x16ac30682c38586))))) (q (q (q (q (w 0x21e4105842e8c1b 0x23c43428609159a 0x23640be853f19ee 0x238c42b856f058e) (w 0x147c2d581bd0c72 0x6f62e880330c1a 0x23ac0de8c1509b9 0x40446a41bd8a3e)) (q (w 0x2de428f8c2c8b57 0x1f5c4e98a088ba3 0x2382306c56f0c5e 0x6f628f81bd0ba2) (w 0x147e47082c9122d 0xc5a2e8c3010fdd 0x1bdc57e431782ea 0x14e60de85390a3e))) (q (q (w 0x7741f185db04f1 0x124c29c470d80ca 0xb240e1c1c30a73 0x108c037470f91be) (w 0x11ec1e287c113da 0x1c3c0e181bd0592 0x176c5fe406f8a72 0x2154127804707c6)) (q (w 0x13cc03782ad1052 0x15fc05c8168837b 0x9e404c8475118a 0x1943e981ef0c72) (w 0xcd444b832b00d6 0x1b442881851506 0x25dc03b89bd0602 0x24fc167803316f2)))) (q (q (q (w 0x266037853f05a2 0x26604c83d51ac5 0x234c1e48c470409 0x179c46841698132) (w 0x8140ee81fb04f2 0x5a41f183e10752 0x32b429f802911a6 0x32741c041698132)) (q (w 0x29644e78781056a 0x21cc0be889f0ebe 0xc0404c8169118a 0x197403b80eb137a) (w 0x24fc13e8b7912ee 0x1bc16782d10066 0x23c429f86390052 0x5a637c8cae8133))) (q (q (w 0x18bc3eb89d315c1 0xcb456341c38ade 0x9e420983e28847 0x1940ee841387c2) (w 0xfda29cc5930792 0x179e6508d3701a2 0x2992387c2cf0065 0x28544d84779960e)) (q (w 0x20a619a87f08f83 0x6f241ec33719a5 0xab433081e51526 0x2d0c29984f300de) (w 0x7962da86d0837b 0x21562b78b0907dd 0x2c92053c9d9014d 0x2ab433f48d19626)))))) (q (q (q (q (q (w 0x3f42f348d58c5e 0x116622c83e481fb 0x28122f3c0eb17f5 0x2172364c3370d92) (w 0x24e4498887f11f2 0x5cc2f388df0d92 0x72c02383e308c2 0x4bc10685c104f2)) (q (w 0xdba2f3c3c9001e 0x78402683e309be 0x7861e48051008e 0x10bc5118b0d106d) (w 0x2d4c41a878911d6 0xdbe342846111b2 0x1cbc4f28b5311b1 0x3ac46f44df8d0a))) (q (q (w 0x5ac02c84df0222 0x165c1b784e307c6 0x34c2f381e104f2 0x187c23a84a70186) (w 0xab41e480130aca 0xb3c5bc8a2902a2 0x305426e8cf70132 0x329c33082cd1a96)) (q (w 0x1bc019863b0a7e 0xdbe1ca828883c3 0x27bc31d8d4b03c2 0x227447141e18066) (w 0x17822f3c82d13a6 0x2d4c2f3886d060a 0x352c1b745e78d0a 0x18bc114436f8c76)))) (q (q (q (w 0x25a443182db0bce 0x854496896d12e2 0x1fc088823701d6 0xaa415380d302d6) (w 0x137c23a84e30186 0x9dc13c85970b72 0x1641b78a7f008e 0x107c22583c107c6)) (q (w 0x28a44f7858d03c2 0x137416682ad01e2 0x352c0a38c1502a2 0x18ec67b80990cae) (w 0xb3c5bc806f0a7e 0x124c4ba40478066 0x23ec4c0407f89b6 0x201424987fa82a3))) (q (q (w 0x8de55388ee83c3 0x9de02280510825 0xb3c2498b7911bd 0x11e01980471622) (w 0x218a11bc23711b1 0x2b4a16dc92d060a 0x1f1a1b7c0170026 0x13cc05344138d16)) (q (w 0x1dbc5a940a78a66 0x14ce2588adc89bf 0x1a1431783370f45 0x25a44ba8863125a) (w 0x16e617f82168b1b 0x11e42f3c1470b0d 0x7ec69e8d128c77 0x164c036853903ba))))) (q (q (q (q (w 0x237c423854118c2 0x95431d897104ba 0x26454b872d05e2 0x18d4037827d0dae) (w 0x11e4023829300ee 0x150416946c989ea 0xa4c03782ad194a 0x24b22a0c635008e)) (q (w 0x1dc2a086c90c76 0x2b0a364c0470526 0x9341b4483785e6 0xf241f1827917fa) (w 0x3184169828900ca 0xab436481cb0a7e 0x11e4023829300de 0x4942a086d71a6e))) (q (q (w 0x3f443f436989ea 0x61c0bb892d1272 0xa4c03b812506d2 0x16e207ec479008e) (w 0x5de4968863066e 0x150436b809916f2 0x1dc31980fd024a 0x3f603780470526)) (q (w 0x20d41b4c7751891 0x150431d840c88f3 0x11c14980fd024a 0x1dc0ab896881fb) (w 0x3f45c880470526 0x176c35a8bfc81fb 0x22a422d81d907c6 0xab41e2885f0106)))) (q (q (q (w 0x4965a1853f00de 0x13cc07e83a70a99 0x2d0c37182d30c6e 0x11c149806f055a) (w 0xe8c6678c2883b3 0x1b8c169845b03b2 0x11c149806f055a 0x71a0eccb430a7e)) (q (w 0xe8c05384151616 0x6f410183ad07ea 0xa4c0ec870105a2 0x18dc29f80fd008e) (w 0x30a2053cb4309e6 0x116c5a1853f0302 0xab431b816905a6 0x606023829300de))) (q (q (w 0x6f61e985db1a61 0xdac0e3c28f03bd 0x6f446881e1002a 0xb4c1d585830302) (w 0x29c0b485810b6e 0x18dc2798b43024a 0x11c14982ad0cc2 0x1632053c53f00de)) (q (w 0xa7c43241258926 0x33409284db125e 0x1bc02383c508ea 0x2640b480a701fa) (w 0x176c1f14125894a 0x49425d852103de 0x1bc156816905a6 0x198465380470526))))))) (q (q (q (q (q (q (w 0x28dc49b41258a7e 0x136c4b3892f110e 0x3f4023829300de 0x1b1c05d84748303) (w 0x14fc33084bb0aca 0x1a8a05dc125194e 0x28dc2b7889f142a 0x25c4496896910c6)) (q (w 0x129a0dec29312ea 0x1f436286c705d6 0x11c14982ad0e02 0x221203ec0fd00de) (w 0x20d43ba8c490926 0x57c31284c1176a 0x198405b82910172 0x26432b8047055a))) (q (q (w 0x2a4c129847500de 0xe141c588e10346 0xf1403e82d10dc6 0x329c29f81250176) (w 0x1f600b8661038e 0x2ee260846b10f1 0x15941e48c470731 0x19840b486e3028e)) (q (w 0x49603e8ca70a7e 0xf141e48c4703c1 0x2cf4102415f80fa 0x351429081dd03de) (w 0x1f409282d302be 0x11c149806f055a 0x2f9a03ec53f0cc2 0x12ec168843311a2)))) (q (q (q (w 0x16dc63683c10e02 0xab43308ca700fa 0x18e429f80fd00de 0x25a427f897080fb) (w 0x25e427f8980824b 0x1d9408b81250926 0x6bc23a80c3053a 0x15c23380a503f6)) (q (w 0xb4c0ee806507c6 0x9f415684a50dc6 0x329c29f84ed00de 0xf2431880a702ae) (w 0x11c1498471073a 0x1c02052c07d0c2a 0x4961e482d30e1a 0x170412981670175))) (q (q (w 0x21e20afc3c904f2 0x72c0268bbf02ce 0xe141c588e102be 0x264092816905a2) (w 0x3f403782ad014a 0xa4c0ab8ca70a7e 0x13603e8615008e 0x21942b787c1113d)) (q (w 0x124c4bc8981125e 0x35c23a40a5837a 0x1c0268107155e 0x11c14982ad001e) (w 0x55c30a861f00de 0x292026c07d1a46 0x3f4037804704fa 0x129c05c8396814b))))) (q (q (q (q (w 0x11c423a8125988a 0x124c257886282bf 0x496092847082d3 0x6b4691804d02bd) (w 0x13603e861f0c2a 0x57e03e86150b25 0xb4c38081dd1209 0x221c268846a8347)) (q (w 0x11c03780bb12ce 0x59a05dc09902ae 0xe141c580bb012a 0x9dc0d182d11992) (w 0x1bc15685c502be 0x329c07e80470526 0xfe429f807d0c2a 0x25520afc04d0782))) (q (q (w 0x5441e083fb089a 0x1bc156855105a6 0x55c29f80470526 0x5a40c04167809a) (w 0x113c21a819b02c2 0x29413c81ef07c6 0xab416987010b6a 0x55c653853f00de)) (q (w 0x35c2e283c1014e 0x59c0af8c4508ea 0x1f430a804d01fa 0x2ea026c0470526) (w 0x33241c2838b02c6 0x2dc05c804d05a2 0x57c23a8c4501ae 0x329c023829302ce)))) (q (q (q (w 0x1fc29f807d0c2a 0x13660980fd02ae 0x1f634284df18cd 0x170203fc06d08b1) (w 0xfe454a82790872 0x14e41e481dd00ca 0x3372052cc610b26 0x22434f89310ada)) (q (w 0x227c1858769104e 0x9f449c80a510ba 0xab41698d4b0c62 0x1a14023829300de) (w 0x14fc31c8cf70132 0x29e07e804d09ba 0x1db443389d316cd 0x218c0618b5b1462))) (q (q (w 0x352c14980a519a6 0x26419b85b90602 0x18c429f863919ee 0x11c07e804d09ba) (w 0x1eb419440a580de 0xc0419b80a512e2 0x33dc1698099014e 0x1bc15686391a96)) (q (w 0x1374318853f0526 0x2de402380fd009a 0x1a92023c04d11fe 0x209c46a404d895a) (w 0xa643b28769022e 0x20f2037c3010c62 0x285427440998602 0x2a7a052c6310d3e)))))) (q (q (q (q (q (w 0x2afc5ad807d0b92 0x1a1431880eb0602 0x31c18580a480fb 0x2e61958328814f) (w 0x2d9a05dc2c9124d 0x55e53380fd93ce 0x2a8a0afca951329 0x30cc52284b70366)) (q (w 0x16642b78c3d1876 0x1a1458386310fae 0x14a4533882d13a6 0x59e62188dc82c3) (w 0x162c5ad4169952a 0x8641074181866e 0x275461e85cf0f32 0x27943ec87f91806))) (q (q (w 0x206c4108823084a 0x13bc329889d13ea 0x14a42b785990cee 0x14a453a419b8d0a) (w 0x1a1c64141a389de 0x175453a867f080e 0xb3c12a8033161a 0x144c2c481cb03f6)) (q (w 0x1e2453587f51046 0x1f743ea87d7022e 0x196c317856f148a 0x13820d6c52909de) (w 0xecc0d684db0dda 0x26842ab84d707c6 0xb4449f8963008e 0xa64db8029135e)))) (q (q (q (w 0x29120d6c6ed19dd 0x1374317856f1496 0x2634428825d035a 0x26dc294843f08c2) (w 0x25da0dec0471342 0x11740de80290b0e 0x358c1ce83a7132a 0x140c46982d1127e)) (q (w 0x36407584528053 0xa6c319815e837b 0x6f4088873114b2 0x231443982ff018e) (w 0x18e4167803304fa 0x19442887d3030a 0xa402c806b00da 0x2ec28182d1127e))) (q (q (w 0x29744ea40298a06 0x246205dc33d0252 0x57e4c4898f0162 0x6f6053856f1261) (w 0xd243ba883513a9 0xcdc1ab41c79892 0x18e466085e683b3 0x24e40de885c83bf)) (q (w 0xc9442041bd921e 0x5f456c41e19242 0x9f419b8ac284a7 0x2b2c1dc8d08851f) (w 0x231c317881713e6 0x1a1434d89191576 0x2cb40be891d1242 0x1a6c48d891510b6))))) (q (q (q (q (w 0x2b1c2998a388523 0x263c075862f09d6 0x2b9c2d2897110da 0x195c4e2878113a6) (w 0x1dfc4f28b530abe 0xa66342833706f6 0xa644cd80891311 0x1a141bd878113a6)) (q (w 0x26941294089866e 0xb3c51b425382d6 0x11c14882530112 0x1c3a044c2d101e2) (w 0xb2454a8089037a 0xb44342855703be 0x10fc41d836c8113 0x71c04981bd89c6))) (q (q (w 0x18bc2b784ef0a52 0x243c49c89310b32 0x24e09b80471266 0x2a0c129c10f0651) (w 0xcdc180863112e2 0x2c403e896a8523 0x32a40f8407d8522 0x248448d881713e6)) (q (w 0x24c180815f00fa 0x19454a82cf0066 0x22463088c50512 0xa41688503008e) (w 0x155c0ef86390592 0x281c1b7402988ba 0x6b403ec6931a32 0x135c01484db0dda)))) (q (q (q (w 0x18bc277836c8053 0x246455d85290b32 0x2ba2044c9211236 0x2c0c4fa881b088a) (w 0x194c2cc856f0a52 0x27c2049c68509de 0x24c25684d91486 0x13bc3298a67050a)) (q (w 0x16642b786850a52 0xf941ce8a448127 0x30cc416843f0fae 0x15bc342852914ce) (w 0x15cc0d88b1a82bf 0x2cec4f841df84b6 0x29ac4f287f90986 0x1664329875f0eca))) (q (q (w 0x2aca142c52909de 0x300a148c65319d2 0x194c3f488350986 0x19a419142998b32) (w 0xbae61289fc859f 0x1a4431f81ed08e9 0xe162e2838686d7 0xe1e31c8a291359)) (q (w 0xe2e22586fb09c1 0x34ca1d1c66317c1 0x197c19143ab87e6 0x356c47843ad808e) (w 0x29143ea89e5075a 0xeac477856f0c5e 0x358c54a839d11c6 0x11c472838b070e)))))))) (q (q (q (q (q (q (w 0x21e437d838511d6 0xb1c46b863917da 0xfd619589de8717 0xfe63098b4d1391) (w 0x7342ce8bcb1739 0x14a45b1440d8cb6 0x358c471839d086b 0x10e602388e5152a)) (q (w 0xb1c019890911ad 0x11161c588e1059a 0x1b8c5a68323070d 0x237c3318385008e) (w 0xe1e1c588e10926 0x18bc04989e71139 0x240c06683f688a7 0x235c13e8a8710ae))) (q (q (w 0x28c416682c70066 0x1a1431c838511d6 0x23c42228879091e 0x124c46f8663070e) (w 0x10e2166c38b11c2 0x18bc049882d0fae 0xe1c47882cd11c6 0x239447388db0926)) (q (w 0x23ac1c588e1008e 0x11e418c4093870a 0xeac5f089ac859b 0x18d433183851886) (w 0xc6604988ef0dde 0x1bbc18c86631961 0x2872049c09311de 0x24e04988df0716)))) (q (q (q (w 0x18fc46f866904a1 0x23b444d86dd092a 0x125c47643198126 0x318408043858126) (w 0x1ba468d41018916 0xe1e1c288e111e2 0xe2e4768a95183d 0xe144708a0d11e1)) (q (w 0x23843748d188873 0x4ba222c8f1070a 0x165c1ca86d106a6 0x1fe42a485cd0066) (w 0x7dc40a88130ed2 0x235c47186510ade 0x69c34a84a7152a 0x23bc2228455135a))) (q (q (w 0x24c476838b0632 0x215c2e288f10dd2 0x10e421f8191070e 0x138218cc38511c2) (w 0xc641c288e10dd2 0x281c475431991e2 0xe1447086e90632 0x271c56a431991e2)) (q (w 0x17a21a9c09311da 0x2021c3c9c516b2 0x62c57f814b0636 0x24c04f408187e6) (w 0x318462e87be813f 0x307c0fb873310ae 0x237c5d38a9511c6 0x192c47388db013e))))) (q (q (q (q (w 0x23b418c835311d6 0x312443c409f8126 0xe540ca8033029e 0x1ccc178877510ae) (w 0x15bc0fb816f102a 0x239c46d88e3183e 0x18a418c88eb0c96 0x1efc54a809311da)) (q (w 0x235c1c288e106a6 0x31c47b414b813e 0xcc42b8c250637 0x52c4f78c6116f2) (w 0x235c04988ed06a6 0x28642a4414b813e 0x166417543859946 0xc6404988ed11ca))) (q (q (w 0x21e41a48b7911d6 0x235c1a9831916be 0x23b461c814b013e 0x33bc4d6409f8126) (w 0x23bc62186f51a32 0x24c4768ad5013e 0x3460688bc0813f 0x4b20a5c53b0ed5)) (q (w 0x2d7c359887905e2 0x238c4fb87bf0ada 0x311454a839d016e 0x27c46c847108ea) (w 0x192c68680d90c8a 0x23bc61288d70c32 0x23c4472859905d6 0x19c450985c50cda)))) (q (q (q (w 0x122404f88d9090e 0x64c47642eb8d6a 0x275a0c9c3b305d6 0x2054405877513ca) (w 0x7da175c657066e 0x195c54a88e3063a 0x161c029866d11da 0x1fbc3c188df14c6)) (q (w 0x34c42b82370922 0x38c0ec8033185e 0xd2432b869b1136 0xca1a9c17506e2) (w 0x27c46c438b971e 0x15bc2e1409f86a6 0x5d4071833511d6 0x238c4b2862f11b2))) (q (q (w 0x239432d86e10cbe 0x34c11b8857008e 0x1a6c15688f105a6 0x33dc2a5809f0632) (w 0xd4e04f88f10c72 0xcc3348053185d 0x194424a835711be 0x38c0ba835311da)) (q (w 0xc6446c833511e2 0x285c0194353813e 0x1e0452c84e90d6a 0x23c4061889b025a) (w 0xd5e04f831911b2 0xc04069c0d30065 0xfce46c869b046e 0xd4c47083571859)))))) (q (q (q (q (q (w 0x27e04f831907e6 0x1dfa18cc6310e2d 0x30bc1694353979e 0x24c64c85b101fe) (w 0x27c15188d686af 0x122c477835710f2 0x27e5428c2d0cc6 0x208c12d85251499)) (q (w 0x1f8408b838114da 0x15bc42a8b850f02 0x3212151c62f0a52 0x181c56143578dbe) (w 0x18c417f87a30306 0x1c84613827a8873 0x5f4063886a84f7 0x35e14980d6888b))) (q (q (w 0xca067c0cf0065 0x35401942a7854e 0xaa6154803281ab 0xca22cc6470065) (w 0xb0401942cb8596 0xb4e14982d28583 0x72216ac29305a9 0x2d3c01941c98526)) (q (w 0xe561ca803288b7 0xca233c9ef0065 0x2f540194479985e 0x12ee4b08032894b) (w 0xca260cb4b0065 0xc8401944c3928e 0x1de14980768643 0x345226cc2930afd)))) (q (q (q (w 0x10a401944df8526 0xd161a280328853 0xc32276c2930fc5 0x23d401942938526) (w 0x13fe53e8032861b 0xca281c87b0065 0x18f401945219692 0x184033822c8067)) (q (w 0x300a030c1db051a 0x29ea033c4ef0b32 0x1fea116c4d30996 0x2a1a07ac0fb01ea) (w 0x96439645338d0a 0x151c5a24539839a 0x25ac45d89688a7f 0x1714293852d0a5e))) (q (q (w 0xb745b78c8c8a83 0x5bc64485cf15ca 0x204c3fc880d13a6 0x202c4f28a2713fa) (w 0x18a4325867504e6 0xd2c3d942dd8d0a 0x132c26987c70686 0x15363168cf48687)) (q (w 0x15ce0368543089d 0x4ae09581d308e9 0x15fe5ec89db09b9 0xc1442a87810069) (w 0x21822c0c93b10de 0xf041e482050256 0xf941f1899d0752 0x6642c085270a52))))) (q (q (q (w 0xec2095c245109a 0x2fc30a892303b6 0x129c23a8937017a 0x25741ca84e10d2a) (w 0x29fc47683a910c2 0x91429383e5089e 0x2fe5bc89730cce 0x12ec05e821116e1)) (q (w 0x1a5425383a912ba 0xf8c53f81db00c2 0x150c491886107ca 0x1e04476812d0ae6) (w 0x264412280bf10aa 0x2c7a030c93b060a 0x16245ca81b105d2 0x2b45b88a75119a))) (q (w 0x1dec22c8973018e 0x126c1ce83a908ea 0x269c122886108e6 0x1f84277817d12b6) (w 0x21543c0812d1246 0x24ec182899d0a52 0x17f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1823994134176776196),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,490930293943975942),(20,16711950505),(23,108313439338637),(24,896314743211597958),(25,70124191552762044386181172),(26,11806479219254303629329),(32,108203214755541699262603271),(33,32039153918684608174850087),(35,2040039),(36,127557309071495),(38,940872213290279993158796943420),(41,16510541959),(48,12806807948640918277821998880696527531667948387060847737036829),(49,1085495066833854599),(51,59489565191378213216601385787728773198),(52,1139540463197888669),(55,309517654655852330344134361124),(59,139103723774005),(60,1062963875027230853),(61,1139536613564719249),(62,17181712602),(63,1044947826646524049),(64,66195809783272061550067844),(65,130857387729111),(67,389300641935207681905832873525591345864708),(68,4868347826209959081576364662882358),(69,132506252222623),(71,4422080338314117699579800034803847),(72,1071970524056510609),(73,16711688360),(75,10330604571072852557832),(76,38388006967725399397015572),(79,138555176583265),(82,37783433354932895636430868),(83,4612235516959246426141),(86,309519165776233357734404456468),(88,38388006967746290789048373),(90,130869245464505973024653331),(92,57730487923069800329682964),(93,38388006967746290789089311),(95,337598327469101564149210840637783476002845),(96,131955825041565),(101,11363649242107862032389),(103,10000425012),(104,92369514045574),(105,10537312308),(106,10000310324),(107,702643465285042229),(109,1787965338030366724),(112,1567320846489067548),(115,1787965339640979460),(118,129660504112334830194294803),(119,15827698258648691277843),(120,1491011),(122,7896030709700805820502),(126,14130777986341253455932),(128,1108017464158380189),(130,963857191810539654),(131,117659959279767),(132,3449191),(139,3481957),(146,9224471035571250307206),(148,1441221704109490207),(149,22655594917493420345013447323845320328892891668581),(150,1441187618913443871),(152,1139543212245655721),(153,16846086279),(154,2393557084698662332589892580884502),(162,945899833727092297571810943031),(163,1966243),(164,32040297616812779986280454),(165,1148550411634614448),(167,846764701547470995),(168,131956429471856),(171,38388006967746293205286972),(175,4705855786125880143053124639957086),(176,2576175538829649066693219569819701),(178,8080529676185585819790),(179,9445872513900345164004),(180,1153060609606975728),(183,314474553374993101358751350844),(185,105563720646689),(187,529896371009440431784713445429),(188,4686035998006323879967),(192,314470925933343368480821796917),(196,136354475016279),(201,118208775200839),(205,21104030021522241120936937458699518017),(206,419247152002633912475140212974032112369668),(207,224307217989731),(208,9408979014206107426978),(209,309519165776233375327597371445),(210,2072597),(211,1153061707037810871),(212,4686036011203685048382),(213,123709018071185),(214,139104932864219),(218,1315079681447600132),(219,1315106069726666756),(220,1441205211435089968),(221,136354475212887),(222,41376785307142203759526511094528778338),(223,68009751991578509574258824),(224,279807698323392388059114111008),(225,126035128889807458127282244),(226,38387453448309597328900127),(227,38388006967746290117943327),(228,1026915284114505781),(232,1324087980348203014),(233,16443465882),(234,111225344864159680141066285),(235,11363649248705133297709),(236,314474553264073912597447180310),(239,287236245327359959558202499117),(240,96722920826060015942467638),(241,1044962122311065735),(242,1153061707843231934),(243,1035927981531652230),(244,127558852845701),(245,139104932995287),(246,75566866723420024354283654),(248,37783101291044111051563044),(250,1387137825576951828),(251,1693419988264484965),(252,32038674276312695781498884),(254,125908712800453),(256,1806001728584532012),(260,38387859407305049750503455),(261,15100797073),(263,14905541226988472623148),(265,7268863929742976516229),(266,102266259734690),(267,35061247124809994245414941),(273,11363685274753373151252),(274,2576153250165031468994611160285204),(275,53337808919304938368753045164637028372),(276,11602063203521503361984686988318010814540187697181),(278,314468810017930061362114166815),(281,132506722082952),(282,9408924972109620846761),(283,1135012670489198653),(288,70622499146272975151635090492348579887),(290,1679508),(291,115457101809206639326847023),(292,16107708528),(293,37783396461468940560269372),(296,9445881522749001597090),(297,35062058781549237465686049),(299,314470018906806646047871598609),(306,9408924972108614082722),(307,9150292207624044707960),(309,11843381719552337100862),(312,262460819450183652363227676676),(313,933444573054567718107344601165),(314,279808000370424893023302664236),(315,8560329701575210754183),(316,1071984270166769830),(317,147288125382348640397221569075339567587887553327610505297796628486),(322,51344007483018528566253314883191324734),(323,172884214037719771400932070998304895778876),(324,131951194325124),(325,9408979022453518639266),(327,314471831225602389870454767636),(328,2576138397908276721660621614391334),(329,85771907293237),(331,1387141674136010772),(332,71784924152387173551641183133406773310),(335,4686035980413466746909),(336,9371914350785645805694),(337,907330907077230093650871911531811341262788643063752785952),(338,108203399286036679835312166),(339,12684795956),(340,11074183220),(341,89618586804285),(343,1396149973036613654),(344,13208440776058102145091),(347,2810177),(348,11806479210458210877493),(349,767611684758568444479169282054),(351,139103321989303),(352,12282306612),(353,16711606324),(357,12953395252),(358,4685968444011242233887),(359,9445881515601102069975),(361,105565331456053),(362,136352328237109),(364,140204713124009),(365,7896071240446439505981),(366,2576175541247758991868556340953154),(367,11437512783995016241174),(370,1148557009711145122),(372,108203214755541699262930991),(373,13909417049207180025878),(374,14093884498192558989367),(375,314470925933374893678213390389),(381,940927521831035346569444827156),(390,105562109378612),(391,307041168638452088749129302044),(392,307041168527758110209454997532),(393,7121303503895436451997),(394,1126013170231779475),(395,314471832295536066892524675092),(396,15385147558008749203476),(397,4612231011160595800093),(398,1035953269896061033),(400,1148557008503054388),(401,9445881518900308132059),(402,1441214007528095761),(403,13171547294508356788286),(404,35062058781549237465686036),(417,34712080154090341327987238398079206686231716421663),(418,13154541620),(422,262462633466165444101101944862),(423,311992928795602618697113722910),(424,311992928758686608703401328670),(425,11843381721201604542526),(426,1148557009912398039),(427,1148554810352066750),(428,70126220901793329763860616),(429,1080990369707925609),(431,11363716799951167463444),(432,1044958821762605192),(433,77380661402831870080860319),(434,8194407950801318875095517702299680),(435,2576145825245948775514051426123793),(436,1950128461331210271),(437,1139531115603968134),(438,2353039321721917269672125079879748),(439,131956026753228),(443,7646760605861822893731833157378080),(446,108203214782563847118823462),(449,13577312602189103489072),(450,309521584181099266069793857565),(451,34894767858756205590257700058195897279868710518814),(452,299617157098894247123717963793),(453,1286196),(454,9408924972110761697442),(456,13208440776058035019846),(457,9445881516150992003248),(458,1204276),(459,887298196832829572),(460,896305396087570564),(461,124804368744580),(463,178125984538628),(465,16711868623),(466,127557107327109),(469,9445872510601541746907),(470,1153061709051461851),(471,614090803447454219839420563589),(477,1468220762757849094),(478,1468229558850871302),(485,15503909071),(486,1875989),(487,7708078258235046549356053585633300),(488,1035945575865442438),(493,14026965129),(502,15053020595190753755202),(503,126035128867289459990233148),(504,923326993851793540),(505,864783497432113213),(506,472928157065787804300762931220),(507,80273342496881),(508,77380661402834073668075735),(509,132506654990502),(510,986377388634980484),(511,2072709),(512,119860593524899),(514,11806488200064608370720),(518,279805884750276584673319968799),(521,21103989431939094691250178431488901150),(523,1116972980930379863),(524,135254360121503),(525,10551960984264655495182),(529,37783285587324972227100694),(530,108203214755541699263078479),(532,1605684),(535,756683909819277361),(536,314470925933374897526839713823),(538,13134644792563942072388),(539,127558852305022),(540,37782510824075525559132180),(541,131957436235919),(542,1071974922774503566),(546,11807303351597028188189),(551,1044962121035686024),(552,8892402623948269338766),(553,21104030014092485154350856367713730626),(556,2007092),(557,9408979024651467292724),(558,16712081633),(562,140752589152401),(563,1089588),(565,4686035996356385349663),(567,1837518131762454546),(572,92368977051700),(576,140202162446495),(577,1117019159478968419),(583,135254359924871),(584,1441187619047702557),(593,124826092304153396034289690),(594,81922609283100),(603,1711436585125765173),(604,307041169708493860410606764060),(605,109412279697460),(606,2576128492272046993798201084141572),(608,16979828788),(609,896305396288897076),(610,106389051208812818512216095),(620,702644564997996597),(621,138555176222816),(622,138555177050236),(623,139098691092533),(627,1148557008704381090),(628,11363757332347545362452),(629,114852565098911131977130029),(630,14020390255875379257397),(632,77078319244940828349309135),(638,9445818460806594298029),(639,118209781334044),(640,4686036004053637832735),(641,1134989028707237940),(643,1062977070777794724),(644,420610109544301462175157514935315024281644),(645,4612172452821238980628),(650,14093884498192089227295),(651,9445818464106941358256),(652,38388006967746293205024816),(655,136904230830134),(656,16375849012),(657,4464580473187998277652),(658,14020088509751603241019),(664,139104933036273),(665,4686035998005518549021),(668,314470925933212746498435309600),(671,34896808379662800849669149034555489482536300724228),(672,76170222760986037715804246),(675,1720444884026351671),(676,11363757365882650009629),(678,314473343821745462803484106781),(680,16711688304),(684,314474553374993096960435986461),(685,1657456611449176144),(688,11363739315200122454036),(690,628947897750361596845895565510),(691,11363649248705133256724),(692,1085494518890414276),(693,14093884491595489198127),(702,285857938298936282707408083334315654616395251412582444),(703,123704991252600),(704,41209962478258320305330316300987965457),(706,77380587606848376122130589),(707,16711868578),(708,108203030288100962368938063),(711,1135039063399366828),(712,981902929958592674),(713,134150955778161),(714,1135037413527748780),(717,963856087936049173),(718,108203030288100962167349295),(723,33854018585804027250196524),(725,8855477605104289464452),(726,4888635188480499354405059534512278),(727,9076843046387410346119),(729,9445818460806728515759),(732,4279937393164946939933),(733,9372026984762030350542),(734,1144046262788341934),(735,1080995317645164718),(736,1144046262788145326),(744,4686035992508765741087),(747,123706333700112),(752,38387896273750158593155101),(757,14020097521897922011165),(760,37782916774043986040168465),(763,1387154319325175837),(766,14093884496544566927454),(767,108207937621927976239947859),(772,38388007008281436214435871),(774,126035128889807458127020068),(775,7220825055145248243908484553678899),(781,114861087508177387602190381),(782,77077101642720226835669124),(784,1130507972356915350),(800,3991994022093203360272890240274414771796033580),(807,126458199482487),(827,108505778346419773397311553),(828,3456759802610970293228846919682433648594952196),(829,279807395833728110513388732462),(830,9408695262138332397718),(831,14020088513050138124341),(841,17181712589),(843,1148553160883134623),(844,93091900341310668878880788),(846,68010121102126211715170406),(849,1711436585126035516),(851,307041169708493862060008423452),(852,73753035326197800407015537),(854,136348636741648),(856,140754468831420),(858,17114521798),(861,100615985537171),(864,1720444884026638398),(865,38387453479834795660148768),(870,140204713124072),(873,314474553190408538990575878175),(876,886458763716739102561779728391),(889,1157564208629350464),(898,631425591586668718407550501054),(899,2435051291319650533380),(900,1396185707164516383),(901,1787965337157812228),(903,16711491636),(904,3318039),(905,1842008532686258180),(906,3514711),(908,1148557009308385505),(909,3514653),(910,11843318661460032880688),(911,124826092412252981700476978),(912,32038674285319895036256262),(913,3252489),(914,3318025),(915,9335065929423644672132),(916,1751958533056086060),(917,1769972931565568044),(921,62642445476905408454064726708182335517),(922,3514649),(923,3547417),(925,3318043),(926,38387564200851427920691238),(927,11363739317949035880468),(928,3547421),(929,3514655),(930,3547423),(932,3252517),(934,3252519),(935,14352044320389790793794),(936,14499618272979467206722),(937,1783483730447679532),(938,9298194966416557285481),(939,1819512527466643500),(940,1842030525603495980),(941,14942340130748496445506),(944,13172074213462178717749),(945,314470926191642825358326612016),(948,3547445),(951,3137847),(954,3547447),(955,1157564208629153856),(956,4237311749177297981555786200275051154778791982),(957,1117010917369872504),(958,115457101809206640601972815),(962,14093884494345342033979),(964,3547457),(965,3187015),(967,3318085),(968,2535563673064669834444415701450756),(969,3219805),(971,3252551),(972,3318087),(973,1787978535861379090),(974,126035018231867610875183154),(975,14610298737421724516418),(976,130568490055422470280331314),(977,37783433390982034291671069),(978,3318105),(980,3318109),(981,1153061709118185655),(982,1998869),(984,13245334269153927553118),(986,93091568047714663261249556),(988,37783433336941040001228877),(989,7181353014),(990,1724948480633831455),(993,1026900988382969956),(997,864771401797632064),(998,314474552489432272435614580767),(999,3514721),(1000,1134987379439861884),(1001,1143994578694602878),(1003,3416421),(1004,3449189),(1005,4686036011203080978492),(1007,3121511),(1010,3481959),(1013,1148550411634614491),(1014,113945944534689999508381741),(1015,4686035992508765798431),(1016,292173496603584993957834391574),(1017,881448370804924729788666880045),(1019,2393604140929220610521119093817382),(1020,3481969),(1021,963850593599782998),(1022,89620802142363),(1023,314474553190408538988696821789),(1024,819735405523927094),(1025,1035908187637710950),(1026,1008886589873487968),(1027,314473646274736963220564008998),(1028,657604719426961424),(1031,2072645),(1032,139654620700759),(1035,38388006967746293205008422),(1036,299617157098853693286259228704),(1038,14056927951404959334448),(1039,314473344264642967556124311583),(1044,292173496529775496914872295446),(1045,933442456770242035414397665302),(1051,287221736446438968159098896404),(1052,115457101795695841719476255),(1055,886400735498763035597200941135),(1057,136352395354232),(1058,132506520920200),(1061,631424986754742951079100997794),(1063,5172623587974540030746239060664477),(1065,299617156655956188533887336477),(1066,126035977494082992298827836),(1068,14020088513050675093573),(1072,1117012568181407864),(1082,314473344264642967556929617951),(1083,114859316620751259287593005),(1088,2040037),(1089,711649014467035166),(1095,1153061707843330238),(1100,299616552193046385068060434461),(1102,14020097521898996146268),(1103,1387177408264028189),(1104,1116972981131706488),(1106,37783212016539602115731488),(1109,328066765209693651387457608235826188615712),(1110,11474446838078146068542),(1111,38388007003754196415979542),(1113,38388006967746293205090369),(1115,11363649242107861958661),(1119,257522057164172478927826354196),(1120,140204712927451),(1121,59544208847036598541131836),(1122,16375849107),(1123,5152356030023180206816579912515638),(1124,38387674912839417496821815),(1126,136354877857879),(1128,9076843046387410665607),(1140,77380661380308374385868959),(1145,7748766872050815147554488925798470),(1150,421970740409485156754903997205410333556758),(1152,131951932645510),(1155,3456780220052196516919280683034774613589639172),(1156,4686035998005652791327),(1157,1153061708849963198),(1158,1153060609405649084),(1160,9076622340864584368191),(1161,1324087980348203017),(1167,1080987620258488526),(1172,1085495068646211720),(1173,299617157098853693286393544736),(1179,3210026235790281318431),(1185,132506252222621),(1189,1085491218543353992),(1191,77380661380311127124476073),(1192,9408965508352879984802),(1193,131956831363177),(1195,623995533130310268431912976580),(1196,3407831089093744673652243774111797),(1198,1116972980930379896),(1199,7932955736241568268438),(1207,1121530463808921815),(1215,14905446628856175190060),(1221,1391629878520086536),(1228,108505778314892924187762710),(1233,9076901570639692087446),(1234,15100805265),(1236,1157565304919687264),(1237,287221736446443472858439221268),(1240,14020088505352482988085),(1247,314471832037259129113675030548),(1248,11474167580812160262173),(1249,1139548161054703677),(1253,3383639),(1254,15101075568),(1255,3383607),(1256,14093884498192760234015),(1257,3416445),(1258,14093884498193834369086),(1261,2072724),(1262,11437512784544503603222),(1264,1153060609606557853),(1265,17114521750),(1266,3383679),(1268,314474553190408551085539557407),(1269,14430101654),(1273,38388006967746293205008432),(1275,4464643549974282149956),(1276,1085495067438268552),(1277,108203214782563847118823494),(1278,4686036011203483729982),(1279,1148557009576534204),(1280,9150310206077084893214),(1281,136353804632183),(1283,17181843681),(1285,140754200477928),(1286,140202833617056),(1287,140202833617055),(1288,8195039304452853096163089016373292),(1290,3121461),(1293,77380661420849022000488638),(1295,19275672069133640936976286897315938316),(1296,13577312602188096593959),(1297,11806488226453558583313),(1298,314471831225602389870454898708),(1299,14093884498194169970782),(1300,1999053),(1301,14093884498194169970750),(1302,140202162249863),(1303,14429634695),(1304,1876116),(1305,1000352269977598010409483690016),(1306,8486529217774857560160),(1309,140753663434912),(1310,32039854985043497856811012),(1311,1139548161054310509),(1312,14130714927699797540944),(1314,107598678099293235598630980),(1315,9408965512753745240223),(1316,67128407373934418065678652638176313366),(1318,262470492037476332793191841836),(1319,11843332145867213127700),(1320,968383332164452484),(1321,138553766912117),(1322,1085494518889906311),(1323,17114734817),(1324,3416373),(1325,13758603411),(1327,38388006850631808615448607),(1328,314474553190503135476223541328),(1331,14093884498193834369118),(1332,1153061709319897316),(1333,3383655),(1334,7261894955399589720474234959290400),(1335,16376438989),(1336,140204712927420),(1337,314473344153958015459305963568),(1339,140754200363223),(1340,72846562326919316090921136),(1343,1044962121102794887),(1344,703187724824897537175839735820),(1345,26296534932603932728795168),(1346,2039956),(1348,9408965501208202059959),(1349,11400650854583918886972),(1350,1859789),(1351,3121463),(1352,15369216147),(1354,229),(1355,38385793119740276106379296),(1356,314474553190408538990710325280),(1357,14093884491596093415511),(1360,13171538285660035973180),(1362,14905446628856040955950),(1364,11363716799950899028004),(1365,15385147574505182167100),(1367,137453651615901),(1368,11437512784544503603238),(1369,11437553318590417379366),(1370,5132058769975276998248388126359684),(1371,14020097521899197399100),(1372,136903560536150),(1374,8855400994427634491478),(1376,14429528199),(1377,287221736446443471758726266900),(1378,633898146676441616215547707565),(1380,123159664599136),(1381,309521886338974364513270726688),(1382,37783433354935644281241632),(1384,1148554809277931677),(1386,15033761913),(1387,1441249191900200992),(1389,106115153993840),(1390,2576128491667288936085707345477676),(1391,126458199482470),(1393,140202430685341),(1395,14093884496544566927422),(1397,1720444882952634419),(1398,125358687854692),(1399,2292174748148151892795913272614918),(1400,118210789040275),(1401,15790975927630359339028),(1404,11806425149670295044141),(1408,37781330218939061262123040),(1409,14020088513050473963612),(1411,14020088513050473570349),(1412,1212485),(1414,1441220604597764125),(1415,107598678058758090038738980),(1418,139105000063037),(1419,314470321470415540720478142508),(1423,20771337599841348607198328976205774877),(1425,8855464081656862548032),(1427,2072772),(1431,135254359842963),(1434,126035128867289459990429732),(1436,968383331761438748),(1439,139102919057565),(1440,1396180759832092691),(1442,421967749342159459622661963987299036446724),(1443,11806488200064943972400),(1446,17114521807),(1448,14429905055),(1449,14093884496544365289527),(1450,7674638256169058181253),(1452,2576128490155799620174094440783916),(1453,11437553330685716389941),(1454,11437512784544503578655),(1455,14429708423),(1456,15101190304),(1458,108203214755541696914022447),(1459,14020097521898996146236),(1460,14020088509750529458235),(1461,14020088509750529450013),(1462,9150553421901131186296),(1463,14093884496544902029359),(1465,1108003719122182303),(1466,38388007003775639509983263),(1467,16510673111),(1468,1892567),(1469,1396146124343336982),(1474,107598678076773038438522948),(1475,1720444884563615838),(1476,8486529194685113376822),(1477,140752589136017),(1478,11806488233050628382752),(1480,2072805),(1481,108312969494662),(1482,11806479192865621934111),(1484,9076766447803705073727),(1485,14093884494345342009403),(1486,11437512780695877238815),(1487,72844643581776435227148424),(1488,1013398437381013534),(1489,1148555360108077249),(1490,4219251282054889266484086431613062),(1491,14429905031),(1492,17114521735),(1494,11474446838078146199614),(1495,9150553443342144798840),(1496,15237582613718174720022),(1499,1044962121573073032),(1501,1117025213370474616),(1505,314474553190408538990576066592),(1506,12876304794493026664514),(1508,77380661402830224840515782),(1510,13245293703768039637030),(1517,1008926177124515936),(1518,1724942982874325014),(1519,15503909014),(1520,16510542031),(1522,1044948926292172936),(1524,127557309087877),(1525,38388007003778938715955231),(1527,936857587298787463),(1528,118210789040263),(1529,11806425149670295044143),(1530,8560253110688288637014),(1531,1148554810553671912),(1532,127557308579911),(1536,11437512786193771020319),(1537,7261909810680282510471119617310798),(1538,136352327540800),(1540,11437445232199360462895),(1542,1121513966301528118),(1543,1396151622304055327),(1544,4686022490505305563183),(1547,16711712916),(1548,1153060609606951141),(1550,7708197100478707247403394881036341),(1552,14093884491596093440062),(1553,136903559659574),(1558,14362673249),(1560,140204712665245),(1562,1999077),(1563,9445818463007429894320),(1564,14362673273),(1566,107598678099293235598630948),(1567,15101198529),(1568,15101190337),(1569,2072781),(1570,1998981),(1571,2039941),(1572,1396185707164639263),(1573,1144046262788145329),(1574,8818588628804915822788),(1575,9408911461862038323398),(1576,314474552489265612859512143894),(1577,14429634708),(1578,309519165997544756919495245870),(1579,7010483411371519238279),(1581,123709018071197),(1582,14429905043),(1583,7261830582517546880698291272990726),(1584,1286277),(1586,16980517089),(1587,11437553318590417379350),(1588,139653412757623),(1589,1008892084880941089),(1590,1148545463832297679),(1593,1396180210076278806),(1597,115457101795695841719599151),(1599,124826276857168574034927678),(1600,132505782591621),(1601,262472305979671133941301526556),(1603,129757943210148),(1605,16510541847),(1607,2535600817613557656686692804059165),(1610,945882908765622199109221318703),(1611,15100780689),(1612,16711868566),(1613,140204444647665),(1615,2474746160557239841457292339200020),(1617,11437512784544503603231),(1621,292173496529775496914805170198),(1627,1080994217999245484),(1628,4686036011203080994878),(1629,13960265861),(1630,1396163717401862197),(1633,9335137996365948010660),(1635,111225861386506744799698991),(1636,140204444549313),(1637,13208949690512576405571),(1638,33853833920188962826453008),(1642,11806488200064943783967),(1643,4259615217133407037068699517697311712884391967),(1644,17181712417),(1647,115457101755155196991250463),(1648,1035937327917416615),(1651,14093884494345342009395),(1653,172884213794315999365151217887529065201710),(1654,115457101795695838296924199),(1659,1148554810553598177),(1660,8560325195776425787526),(1661,2576128482599459764189059174686726),(1662,8523220018653901873302),(1663,117660630065216),(1664,126456051982423),(1665,837766848812695697),(1669,419248481433552829839782970026420777222164),(1670,16443433158),(1671,108203214782563847118569523),(1672,9371981942711529709673),(1673,1139544861982810300),(1675,8855464099249048592480),(1676,17181712591),(1677,140752589430941),(1678,9408884439714182652111),(1680,1035953269560516713),(1682,8855464061865653248028),(1684,51177428023221085793878941840464576518),(1685,549917408791691628220373091261464644419604),(1686,7932987261437885997188),(1690,1466516),(1691,16979828883),(1693,9076766447255224893572),(1696,1139548711078707320),(1697,4685909879623765975069),(1703,11806479192865823432752),(1705,269902968640626434001976442908),(1708,2150170653798176453410861072367660),(1713,2040004),(1715,882785800307114081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c425585fb0545 0x45c41186a30d3e 0xc142b7862f148a 0x2fc20f8b0902fa) (w 0x63c4498061133a 0x269c0a384e30256 0x28c44c889b312b6 0x1862bf893b10de)) (q (w 0xe5204ec09d0d59 0x274c34f8607113e 0x257401a878114b2 0x2134476806b00ca) (w 0x26442b7862f013a 0x27649d886f060a 0x267462785970381 0xf4c23a85290c2a))) (q (q (w 0x11cc12e858107b2 0x18421f8461109a 0x21bc182817d013a 0x26cc51889910ade) (w 0xff2030c93b0afe 0x31b443083150b5e 0x267433384750c2a 0x1f5c42a8a450a4e)) (q (w 0x2b3447687810d06 0x31842b7862f064a 0x9740c28473073a 0x116423a409d9276) (w 0x325c426809d017f 0xc0405f409d848a 0x51c49d8061013a 0x15fc4d98a311322)))) (q (q (q (w 0xc2c06383f480c3 0x184422c89730d9e 0xf4c23a86b51246 0x11cc2708695034e) (w 0x91468d886f10c2 0x283c4498d190dd2 0x264431780610dd2 0xdba030ca310afe)) (q (w 0x18437083ad1a32 0x8dc18c409d848a 0x112c48f40bf8d36 0x97411383248257) (w 0x26420d3c301030a 0x8465b38205952a 0x182113c5fb0549 0x2ea452b895d016e))) (q (q (w 0x6c40f8406193c6 0x124c4b942a38612 0x11bc2d188c8854b 0x15ec25483ed168a) (w 0x1a1434f86a1009a 0x21c383404d89de 0x4440ac83070072 0x1cd43a180cb0536)) (q (w 0x1db43b9811514b2 0x31841334039826a 0x32e19a85b8810f 0x18c452c89d3079d) (w 0x1ab42308bf884cf 0x133c07284850a86 0x2de44b94307909a 0x96c4768a4d060e))))) (q (q (q (q (w 0x8ec3d7850b064a 0x99c3c0837b161a 0x158c2fd817d018e 0x256c25886890d0e) (w 0x209c35184af1306 0x181c17f889f0ed2 0x26cc3728a1a860f 0x1e041bd832b060e)) (q (w 0x1a0c0be80c704ce 0x209c35184af1306 0xbfc303889f0ed2 0x18c406589230cd6) (w 0x1b3a183c6851376 0xf421d6c6830dca 0xbc01683df00c2 0x10ec2df80a90406))) (q (q (w 0x118435682930daa 0x2134526841f013a 0xeb44d9832504b6 0x32c491866b060e) (w 0x9541958631026e 0x1e041bd8b0d0476 0x1a0c0be80c704ce 0x12c434486870ac6)) (q (w 0x260c34289bb12b6 0x1da441386a3095e 0xbe30382ff113e 0x96c1a882ad05a9) (w 0xdc436786e51366 0xdec586823b0656 0x5f406382670f02 0xbc34485630d06)))) (q (q (q (w 0x12bc4c186851376 0x227c3b488270d46 0x2642017c2ff0c0e 0x2a541ce89b3148a) (w 0x199c4ce847114ae 0x26ec4c1802f0c22 0x1d9408b86850c62 0x1da441386a3095e)) (q (w 0xbe17f8607113e 0x237c42383a100fd 0x295c4b883250a82 0x125429387810d36) (w 0x1fe5bc895280c3 0x18433486cf0dca 0x2de454a8d1080c3 0x18624a806112ee))) (q (q (w 0x261c54a87051469 0x19d434d837100c2 0xcac4068631005e 0x99c3c0817d06f6) (w 0x1a142fd8683018e 0x1da441386a3095e 0xbe17f8607113e 0x9f456584f71601)) (q (w 0xc04342862f066e 0x314a030c52b1266 0x76443380d9019a 0x1d540308931053e) (w 0xdac68886fd02d6 0xe5452b8a0709c6 0xf1c2c8865107fa 0xf8c5c48d210742)))))) (q (q (q (q (q (w 0x149c4228bb71252 0x316c444406188be 0x16e445780e310ce 0x1382065c629066e) (w 0x32e06589310dfa 0x26441ca8c5d1232 0x21d2183c8b90b0e 0x2b04182888900c2)) (q (w 0xe2c3e1886716be 0x5ac48c80cb08ce 0x161c4c88a5309c6 0xc1c37e89311172) (w 0x265450386f11326 0x18622f8a9514ae 0x21d4455826f0639 0x12ec63083010332))) (q (q (w 0x222424387c3067a 0x1845a88671174e 0x294c4c98931060e 0x31a437886fd02d6) (w 0x2de450384e31322 0x265445c845f0b0e 0xfc2030ca57152a 0x2e92065cc61019a)) (q (w 0x66468183078406 0x138c42583af0b1e 0x19342ac893f14ae 0x107449985270ada) (w 0x9c01683c507ca 0x2f845a88a951976 0x184c21484550ce2 0xe846b1893b1452)))) (q (q (q (w 0x32c42e8c43127a 0xc765d38245114e 0x229c18e8c5d07e1 0xb14478431d974e) (w 0x15bc1628958875b 0xfdc63088671a4a 0xec64e6864b0b8a 0xf064ae8c6110dd)) (q (w 0x184c1d88a8910e5 0xfdc6308c4510e2 0x2a5427f83c1139a 0xec615f82c7174e) (w 0x31143098a890759 0xeb65d389cd07ee 0xecc1e28391133d 0x19d44058a6b090e))) (q (q (w 0x294c4e6864b0a5e 0x19c454a89b91326 0xf061d682bf058e 0x2794533834313a9) (w 0x2524444898913a6 0x15bc2ba880d1016 0xd6c32585590cea 0x121c23383c50b8a)) (q (w 0x135c52989cd07ee 0x2e9c3388b51152a 0xafc23d82ad0f76 0xeb61e083ad0762) (w 0xecc10887df0721 0x210a108c3c5133a 0xb1e62e82c7075a 0xeb64dd83171125))))) (q (q (q (q (w 0x664101822b1749 0x26f452b84e30b1e 0x10740b887550a9a 0x9c0168871078a) (w 0x1f4444a80cb1976 0x2e9c5a88a95119e 0x115462e867117c2 0xe8421482451886)) (q (w 0x163a115c2c7063a 0xb403c8d03060e 0xebc0cc884b004e 0x40427181470512) (w 0x2d4454a8b7914ae 0xb1c3388be1174e 0x914621845518ba 0x28a430983a11ac6))) (q (q (w 0x7dc133880c80f3 0x10746888c690ada 0x1f4c65d802d078a 0xc040618a95132a) (w 0x1bfa080c3a10852 0xf9420e84e10bbe 0x358c6218027005a 0x91416380790742)) (q (w 0x5d443a430788aa 0xc1c1f888831a42 0x28a43138b51152a 0x4041d084290602) (w 0xb1c18e80790456 0x2e9c62e8455048a 0x15a465d85aa8203 0xe8422a8c5d078a)))) (q (q (q (w 0x10742b686088457 0x224c4ae8685005a 0x8ac08089bb1372 0xc746b1842900f2) (w 0x115462183a1048a 0x31741638ba716a2 0x179442586fe80f3 0x138c1f281990152)) (q (w 0x1bfc272410189c2 0x117c230884b0332 0x4bc106809b0202 0x11cc2538027005a) (w 0xea41ff800d0c26 0x2c6238c61188a 0x19c45f08ba716a2 0xb603c8c5d058e))) (q (q (w 0x14ac43a82ab1a75 0x25ba03cc1750c5e 0x31943e8409b8c72 0x1f4c04d895d00f2) (w 0x200c3e5828914ae 0x2a5401687c31106 0xb1c5d3867116a2 0x17141b7402d98ba)) (q (w 0x2de401640798d3a 0x5ac0ec8932805b 0x281c27189a10dfa 0x2674328845f14ae) (w 0x2de448d88bd0b0e 0x102c1cf4101805a 0x1bc60e89b10366 0x304445406f8ade))))))) (q (q (q (q (q (q (w 0x19442ac83491672 0x268437482ce8457 0x1e3c03789330456 0x21dc25b823f0eae) (w 0x1f5c4e989dd056a 0x205440687750ed2 0xd6c4cd856f03ee 0x36413e899f0202)) (q (w 0x121c24584bb06d6 0x2a544c4899700a6 0x22f42c3899d0ca2 0x1be0168b791236) (w 0x31ec27c84d30cf5 0x181c305828315d6 0x1dd43eb89e50566 0x7dc40a880d1016))) (q (q (w 0x2624315835b1336 0xb5a080c3490ca2 0x4044a58a070dfa 0xf1c445848901b2) (w 0xe740928b5f1582 0x19a423884751342 0x267403786110c32 0x2de448d88bd0b0e)) (q (w 0xb40788a950936 0x24cc393899e80df 0x165c0fb82eb13fa 0xf8c21e83490a4e) (w 0x2d7c560804b1116 0x184423a80b71006 0x36465d89891236 0xefc4ce89a118d2)))) (q (q (q (w 0x27ac22583cb17c2 0xb454a83a3169a 0xd6c4a189328203 0x1cfc0fb88690602) (w 0x273c52c880b0d32 0x8ae32889890eda 0x24cc445819109c5 0x19444ee8c670692)) (q (w 0x246c54a822b1916 0x310c4cf8455005a 0x91406183a10852 0x24ca115ca290c22) (w 0x1ba44348523060a 0x295c03f83f90196 0x184411589a11752 0x28a44cf84290186))) (q (q (w 0x246c62183a1048a 0x1e203fc8bd005a 0x2672037c10100de 0x1bc1d08d6300fe) (w 0x1bc514861116ee 0xf1c5f7848c80df 0x138c0c882d480f3 0x91401680b70206)) (q (w 0x184403c84291ac6 0x1e622a83a11452 0x249c4de869910e5 0x1da453589e511e6) (w 0x193433a88151016 0x26ec0b0892280ff 0x4064d389911372 0x1434080835b00fd))))) (q (q (q (q (w 0x184403c848a80ff 0x40c24540799452 0x31140e9800c8203 0x2f8424584d902b6) (w 0x7b400b416180f2 0x35c4f58489002a 0x184430c8c4509b2 0x283c4dd419180f2)) (q (w 0xc2c0d382111276 0x26cc437884d0ade 0xb520f6c9911372 0x17fc05a4211948e) (w 0x8841a786b9120e 0x20ac4ee856105be 0x1dd4326827d0a46 0x202c53588150ed2))) (q (q (w 0x2464399885a816b 0x92405a8925124e 0x156c10886ff06e2 0xd6c33a88130ff2) (w 0x129c08981ed0c9a 0x10fc22f86130c4e 0x6c6238c45001a 0x136427184e509be)) (q (w 0x5841d980d9016e 0x6445f084870916 0x143401680f1152a 0x54c061807900de) (w 0x24aa05ac20b16be 0x14ac2818337060a 0x2574378830d0c56 0x281c045865b0fa6)))) (q (q (q (w 0x20040bd8a570136 0x12943e188090512 0x82c05a8467072a 0x1bc0168a9516be) (w 0x140c1828898816b 0xe542528883061a 0x2b044a582d683db 0x7b2115c6fd078e)) (q (w 0x20044ae862b0a56 0x281c37e86f10456 0x1bc01680610136 0x1861ca8467016a) (w 0x19c3c587b70931 0x7b62cc85291332 0x1c9c4dc83270869 0x134c1a481ed1276))) (q (q (w 0x248c4d989bb1126 0x36423d84d71322 0x7b614483c70912 0x1d44535879500cd) (w 0x19d42ae85711016 0x134c265806793ee 0xb1e2b789f6847f 0xb1c44a42cf937a)) (q (w 0x2faa11fc2cf047e 0x265444489930b32 0x1c9c1248a53047e 0x8fe286835b08f6) (w 0xbac33a8bdd0289 0x24c44c785990692 0x14341ad89951112 0xc1435989b4828b)))))) (q (q (q (q (q (w 0x21b40b6892b05e2 0x132c1a480671272 0x27dc2b6862b09a6 0xcd44e1892a858f) (w 0x21cc49f82cf02da 0x15b431582c7136e 0x166417542c793ee 0xb1c44b887f1122)) (q (w 0x11ec11f814503ee 0x122406c813301e2 0x14341ad8289078e 0x132c3158066828b) (w 0x2464490887d09a6 0x7b41ad8145124e 0x161c5d480530c92 0xe7403081470512))) (q (q (w 0x11642338429072a 0xb40788a9508f6 0x18605a806f0a1a 0x64424580b70205) (w 0xb405a80610526 0x19e029810080c3 0x27ac3fe84a70801 0x19c30c8103072e)) (q (w 0xb41158a06816b 0x139423081988203 0x29ca081c6ff09c2 0x23bc1a4803304aa) (w 0xce167815f112a 0x26544448b751325 0x2492019ca530066 0xd6c01989270112)))) (q (q (q (w 0x57a019c2490a1a 0x26444dd89b90c5e 0xe7421f83d90066 0x1acc0818c3f0492) (w 0x4bc10382e7196e 0x23c62081988067 0x10f42de8203049a 0x129c1b7812b16c2)) (q (w 0x12c02881010066 0x35c05a8a2f008a 0x198c3348c4508e2 0x19c30886190c92) (w 0x1bc286802d152a 0x122a019c06100f2 0x3c1ca80b70322 0xcdc65c8502801f))) (q (q (w 0x22c503830d0de2 0xa2440087d30a56 0x644622895d0f86 0x2a5430886630cd2) (w 0x2d7c030806f005a 0x24aa044c00f0066 0xc345cc852b0556 0x5ec31782a112ba)) (q (w 0x295c04d808b0cb6 0xa2440088090a06 0x129425d8ab50f86 0xb454a845908ce) (w 0x82c5af807900de 0x23e243848b17c2 0x84403f82490dfd 0x1394309862708be))))) (q (q (q (q (w 0x5846238c4509c6 0xecc04780d709be 0x3c0198089090e 0x1bc0168a9500c2) (w 0x10d4187400f8186 0x88444688891122 0x15846248c6705be 0x204c13e85230482)) (q (w 0x1f5c40a87690eea 0x19d44058a6b101a 0xce316850d06b6 0x1acc48782f103c1) (w 0x10d42b6892500d2 0x18648c892113ee 0x26dc1678a3f13ed 0x148c01982f1132a))) (q (q (w 0x20343c487d700c2 0x18b409b8675102a 0x24ea019c50d06b6 0x273c393877f1446) (w 0x21340e38c491372 0x248c4d989bb1126 0x33463080c30066 0x28bc06c8c970c32)) (q (w 0x1844238839d16be 0xe2c32486630cd2 0x2a54016806f001e 0x129c22880128067) (w 0x138c1f181430bb2 0x12c019845f140e 0x1e41e38a2f008a 0xb52019c619001e)))) (q (q (q (w 0x198c01982891286 0x3341c58c61005a 0x117c62d4033801e 0xcc02980670512) (w 0xb40078c61019a 0x117c62d8066801f 0x184c5f08315005a 0x3c03c84750c22)) (q (w 0x11cc1d483150512 0x18440298be10c26 0xce03c800f08ea 0x1f4400c852b0635) (w 0x2a543e1880112ba 0x276c542806f005a 0x14c22c84730752 0xcc00784750c22))) (q (q (w 0x122c05e84a68033 0x184c5f08019002e 0x1e400784750c22 0x19d418c880c801f) (w 0xb63428cd68033 0x1fca019c2491271 0x940fc4045843e 0x274c59a81c316d6)) (q (w 0x1a54365404b8ade 0x9f415a40618cd2 0x1e6c3e484d480cf 0x279438f86bf0942) (w 0x1be09d80e080d3 0x22544ba8b511249 0x21fc5a88cfe80f3 0x3c48a407f857e)))))))) (q (q (q (q (q (q (q (w 0x245a03fc07f0113 0x1fc4b3888716a2 0xd2c1a3849500f2 0x192c63d40798676) (w 0x23e325883880ff 0xdec63382df0621 0xcdc32b87890eea 0x9f417f87f08137)) (q (w 0x1ac43758970816b 0x72445b8231050a 0x1b344bb8b9112d2 0xdcc18080c912ea) (w 0x25b40fd82d1125a 0x25ac00d82551282 0x9f40148967008e 0x2f62ab82c9122a))) (q (q (w 0x38617f82d11259 0x22fc49685290aa1 0xe7418084ef0366 0x28c460b897512d2) (w 0x38443180cd1a6e 0x2f403287fb0192 0x9f4023896b0036 0x25a200dc2c9122a)) (q (w 0x3245a28a3103ae 0x1e142fa828f0186 0x25044b6859915ce 0x1fc406e8a97039a) (w 0x11c4b5865b04fa 0x29643bf89e5139e 0x2f619b837b0f02 0x83460c81c9173d)))) (q (q (q (w 0x14c42c286190406 0x72c05e89710dd6 0x25dc0328187152e 0x34dc3668c610ff6) (w 0x9f401489671162 0xb2448a82d1125a 0x25d2066c5570c72 0x273c4e98713009a)) (q (w 0x73406e80c9019a 0x237c3bf8781039e 0x2a5c3f88ac310c6 0x25b40c3821706f6) (w 0x11c4b586531282 0x25a4319833704fa 0x13631c8c9b12ee 0x25c206ecab91259))) (q (q (w 0x3f44ea40e18b32 0x201c3f2822681fb 0xcdc55985990ee2 0x2c3c06280228203) (w 0x14ac31584fb0ac2 0x117c4b3402389de 0x125c4b34103892e 0x25ca09dc92d139a)) (q (w 0x4ee496813b1572 0xc620a1c6070d3d 0x40a0a2c30b095e 0x3c61c4103892a) (w 0x18b43da415f95aa 0x5ee1b5859082c3 0x310c44d86b5078e 0xdbc1b584868323))))) (q (q (q (q (w 0x14c46218be1091e 0x57c47686631136 0x11e46a188568387 0x23b404988d901a2) (w 0x28c447140d182be 0x23c426380d10862 0x23ac47081930322 0x11c4728531001e)) (q (w 0x23b4331809311b2 0x14c0e1887902be 0x14e0af88ed0cc6 0x14c04f800f11c1) (w 0x482029c15f11da 0x4fc39d829b0166 0x83c28483311536 0x229454c882d0e36))) (q (q (w 0x236c47380bf15e6 0x14c46f809311b2 0x23b402388e50b32 0x27e318885702be) (w 0xe0414d85cb1a1d 0x1e243b482670212 0x17f441a882d105e 0x1a1432c84cd076a)) (q (w 0x227a059c6310b32 0x8a40ff827f0a12 0x18c4063809f0166 0x5f42f088d70586) (w 0x236446d88e710ae 0x14c46f86590126 0x11c47285990d0a 0x9ea04fc15f11da)))) (q (q (q (w 0x172c287833b0772 0x4241bd838116ce 0x20bc3c489d304ce 0x166432c8835105a) (w 0x18c414d827f0c16 0x2b3464b842e817f 0x57c476809311b2 0x2a6c64140d18d0a)) (q (w 0x3442bb8575017e 0x4dc26b88db11ce 0x236402988df0166 0x23b402388e50126) (w 0x209c58340bf82be 0x18c434287690a12 0x34454d8c548323 0x2a6413f882d0676))) (q (q (w 0x2cc05f829b0632 0x23942cc81910c62 0x236402988df008e 0x236c0af88ed0126) (w 0x2a1447640b391ce 0x6142eb40bf82be 0xb0c05f80c30166 0x27c04988d9055a)) (q (w 0x2ce0af88ed02a6 0x27c05982d30a41 0x23b40a980930c72 0x1174476409f82be) (w 0x27c47580b382be 0x8dc1808520813f 0x24c46c8639013e 0x27e34d815f11da)))))) (q (q (q (q (q (w 0x2fe27083230255 0x1b8432f80470166 0x57c476809f11e2 0x34609584e0813f) (w 0x137437681ad0166 0x27e0af88ed013e 0x2ce37681ad01a1 0x23c20c9c15f11da)) (q (w 0x8dc27080bb0dc2 0x11c4728c9708c2 0x2ee477809311b2 0x23c432f86e1017d) (w 0x23bc05d842f14be 0x236402388eb0326 0x23b402988df0126 0x5ac04f887902be))) (q (q (w 0x2ee0af88ed08ba 0x18e41bd83f308e9 0x145441a8789067a 0x2364477805311be) (w 0x5d40af88ed0126 0x139437686e111e2 0x23b404988d90176 0x24e04f887902be)) (q (w 0x24c47080531859 0x24e179835e80a7 0x27e19e826b19a9 0x2aa205dc33b0ad5) (w 0x1e5460140bf8432 0x2e6c35e872b0c06 0x8e4113415f8ca6 0x27720c9c65316de)))) (q (q (q (w 0x15a01fcab1007e 0xb2c0294095812a 0x1bd41d580d0835b 0x1bd454a8a070c7e) (w 0x70e168805281a3 0x2ac20ebc7b10721 0x195c4e789e519da 0xb0402941e1868e)) (q (w 0x7e6162805283db 0x7fe3ac87c50969 0x14a106c629191d 0x31c0b041db83b6) (w 0xa4029421184fa 0x8661648052842f 0x13210fc70f00a5 0x18643578c1905e2))) (q (q (w 0x85c4b386eb0c6a 0x14c38782c9122a 0x154c37586350d02 0x14a026c0dd00a6) (w 0x290435e421785b2 0x17842fa81768443 0x166409b82c9122a 0xbc4023896b12e2)) (q (w 0x334029417786e2 0x1340bb8863043e 0x87c10b897700a6 0x39a066c0dd05e2) (w 0x1e2404d84050036 0x1d4c3cc82990396 0x2a9427785290522 0x25a417f82f305fa))))) (q (q (q (q (w 0xcdc29c8881017a 0x25044b6869b04fa 0x334023896b0b32 0x24b40148967030e) (w 0x85c4bb821f1572 0x3034026897100a6 0x4c4029401b80a6 0x26e29e8052809b)) (q (w 0x14a05ec55500a5 0x181c55540cd83ba 0xdec3f887810bf2 0x29643d684e88263) (w 0x7762ab805282ef 0x8a618584af0d45 0x1d6a115c0bd07c1 0x187c5d142378d0e))) (q (q (w 0x10545ed823f9a3a 0x9944a782350a7a 0x16a43738061116a 0x11c0c4423580a6) (w 0x5ea0c4c23512ce 0x1aba0bdc3c71886 0x10b42d342359a82 0x181c5758b530483)) (q (w 0x1e603c8c7a8493 0x2772126c4090825 0x25aa132c657115a 0xab432d8a03008e) (w 0x61c0ba888684f7 0xa460c38c6a850b 0x224a14cc1871091 0x5f443742a182ea)))) (q (q (q (w 0xb0624a8862857f 0x18a42bc885913ed 0x16440488bda8587 0x1ee59f88b500f6) (w 0x24624b800f130d 0x105a0fdc1fb00a5 0x3c3fd80530052 0xa424b88048053)) (q (w 0x61c061828e858b 0x1f4c453830108ea 0x29dc5fb86f90e1e 0xa2416485531002) (w 0xe5c31c8029100a 0x1f0c3178053058f 0xe5c3fd82c51196 0xb3e2a980528597))) (q (q (w 0xa2416581eb119d 0x1fec1cb82c51196 0xb2e01488050926 0xcdc38786311595) (w 0x228a169c1870d0a 0xd5c0fe42c98592 0xcac32f86df1216 0x15b41698a8311a6)) (q (w 0x20140c386370a0a 0xb4445382ab0052 0xe5c31882c70ff6 0xb2c2a28cc30fa2) (w 0xb24144839b1726 0xa610f8053072e 0xa601482c512b9 0x34ea0fec7d1164e))))))) (q (q (q (q (q (q (w 0x197413d42ab8cd2 0x4ae22f812a84f7 0xa6207ac0ff01e9 0x14a42c440ff830a) (w 0xb162b184ec8533 0x19a163c63f0755 0x195412340678ca2 0xb2631784ea848f)) (q (w 0xd8a165c64d13ed 0x194401f42d18cd2 0xb4e32b8998807f 0x156216bc38f1479) (w 0x192c0b742d98c96 0xb9e328838482df 0x15320efc63303bd 0x8f40c9417182e2))) (q (q (w 0x8f618082668327 0x3252133c64b0e65 0x194c47942eb8d0a 0x5a631f8168860f) (w 0x29220b3c63f02cd 0x192c455430d84fa 0x9a61348052861f 0x14a136c26d00a5)) (q (w 0x153c02943118a6e 0xc762a18052862b 0x14a137c26f00a5 0x984029426384c6) (w 0x1b6036805284c3 0x14a032c06500a5 0x7bc029406b80d6 0x14e0f9805283df)))) (q (q (q (w 0xe1a016c6530059 0x18bc02541f3970e 0xc8e2ae857c8097 0x16a421b83990a35) (w 0xc9e3e9839b0512 0x220c400839916e5 0x2a643698bc31732 0x359c40241fd83fa)) (q (w 0x358a1a5c029001e 0x26c19340298052 0xa420b42898512 0xd32014c34b0ff6) (w 0x199c144432785f6 0xd2e5b78ccc8513 0xabc14182430491 0xa243e942498566))) (q (q (w 0x2d4c16482488513 0x25d2124c685066e 0x168c4fd42af892a 0x9a41318214869b) (w 0x20cc3f38306842b 0xc1e22084c484c7 0x28ca1a7c30109d1 0xc041d64357949e)) (q (w 0x2e9c043435b9372 0x195c159436393b6 0x190c5374373866e 0xd243dd8342870b) (w 0x16640d48a6704e6 0x202c4f2880d13a6 0xd0e342864b0cea 0xa21c3c2fd15f1))))) (q (q (q (q (w 0x16ec21988d117d2 0x19b4041853509e6 0xa0414e4083878a 0x2fc416a438f818a) (w 0x18fc6308a510b26 0xc0443289851a6e 0x22d4339837105fe 0x125c4c0849512ce)) (q (w 0x23f406c848885ab 0x245c33a88150eea 0x164c4c38bf10c96 0x25f431681371862) (w 0x259c4c2863f125e 0x12221cbc497092a 0x18fc4ed8c4509b2 0xe5c24b849512ce))) (q (q (w 0x13d468b8981130a 0x25ea16ac49705aa 0xb742cc839796f2 0x25f44a28b4d130e) (w 0x185406685928733 0xc74336856504f2 0xb742cb859912f6 0x15bc4be89450d6e)) (q (w 0x1ad44c3439b8b8a 0x259c2b783990736 0x25e21ccc497092a 0x125c1cc839b952a) (w 0xe9c32189568733 0x149c2968d1712f6 0x1a6c24b85c50732 0x201405b84728733)))) (q (q (q (w 0x2de1f0806500d6 0x12544b38b791469 0x8aa1d1c497152a 0x2012013c473004e) (w 0x12544b3822b98ba 0x2c5a1d5c497122e 0x126c44f89fb04fe 0x32041d9876914d6)) (q (w 0xf844bd88151016 0x19d42bc857b07ca 0xe8c16c806b16f2 0x18ac4a284290756) (w 0x2e9c05e8a9512f2 0x125424b8967122e 0xd1440243ad8c96 0x34b4245434588ce))) (q (q (w 0xebe33888b50752 0x2c9c4c283ad130d 0x12544b38917075e 0x81c09743ad892e) (w 0x27ec2cb84a712a2 0x9c1f283b31902 0xeac309800900d6 0x19d44058a6b08e2)) (q (w 0xe8c5bc897b0c9a 0x22d448b8ba70902 0x2f454a89790c56 0x125c24a8967026e) (w 0xd1451a831a8013 0x12544b383c7078a 0x2dc246412f892e 0x259c3348009025e)))))) (q (q (q (q (q (w 0x125c05e8a95092a 0xc2c1d185228013 0xf840328345018e 0x2a5400483ad025e) (w 0x2d12004c497017a 0x25f44a280690682 0x2d042368b5880d3 0x3124161834d00d2)) (q (w 0x1a1460887ed0f3a 0x125c4be8945092a 0x1b6401181b313a6 0x1dd413e880b14d6) (w 0x1f5c40a876909de 0x19443158675101a 0x2f6c06582448047 0x2d3445a8ae3145a))) (q (q (w 0x22d452886b480d3 0x125c24a896718c2 0x187435a40b794b6 0x2dc5ed412f98c2) (w 0x12544b38b4d025e 0xcd44d540b7916a 0x2f6c2c88be4840f 0xe944ee832b109e)) (q (w 0x1b43af82ab139e 0x3fc2748a2d01ee 0x22d40b5810f050a 0x87c18080d90cbe) (w 0x1b344c281c3125e 0x86448b865b03ba 0x2dc4c1804712f6 0xcd403488868557)))) (q (q (q (w 0x36436f82ab0fe2 0x26140e1892f0602 0x25ec32d81dd0d9a 0x86448b827d008e) (w 0x29dc05b8983043e 0x278c05b898303ba 0xaae10b84da80d3 0x2d1439d811d01dd)) (q (w 0xccc4bf87670366 0x7c43b682e30d0e 0x9f40528329069e 0xa8c180823d126e) (w 0x332410c892f122e 0x25f44a2856f03ba 0x326c4c0804712f6 0x25e2077c6310c72))) (q (q (w 0x30c06980ef186a 0x4764c18639026e 0xdec002897f122d 0x314064810f0432) (w 0x87c07782a30602 0x4dc4be8945006e 0xe7452287dd0f12 0x25ec664892f08ee)) (q (w 0x326c4c0856f008e 0x28c44bc862f0c72 0x259c4c182ab023a 0x26042c980b700d2) (w 0x2dc4c186391936 0x1a605b898303ba 0x2614497863f13fd 0x2de178830b05fe))))) (q (q (q (q (w 0x9e200cc62d0031 0x7a2077c3c9019a 0x13645ef411d8622 0x345c4bd8a31023a) (w 0xd620f4c5c50a5a 0x245a155c31d078a 0x7a429182c383f2 0x21940f4c0c7016e)) (q (w 0x12ea171c1c31306 0x22d4188c6b5078e 0xc6c171892e8637 0xd74173888685c7) (w 0x1b3c4c289170656 0x1a541e3836b0f56 0x2f41198bdb0d6a 0xc6c17189811352))) (q (q (w 0x260c3348865116a 0xb8e5a6892f0386 0x1fa43b484e90755 0x17bc4c2859713f6) (w 0xecc1ea83d7164e 0x25e405e806500d6 0x2dc063864d152a 0xf541a2806910ca)) (q (w 0x2a544bd8a350d6a 0x26044d4818904da 0x2de0e1898300ca 0xd120c4c3d50d69) (w 0x19405b818903d2 0x21940e1898305c6 0xd5a05bc92f00d2 0x864318891704fa)))) (q (q (q (w 0xd543d28981130a 0x18e40ee84991936 0x5f423d897d0ce6 0x219405b82ff018e) (w 0xe8c4c1418980d2 0xebc00441e98312 0x25ea004c06910ca 0x1b40fb82ab0c9a)) (q (w 0x69c11e8849101a 0xe6c31688b50ade 0x148c48b80091302 0x2dc17f80c703d2) (w 0x6244c1806910ca 0x2de62284d88013 0x261431f89e313b6 0x2618d80690012))) (q (q (w 0x287c09e84ab0241 0x17c000801f003a 0xad40888035039e 0x273c39a871b0f02) (w 0x1d9c52c87250e76 0xd3c19683570ebe 0x24dc54180eb04fa 0x24bc10c817d122e)) (q (w 0xc2c31881dd1992 0x11c4bd865912fa 0x31c31c8c9b1302 0x7c10b8984803f) (w 0x12544c1821f12ce 0x1a4432800912ce 0x122407b88048013 0x6b4497401f96be))))))))) (q (q (q (q (q (q (q (q (w 0x27946738b5c806b 0xd2440a880b0eea 0x17d45d68c7280d3 0xd2407180690cea) (w 0x7c261847480d3 0x119c22c88b516be 0x259c3298069110e 0x244c38599092a)) (q (w 0xebc1a240698a5a 0x31841d688648243 0x2e9c156822b0012 0x154456d8982827b) (w 0xecc01141898b8a 0xe8422b898507ba 0x261c05e89791886 0x221a0f4ca950012))) (q (q (w 0x7dc00f881506d2 0x85e00489870c96 0x2f6c2c8844d17d2 0x7a405e8979116a) (w 0x2a5451a8189122e 0x15444c18b7912f6 0x7a601a892f0b8a 0x15b417887611709)) (q (w 0x1a441ce86ab0d5e 0x18cc31f8777164e 0x85c1d480268457 0x8ac4c280230766) (w 0x28d40c4891703d2 0x25e44c18b7912f6 0x261c2e28a950aa2 0x8e01a892f0012)))) (q (q (q (w 0x3043b4854910c9 0xd0c33a8887102a 0x18b423d89450a5a 0x9e1cb89810c96) (w 0x25e468b856f05b1 0x3e41cc808310ca 0x244c38bdf078a 0x106444340839302)) (q (w 0x20c4bd852d0686 0x251401389170ce2 0x260423d8009130e 0x5ec16a40278c5a) (w 0x9f42918769053a 0xebc0fb8917102a 0x2c9c1d389791a2e 0x192c0138985034a))) (q (q (w 0x244c388b50c5a 0x6260e189828107 0x8c01a892f0106 0x259c24a81888047) (w 0x27e2011c92f0046 0xd645a8bdb0b22 0x1dd44e989e50491 0x20e40a880d1016)) (q (w 0x6261bf8c7f0efd 0xe743488a3f0595 0xbc405e8b27006a 0x25e451a862b1256) (w 0xcdc0348981152a 0x116400489870c96 0x259c62180230522 0x143410f8983092a))))) (q (q (q (q (w 0x1a65d38120806b 0x1a448b8035072d 0x87c4c1849512ce 0x28d40778028806b) (w 0x165c2938a95072a 0x18a418285e11256 0xa4401a89850d0a 0xcdc233864b10ca)) (q (w 0x12544b38069122e 0x244c3821f1306 0x326201ac38b0046 0xcdc32b87f101b2) (w 0x9f40118009130e 0x1e9424c4121806a 0x7ac4c08539154a 0x25f40908301130a))) (q (q (w 0x8c004898708f6 0x11c4bd803504fa 0x1ec4bc41219306 0x79c080824f0a52) (w 0x8c00489870396 0x57a080c97b055a 0x25e429483830b3a 0x7ec13085bd00f6)) (q (w 0x2d7c1ba81af0202 0x17d4301829b053a 0x16641c38ae71842 0xd3c4c281eb1302) (w 0x1f943fc877f106a 0x1dc44e7877514b2 0xa444ee81dd0eda 0x434087828501fe)))) (q (q (q (w 0x260c023897b0242 0xcdc32b847b12fa 0x9f40118009130e 0x164400f407b806a) (w 0x261459f8c4318c2 0x4341428291115e 0x8c0048987116a 0x28d200fc07b006a)) (q (w 0x273c4058675152a 0x5ec24480d913ba 0xcdc32b88b516f2 0x18b40118009130e) (w 0x24aa06cc07b006a 0x3644c283010746 0xcdc03d862d003e 0xd400489870cae))) (q (q (w 0x4f4013401f8046 0x9e00f8917006a 0x9c4c1801f0a3d 0xebc5934027930a) (w 0x260a00fc01f122e 0x7c013407b8432 0x259c24a807a803f 0x260a03dc01f004f)) (q (w 0x7c4b384951102 0x2a411781c881b3 0x9bc027805503f6 0x13e003846300c6) (w 0x1bac1bd82f11219 0x19540ec89850a62 0x1dfc07583370c72 0xbbc4c08b5b139e)))))) (q (q (q (q (q (w 0x1ec48b80d912f2 0x25ec00489870046 0x259c24a8983008e 0x201202ac035003e) (w 0x13c4c28b551a6e 0xa441a7846304de 0x1540b5810f01fe 0x25e417781dd1302)) (q (w 0x2d6c3b68a5901b2 0x11c4bd807b122e 0x7c4b384951306 0x8c01a8009130e) (w 0xd645a8586803f 0x13e23383951009 0xcdc147810b0fe1 0x34dc4c2405584fa))) (q (q (w 0x15418082ff10ca 0xac402806d01fe 0x244c3864b003e 0x260c027862d0046) (w 0x2c9c4c2402b806a 0x3fa031c0230602 0xac031805500da 0x192c00f804f0c5a)) (q (w 0x244c380351306 0x7bc4af402b8046 0x2f7c51a892b0656 0x201407f80f9051a) (w 0xebc031806b00da 0x245c034862d152a 0x192c00f80230056 0x244c380351306)))) (q (q (q (w 0x7a015c01f00ca 0x76410f403580da 0x3fc24a80eb1306 0xd401589670caa) (w 0x13e0118009130e 0x34dc43280b5043d 0x3ac032806b100a 0x261424a898301fe)) (q (w 0x7c0118337009e 0x261c01589670caa 0x9a004c0350012 0x2600489170056) (w 0xd7a00fc5990321 0xba46ac402785f2 0x2c5c35e89fb144e 0xd6342865309de))) (q (q (w 0x18c42bd81b109f5 0xc242bd8aa1009f 0x68453440638c62 0x794447836e80d3) (w 0x4c006802880f7 0x35c69a400d802e 0x2d941a84013851a 0x246a00bc0270536)) (q (w 0x32054c64d0ca2 0xd74168890b09fa 0x2d633486e70726 0x32027c04f1689) (w 0x16a43738061047e 0x33606681fa80c3 0x366032806b0511 0x18207cc6671791))))) (q (q (q (q (w 0x1b9c2d4809b0a2e 0x854562406184da 0x199c34b88e901f2 0x1b943f5809b0b52) (w 0x3e617c8b688137 0x51c334817b090d 0x40633482e481ff 0x5400580110051)) (q (w 0x4624b802a8017 0x2c1884015801e 0x294452d85908057 0x4860058c61025e) (w 0x1a209ec0e700cd 0x1362034c00b0dba 0x9dc03583db0196 0xf145ef83e107ba))) (q (q (w 0x32e18e800b0742 0x1eea0a3c1b7071d 0x6462b1855f16a6 0x3ca0d0c27f106d) (w 0x2c08040418082 0x344c2f1823481e7 0xbc40dbcbbb089a 0x248c319828f07c6)) (q (w 0x231406188a114a2 0x318405e83631322 0x3cc4dd8a9513b6 0x61c0e4c63f0016) (w 0x79e07f89ba83cb 0x4cc0b341e983ca 0x1c0c4d98a950b26 0x7940f486b702cf)))) (q (q (q (w 0x161c31f84d706e2 0x5ec5d741e58016 0x350c449817b988a 0x2c43780f31376) (w 0x38c2f98caa83d3 0x31c17f827d040e 0x79e0f481e683d7 0xb1c0f7c591175d)) (q (w 0x224c6228a951886 0x79c35b8d430e06 0x21bc26b837103d2 0x8120f3c00b0c7e) (w 0x79a0f4c99d0a52 0x2cbc06b41e783ca 0x198c5428c4701af 0x20a20f2c1e503ce))) (q (q (w 0x91443041e781c6 0x2ea45a6812f010e 0x85e4dd82158016 0x7944dc84af10de) (w 0x8be1a982b88457 0x76411780c90979 0xc0419b8657051e 0xa2117c1870c62)) (q (w 0x248c5d3823f8d76 0x5e44498c61045e 0x12b44ad89a70456 0x7944dc84af10de) (w 0x796005858682f3 0xcb412d80210cf1 0xe046048aa9069e 0x1e243ba87690572))))))) (q (q (q (q (q (q (w 0x8613e86310602 0x8ae13e865b03cd 0xdea0bcc1e502f1 0x3c4c1424984d6) (w 0xd6a0bcc1e502f2 0x11d2127c9b90c62 0x166411040b7816e 0x279401a42218ca6)) (q (w 0x7d440e403594d6 0x35a0fac577160e 0x19c431f89db188a 0x276c099808681af) (w 0x4ce0bc893b13c2 0x11da130c3631245 0x84e48080290426 0x84c0038c4303dd))) (q (q (w 0x18fc0c58b3f029e 0x342a0f7c00b063e 0x9942d08a590d1a 0x38c1a482cd0eda) (w 0x30c491827d1892 0x224c26389db06c6 0x1a6c4d3893b03de 0x4cc37989b3026e)) (q (w 0x264431981791306 0x18fc0bd4133952a 0x4e414d417b8016 0xd243b6813514b2) (w 0x9f432b8c4901c6 0x35c4914135818e 0x224c263813501af 0x4cc437817f02f6)))) (q (q (q (w 0x260c54a89910c66 0x3cc034413383ca 0x5e449d81331376 0xc4c0b1413383ca) (w 0x248a091c123029e 0x3dc091413583f2 0x122207bc00b0316 0x2c63080f714a2)) (q (w 0x248a07bcc6116da 0x3dc44989090ef6 0x21bc0bc893b18c2 0x4cc4c189b9095e) (w 0x854437412383ca 0x260c09989b9095e 0x48e0f281231376 0x48a099c4d31499))) (q (q (w 0x2dc5ef4123801e 0x15bc10241398c7e 0x58e3b488270452 0x9f409c89b9113e) (w 0x4d443789831366 0xb340bd88928273 0x1a44dd41798b32 0x35c4ce89b302f2)) (q (w 0x13a2034c1391306 0x35e18580c702c6 0x1a44dc89b3026a 0x1902034c86f1306) (w 0x1d3a09cc65b0b3a 0x1e3444983070232 0x248c207839f0902 0x13a4540813f086a))))) (q (q (q (q (w 0x1da43a087d90f9e 0x6cc4138821104a 0x15bc05689bb0452 0x267454a899108a6) (w 0x256c4d3812308f6 0x2b618580c702fe 0x26ec4d981791339 0xb3208cc9831862)) (q (w 0x224c02882790b2e 0x2f7c18e83c50b26 0x18fc4d9811902f6 0x9844c18c311376) (w 0x114c4c8405180d2 0x269c091847b152a 0x2de44ce89b312b6 0x1464c180511372))) (q (q (w 0x1a43348121090d 0xe2028c0511376 0x5fc62484c70692 0x38c319827d018e) (w 0xe408089ba8073 0x256c4d3817b1126 0xe60058a951322 0x745a280730e0d)) (q (w 0x73c19f81150222 0x4fc0a080e3039a 0x1c6c4498b9d1946 0x1d9c05a89cf0e6a) (w 0x14cc44f89bb0ebe 0x2f401c89b90616 0x269c091827d0cb6 0x31c0bf826d12b6)))) (q (q (q (w 0x267409a800b10de 0xe200ec98300a2 0x260c0fc89230cae 0x7403089bb10de) (w 0x13a409a403980a2 0xc2c2f588270ed2 0x1844dd80391372 0x260c43780c7003a)) (q (w 0x16cc2c2401d80a2 0x2c31f80bd046a 0x7418f83710de6 0x13a201cc05104da) (w 0x1d4a028c6311516 0x72030c2f90612 0x242410b406981ee 0x744c180691126))) (q (q (w 0x7609a80391372 0xe607f863f02cd 0x3401080cb1339 0x26c45a6812f104e) (w 0xc045e1856f1376 0x264431980391372 0x256c4d38123152a 0x7449d89b3030e)) (q (w 0x2f0a034c00b1306 0x248a039c3010c62 0x350c147889316a2 0x26443198187016b) (w 0x32e06382ff152a 0xf141558af101b1 0x26e406b80ad1246 0x26cc06589bb01fe)))))) (q (q (q (q (q (w 0x48468640ad8016 0x66c1ce89bb08ee 0x1ab4155899d0346 0x24044138789064a) (w 0xc042b78ba71362 0xe403489b91246 0x11ec4d980ad10de 0x7449d89a70246)) (q (w 0x260c54a89910c66 0x2d44dd40398016 0x2a544c88633030e 0x7449d82ff1306) (w 0x36c1a84069818e 0x28c038811101ce 0x1d4c394875d04be 0x50411d82e1043a))) (q (q (w 0x1cc438d8b0d027e 0x10e40a28af30f02 0x1a435b80f31372 0x269c09182ff018e) (w 0x7449d818712b6 0x1a601c85c51306 0x19c45d386bb03f9 0x2f0c36989231126)) (q (w 0x26ec0e489b90602 0x1a44378c61042a 0x24ec0c381230072 0x2a544c88633003a) (w 0x262c274401d9306 0x16b201cc30b018e 0x2c27340698016 0x28e005828a80e3)))) (q (q (q (w 0xe32056c00b04a1 0x2c09240b58016 0x35e0058a508197 0x26a06cc00b0555) (w 0x38c01c400b8016 0x794007801c8137 0xe740368360803b 0x227c50a822881b7)) (q (w 0x246c5a8888a81e7 0x227c50a8b6681ef 0x102c1b640ff8616 0x40625c86a70822) (w 0x25cc4dc80d10375 0xa9208ac93b003a 0x7d45264119803a 0x1de44138769004e))) (q (q (w 0x8e44f941218c62 0x31c1858121102e 0x15bc2cc86851906 0x101c1b641218a52) (w 0x256c09041238816 0x14a42778123134e 0x18c44dd85990ade 0xed426681d68243)) (q (w 0x183c3ce41258d0a 0x2a6c0ab882d0fae 0x49409084c9093e 0x2a544c8856f09de) (w 0x18c400e89731022 0x4d2090c9bb0d0a 0x26442b78685014e 0x187c1e48564824b))))) (q (q (q (q (w 0x20455780870c32 0x325c449812b0896 0x6544dd84d109c6 0x315c043412f98c2) (w 0x325c040812702ca 0x224c1958b6110c2 0x25cc075846b04ca 0x31840ca8685003a)) (q (w 0x100c09781350103 0x25cc4d3895b1906 0xc744c189bb003a 0x1dbc515412790de) (w 0x21dc0ff413f997a 0xd1c1a0876913a6 0x289c1328835105a 0x49c1f3859f099a))) (q (q (w 0x4940fc892301d6 0x20444d38a951322 0x26ec342801d12e6 0x24ec08c8121133a) (w 0x21a093c9b3022a 0x2041d082450092 0x4ac43781f91246 0x49c24d84ab0992)) (q (w 0x260c090899d063a 0x24ec00e89730232 0x4864d989bb022a 0x48a093cbc50965) (w 0x12fc09341238822 0x31c6954145893a 0x1d6c093818305fe 0x40631981230202)))) (q (q (q (w 0x112403787930f4d 0x28840dc8379030a 0x1c8419d825914da 0x4243fc827f06fa) (w 0x20c41dc87890f3a 0x75c41a882d105e 0x404345849f1536 0x48c0ef81450302)) (q (w 0x1be2cc863309de 0x284424987a90965 0x75c3f2868d1062 0xfac1da8299099a) (w 0x13bc0ef812300de 0x166454a89910c66 0x26e403b899d03d2 0x25cc40889a712b6))) (q (q (w 0x260a037c9bb003a 0x2134080c49308ca 0x2d9c4138789064a 0x1fbc4498a951322) (w 0x744b989bb0602 0x1bc1b8869b0dfe 0x224a037c9b30242 0x12fc26889830416)) (q (w 0x138c59f812a8243 0x13444c18893031a 0x111c0e04123897e 0x1b0a093c18504ba) (w 0x61412e87f719f6 0x5162cc81df09de 0xcf40e28aef0e79 0x11840d588930542)))))))) (q (q (q (q (w 0x6220abc145109a 0x213415f820f04ba 0x133409081230eb6 0x2a544c889a712b6) (w 0x29ac14c8a4c8243 0xd9c3bf833b0662 0xe420b1c185064a 0x96408481d10772)) (q (w 0x308439e8763105e 0x1d343d3820f0892 0x16643cf87510eb6 0x1214085829a82cb) (w 0x1c5430386050ed2 0xa6413181d70fd2 0x4840b18165076a 0x7a440889a712b6))) (q (q (w 0x124c2cc81df0c66 0x2a544c889bb05de 0x744b98077133a 0x224c3de8cde8217) (w 0x49c42684610356 0x26742cc810b0ae2 0x2a544c889bb00ee 0x744b984930012)) (q (w 0x2c5420f8d408217 0x5141b2856d0eb6 0x20444d3895b030a 0x48c1798a951322) (w 0x25cc4dd82ff10de 0x6ac4494121803a 0x59423083b50862 0x269c4ad8121109a)))) (q (q (q (w 0x166454a899103be 0x26ec17f886f0246 0x48601b801d12e6 0xdc090857102ad) (w 0xbfc43781230b26 0xbbc004810b05e6 0x2a544c881df0926 0x7a431f8811134e)) (q (w 0x26e403b899d0b32 0x26ec4d9801d12e6 0xcec5f9410b822a 0x203c58741218e42) (w 0xee413f8121052a 0x77c0eb837d0f3a 0x2a544c8863309de 0x20bc3c487d70212))) (q (w 0x2a6c0c08835105a 0x42c34584c908d2 0x26740f48599022a 0x26cc4d389b900ee) (w 0x744b988111376 0x213 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1823994134176776196),(4,1835104),(5,1148550411634614431),(6,14631420108),(7,1843415),(8,15034146937),(9,824257148569550901),(10,1761401),(11,17979507498949613407633930475747438593840172308093243136131092),(12,309521584181288437595578474516),(13,139104932773974),(14,14429388853),(15,420610109544294033325885302574594197520437),(16,589389830986674317663465021281771559755808),(17,15033172032),(19,11363757363134139375636),(20,9798992004),(21,17114521652),(22,63473212974265539158703144723340951583),(23,74958013056127568376668189),(24,896314743211597958),(25,16107044928),(26,4605276767710307142546524546651228236683886636),(28,37780961243513644143263752),(31,11437526295343385714695),(32,487330542497219261398660118514996592435218),(33,32039153918684608174850087),(34,107598678058756990325628973),(35,2040039),(36,127557309071495),(37,567611759503734256304188192348828246310941),(38,139104396026081),(39,17879086130397728914892760066733145400447713238592423639269380),(40,37783433282875301598502932),(41,1351817),(42,314472437570102613450466697248),(48,14610384314609596538926),(49,37783433336941040000999469),(50,1122439),(51,11437526291494960676886),(52,596757225156310956348273844374),(53,1122437),(54,1187977),(55,9372063014101489262645),(56,140204712976609),(57,38388006873149807222235168),(59,139103723774005),(60,7748194942846118547145597597253679),(61,9445881515601169055934),(62,17181712602),(63,115457101795697490987040815),(64,337597496661041857969722409302082535743541),(65,62642445476904501538289544504690532374),(67,1116979029250982008),(68,123707272642614),(69,132506252222623),(71,115457101795697490986917919),(72,139652406165625),(73,11363716802699946532884),(74,62569216823395208158838919),(75,10330604571072852557832),(76,38388006967725399397015572),(77,37780961243513644277538824),(78,1148549861475516536),(79,314473646569839811512787795999),(81,1148557009576845537),(82,37783433354932895636430868),(83,4612235516959246426141),(84,126456051998839),(86,1153061709319946484),(88,38388006967746290789048373),(89,139104932987105),(90,1148550411634614465),(91,134150888808501),(92,57730487923069800329682964),(93,14093884491595489222703),(94,1974505),(95,93091568025197764837515309),(96,131955825041565),(101,1126034061959274630),(102,8560329678483184746631),(103,10000425012),(104,16980385985),(105,10537312308),(106,10000310324),(107,118210855846020),(108,127008022913160),(109,127558449504325),(110,136903559659584),(112,8855400995527280353366),(115,1787965339640979460),(118,129660504112334830194294803),(119,130857454854279),(120,1491011),(121,4612172460517015044125),(122,824246153117728854),(123,1035946118640746526),(124,14020088509750529450037),(126,38388006967746293205024828),(127,38388006967745190472073245),(128,9445849945867784486999),(129,132505514156153),(130,963857191810539654),(131,117659959279767),(132,9372063014101757919285),(138,1116960885362393141),(139,3481957),(140,136347495702581),(142,15504023685),(146,5030602140698885230960783927975965),(148,1441221704109490207),(149,15101280465),(150,1441187618913443871),(151,345768095727895590149245924223490632441943),(152,2535593386949125638319018499899414),(153,21103644603739337658778825546034151455),(154,136352394838070),(156,3991987216445864941503620972782266136431878188),(157,117655261069376),(158,983018087408021405684189151236),(159,314474553264276592173469065269),(161,14020088509751603200051),(163,762659320064721131470978179076),(164,32040297616812779986280454),(165,1148550411634614448),(167,846764701547470995),(168,131956429471856),(175,4259929638372505564529667108835480893705797676),(176,93091752515155400356765716),(180,140754468946160),(183,38388007003782237519675452),(184,38387859353240412939870237),(185,105563720646689),(187,15385683504506348167221),(200,1720444883825246273),(201,115465624213968196416708655),(206,419247152002633912475140212974032112369668),(207,224307217989731),(208,35061247124809444355211284),(210,2072597),(211,309520072839564478126647050257),(212,4686036011203685048382),(213,123709018071185),(214,1581108),(218,1315079681447600132),(219,76473708774696669494607992),(222,41376785307142203759526511094528778338),(223,68009751991578509574258824),(224,279807698323392388059114111008),(225,2040001),(227,38388006967746290117943327),(233,16443465882),(234,111225344864159680141066285),(236,314474553264073912597447180310),(237,15503646887),(238,2040041),(240,15237582629110666403887),(241,1044962122311065735),(243,35665710025607360463241247),(244,1117019159479066729),(245,2398324456700952961053),(246,1499188),(248,37783101291044111051563044),(249,4259615217133325848005234090235629674239983646),(251,1693419988264484965),(252,1581239),(253,1044931881714614408),(256,1806001728584532012),(258,16643981412),(259,287221736372633977464543240212),(260,38387859407305049750503455),(261,15100797073),(262,309521584181288422752305537053),(263,14905541226988472623148),(264,11363739320697814949917),(268,2039991),(271,2039860),(272,314473646385435442613838282814),(273,11363685274753373151252),(274,2576153250165031468994611160285204),(275,13208422760010325221414),(277,31132238202052501259419679),(278,314468810017930061362114166815),(279,2576175536713696719357858403508277),(281,132506722082952),(282,77380587624864426046750840),(283,122408351476000664844861506),(286,15385147566805177770004),(287,824246153520398468),(288,33854018585813373099032620),(290,1679508),(291,14093884498192559169583),(292,314473646569839811512922243104),(293,37783396461468940560269372),(294,172883881487317051625025712916627483803678),(295,5152356036066554647059088728825876),(297,35062058781549237465686049),(299,314470018906806646047871598609),(307,7646782895130054720405976321114141),(308,16174686381),(310,16174817457),(311,16174686353),(312,262460819450183652363227676676),(313,933444573054567718107344601165),(314,279808000370424893023302664236),(316,1071984270166769830),(317,14362271799),(323,172884214037719771400932070998304895778876),(327,314471831225602389870454767636),(329,85771907293237),(331,1387141674136010772),(335,4686035980413466746909),(336,1116979577060073505),(337,4612194981816908029997),(339,12684795956),(340,11074183220),(343,138552827412601),(344,13208440776058102145091),(347,2810177),(349,767611684758568444479169282054),(351,1116978477548445729),(352,117658214146076),(353,123158255108150),(354,1711473419906539573),(356,14020088513049668362285),(359,16712081641),(361,13245334262553636167702),(363,3911115110478942609412),(364,38388007003777839204311069),(365,7896071240446439505981),(366,2576175541247758991868556340953154),(367,11437512783995016241174),(371,37783396254276416444817437),(372,108203214755541699262930991),(373,945882908765635709908103430191),(374,14093884498192558989367),(381,940927521831035346569444827156),(390,67128407373934418065678654287443755030),(391,40047212550011432054132979680590397472),(394,1908965),(395,314471832295536066892524675092),(396,15385147558008749203476),(398,1908967),(400,1148557008503054388),(401,34894767858756870447681648983888226573354873077804),(402,1441214007528095761),(403,284377893881886573043762910845767015357435314295783444),(404,35062058781549237465686036),(421,63473212966842433723160133025906655248),(441,11437553318590417354774),(443,7646760605861822893731833157378080),(449,13577312602189103489072),(450,1876173),(452,299617157098894247123717963793),(453,1286196),(458,1204276),(463,178125984538628),(477,1468220762757849094),(478,1468229558850871302),(486,1875989),(502,15053020595190753755202),(503,126035128867289459990233148),(509,132506654990502),(514,11806488200064608370720),(518,279805884750276584673319968799),(525,10551960984264655495182),(529,37783285587324972227100694),(530,108203214755541699263078479),(536,314470925933374897526839713823),(538,13134644792563942072388),(546,11807303351597028188189),(551,1044962121035686024),(556,2007092),(557,9408979024651467292724),(563,1089588),(565,4686035996356385349663),(577,1117019159478968419),(584,1441187619047702557),(593,124826092304153396034289690),(603,1711436585125765173),(608,16979828788),(621,138555176222816),(632,77078319244940828349309135),(640,4686036004053637832735),(643,1062977070777794724),(652,38388006967746293205024816),(657,4464580473187998277652),(658,14020088509751603241019),(668,314470925933212746498435309600),(671,34896808379662800849669149034555489482536300724228),(672,76170222760986037715804246),(675,1720444884026351671),(676,11363757365882650009629),(688,11363739315200122454036),(691,11363649248705133256724),(714,1135037413527748780),(717,963856087936049173),(718,108203030288100962167349295),(736,1144046262788145326),(744,4686035992508765741087),(752,38387896273750158593155101),(760,37782916774043986040168465),(763,1387154319325175837),(766,14093884496544566927454),(774,126035128889807458127020068),(781,114861087508177387602190381),(784,1130507972356915350),(807,126458199482487),(827,108505778346419773397311553),(830,9408695262138332397718),(831,14020088513050138124341),(841,17181712589),(852,73753035326197800407015537),(854,136348636741648),(864,1720444884026638398),(865,38387453479834795660148768),(873,314474553190408538990575878175),(876,886458763716739102561779728391),(900,1396185707164516383),(901,1787965337157812228),(904,3318039),(905,1842008532686258180),(908,1148557009308385505),(909,3514653),(910,11843318661460032880688),(913,3252489),(916,1751958533056086060),(917,1769972931565568044),(922,3514649),(923,3547417),(925,3318043),(927,11363739317949035880468),(930,3547423),(932,3252517),(934,3252519),(937,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(948,3547445),(954,3547447),(958,115457101809206640601972815),(964,3547457),(967,3318085),(968,2535563673064669834444415701450756),(971,3252551),(972,3318087),(973,1787978535861379090),(974,126035018231867610875183154),(975,14610298737421724516418),(976,130568490055422470280331314),(977,37783433390982034291671069),(988,37783433336941040001228877),(989,7181353014),(998,314474552489432272435614580767),(1003,3416421),(1004,3449189),(1005,4686036011203080978492),(1013,1148550411634614491),(1014,113945944534689999508381741),(1020,3481969),(1023,314474553190408538988696821789),(1027,314473646274736963220564008998),(1032,139654620700759),(1035,38388006967746293205008422),(1036,299617157098853693286259228704),(1039,314473344264642967556124311583),(1055,886400735498763035597200941135),(1065,299617156655956188533887336477),(1068,14020088513050675093573),(1082,314473344264642967556929617951),(1088,2040037),(1102,14020097521898996146268),(1103,1387177408264028189),(1104,1116972981131706488),(1113,38388006967746293205090369),(1115,11363649242107861958661),(1120,140204712927451),(1121,59544208847036598541131836),(1123,5152356030023180206816579912515638),(1126,136354877857879),(1160,9076622340864584368191),(1161,1324087980348203017),(1172,1085495068646211720),(1173,299617157098853693286393544736),(1179,3210026235790281318431),(1185,132506252222621),(1198,1116972980930379896),(1215,14905446628856175190060),(1233,9076901570639692087446),(1234,15100805265),(1240,14020088505352482988085),(1247,314471832037259129113675030548),(1248,11474167580812160262173),(1253,3383639),(1254,15101075568),(1255,3383607),(1256,14093884498192760234015),(1257,3416445),(1261,2072724),(1266,3383679),(1268,314474553190408551085539557407),(1278,4686036011203483729982),(1280,9150310206077084893214),(1281,136353804632183),(1283,17181843681),(1285,140754200477928),(1286,140202833617056),(1287,140202833617055),(1297,11806488226453558583313),(1298,314471831225602389870454898708),(1299,14093884498194169970782),(1301,14093884498194169970750),(1304,1876116),(1309,140753663434912),(1318,262470492037476332793191841836),(1322,1085494518889906311),(1323,17114734817),(1324,3416373),(1325,13758603411),(1328,314474553190503135476223541328),(1331,14093884498193834369118),(1333,3383655),(1334,7261894955399589720474234959290400),(1336,140204712927420),(1340,72846562326919316090921136),(1343,1044962121102794887),(1350,1859789),(1351,3121463),(1352,15369216147),(1354,229),(1357,14093884491596093415511),(1364,11363716799950899028004),(1367,137453651615901),(1369,11437553318590417379366),(1371,14020097521899197399100),(1374,8855400994427634491478),(1380,123159664599136),(1381,309521886338974364513270726688),(1382,37783433354935644281241632),(1384,1148554809277931677),(1387,1441249191900200992),(1390,2576128491667288936085707345477676),(1391,126458199482470),(1393,140202430685341),(1395,14093884496544566927422),(1398,125358687854692),(1400,118210789040275),(1401,15790975927630359339028),(1409,14020088513050473963612),(1411,14020088513050473570349),(1414,1441220604597764125),(1419,314470321470415540720478142508),(1423,20771337599841348607198328976205774877),(1425,8855464081656862548032),(1440,1396180759832092691),(1443,11806488200064943972400),(1449,14093884496544365289527),(1452,2576128490155799620174094440783916),(1453,11437553330685716389941),(1455,14429708423),(1456,15101190304),(1459,14020097521898996146236),(1463,14093884496544902029359),(1468,1892567),(1469,1396146124343336982),(1474,107598678076773038438522948),(1477,140752589136017),(1478,11806488233050628382752),(1482,11806479192865621934111),(1488,1013398437381013534),(1496,15237582613718174720022),(1505,314474553190408538990576066592),(1510,13245293703768039637030),(1530,8560253110688288637014),(1531,1148554810553671912),(1536,11437512786193771020319),(1537,7261909810680282510471119617310798),(1538,136352327540800),(1543,1396151622304055327),(1544,4686022490505305563183),(1552,14093884491596093440062),(1553,136903559659574),(1563,9445818463007429894320),(1566,107598678099293235598630948),(1572,1396185707164639263),(1573,1144046262788145329),(1574,8818588628804915822788),(1576,314474552489265612859512143894),(1578,309519165997544756919495245870),(1581,123709018071197),(1583,7261830582517546880698291272990726),(1584,1286277),(1586,16980517089),(1599,124826276857168574034927678),(1603,129757943210148),(1611,15100780689),(1615,2474746160557239841457292339200020),(1628,4686036011203080994878),(1630,1396163717401862197),(1635,111225861386506744799698991),(1637,13208949690512576405571),(1644,17181712417),(1647,115457101755155196991250463),(1648,1035937327917416615),(1653,172884213794315999365151217887529065201710),(1659,1148554810553598177),(1660,8560325195776425787526),(1662,8523220018653901873302),(1663,117660630065216),(1664,126456051982423),(1677,140752589430941),(1684,51177428023221085793878941840464576518),(1691,16979828883),(1703,11806479192865823432752),(1705,269902968640626434001976442908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2b745ac85a1027d 0x42e18482f9099a 0x6c41228add0101 0x2aa406189830682) (w 0x1440f08493197a 0x744b989a712b6 0x2a544c886850c62 0x206c092886f026a)) (q (w 0x2c0c41387690eea 0x26ec3428a951322 0x42c3be81f28243 0x48409a83091892) (w 0x209c40d877513ca 0x256c54a89911606 0x744b98811134e 0x26cc03789bb0d0a))) (q (q (w 0x4bc040410b8212 0x7e449184931306 0x744b9812510de 0x42454a89b31376) (w 0x42c4ce8403063a 0x48449d40819276 0x37c08d410b87d2 0xdc1de848501ca)) (q (w 0x5343cb873b010e 0x44c0ca80610eae 0x128c2498023048e 0x2c0c40d89cb13ca) (w 0x1a144d38a951322 0x11a426483eb1276 0xbe4178801d12e6 0x42c185886f0612)))) (q (q (q (w 0x744b988110102 0x26cc4dd810900de 0x18601282d68047 0x298421a8c3d0f72) (w 0x7a44c8856f09de 0x143434289a7152a 0x27943ec8a67099a 0x744b9881b1042)) (q (w 0x227410240818c62 0x4240118081010f 0x2064d989bb00de 0x2a6c41689d3010d) (w 0x744b980230102 0x26cc4dd810900de 0x7408089728047 0x224c3c48325109a))) (q (q (w 0x2adc37f89e9104e 0x18c401183710602 0x26ec03781090d36 0x8e4d9801d12e6) (w 0x2e2037c61308e9 0x30c437807b0616 0x18c404e8d1b0d26 0x744b980771372)) (q (w 0x260c49d80230dd2 0x1ee4ce89230232 0x1ec040c1f91275 0x45c076804e80f7) (w 0x1d943b3833f139e 0x227c194805d0ebe 0x21bc426830b0072 0x6540cb80c3081a))))) (q (q (q (q (w 0x139404e816b1402 0x13bc24989830dd2 0x256c54a81e91322 0x143449d89b3134e) (w 0x45431880eb04fa 0x8c00e897300f6 0x13c0408922809f 0x1ee0958c5a809f)) (q (w 0xbc4268c9710dd 0x30c2b780a5034e 0xc0454a809d1322 0x5a2017c9b90c62) (w 0xbc040c68f0db6 0x13c01189b31246 0x2b2017c1191306 0x4644c1863f0db6))) (q (q (w 0x21e011802f0cd6 0x19f2052c71d0701 0xf8c0fd81050062 0xc618e81db14fe) (w 0x144c0d983b900bd 0x23340f484ef03e2 0x1d344898031133a 0x95412d87530e46)) (q (w 0xe04088832b0672 0xa840728b9506f6 0x1f8423081ab1126 0x213435687810e62) (w 0x30c2b781a7047a 0xc0454a809d1322 0xab404389b90c62 0x26cc4b989a7005e)))) (q (q (q (w 0x260c00e804f0046 0x1bf451d40238232 0x4644c18a010046 0xf8a017c1531276) (w 0x26c02c81fb19c2 0x8c40fc816d1246 0x31341d085950406 0x3444dc802f1126)) (q (w 0x30dc4a1886f152a 0x1bf422f826d0bde 0x2f449d81191306 0x4d2018c01d0046) (w 0xc405a89bb137e 0x31c318802f1126 0x8c4a1886f0616 0x3444dc801d12e6))) (q (q (w 0xbe49d81191306 0x2adc1758445163d 0x274c18084c9099a 0x1cd43c3872f13ca) (w 0x180431880c7004e 0xc63988a59113e 0x12c4579871b0281 0xc0426484cd0f3e)) (q (w 0x2adc6a9869e809f 0x1d4027405f8d0a 0x2132027c70b07da 0x76c03440758356) (w 0x1324389804e80d3 0x2954241404f899a 0x2bc140895d193e 0x31c01782ff0046)))))) (q (q (q (q (q (w 0x16c02e804e810f 0x1d40638031012e 0xe9c1d48991010e 0x224c32a847d1252) (w 0x1a14318845f09a2 0x26e4018809700b2 0x8c25f898318ca 0x21bc063895b134e)) (q (w 0x744b9802f057e 0x260a018c023017a 0x26ec249804f94ae 0x8c00e89730062) (w 0x134462d88928063 0x25cc25f898308be 0xc600e80230062 0x26ec027c119009d))) (q (q (w 0x8a018c0230062 0x16608c898318ca 0x3a452683b70909 0x111469485790956) (w 0xc644e587870bee 0x1cbc39a8a59047a 0x1d606382ff0e62 0x17b458b853b1339)) (q (w 0x95425884ab0ada 0x2adc164867f0b2e 0x1e044138a27161a 0x1d7c52c876913ca) (w 0x4644c1845f12b6 0x20440118a951322 0xcc4342801d12e6 0x26e431889bb044a)))) (q (q (q (w 0xbc17f82bf00b2 0x21e018886f018e 0x97c24282b71619 0x1d74088805b007a) (w 0x159c694872901d2 0xcc403a80870bee 0x26ec40882250676 0xc42e289a712b6)) (q (w 0x31c01782ff057e 0x1644dc863110de 0x744b98a951322 0x4644c18a570046) (w 0x169412b403d8046 0x1c2c0028753041e 0x31944c1400580ba 0x8c4dc811900b3))) (q (q (w 0x1d622f84e280bb 0xc4127818d0046 0xf402e869b005e 0x8fa018c1191306) (w 0x295c018405d98c2 0xc601181191306 0x12043c3c30129 0x17444dc400580b6)) (q (w 0x117c62d889313b6 0x25cc4dd81191306 0xf40178023003a 0x8c02780310186) (w 0x2d9c54783728047 0x33e41498a30805f 0x152c1d3850700a6 0x3cc2b6856f12d2))))) (q (q (q (q (w 0x25d4023891504fa 0xc6011801d0036 0xc401ec2190045 0xc6249801d12e2) (w 0xc400e849310c5 0x7406e40318012 0x133462a404f8046 0x299c54d85470d3e)) (q (w 0x1d7c3b489e5104e 0x9f43188c110536 0x136a029c6850b32 0x16e01184d70166) (w 0x31c02940958062 0x33dc49f80f10616 0x243c02389330c72 0x740ee81c3125a))) (q (q (w 0xc401e80330046 0x2644bb403d812a 0x14e00e859b122a 0x25e48d829f1341) (w 0x26648c80b11329 0x1b644d782710071 0x9f405880eb065a 0xee40ce403982fa)) (q (w 0x247449388c7003e 0x1f841bd8a6d0072 0x8f40d987810eda 0x15bc0f882a3034e) (w 0x2a5404c84ef0a52 0x1a6c063817d012e 0x3c41b8830b0c62 0x18e467b80531a02)))) (q (q (q (w 0x8c0ee8031008e 0x26da00fc03d012a 0x248431c8cf7053e 0xf404a8031003e) (w 0x8c10c802303ba 0xe60e18022803f 0x33dc42d80b110e5 0x21a431c81dd0432)) (q (w 0xe442e8023008e 0x7c4368031012a 0x6e00d8974803f 0x6a018c4930011) (w 0x24011801d0926 0xc4027403980b6 0x1ac0328028807b 0x10d42ce879080a7))) (q (q (w 0x209c29289b10366 0x7c415187dd0fd2 0x8427785290ade 0x25b44b5891512d2) (w 0x18c40118047003a 0x124c07881870602 0xf401182191102 0x740a880090072)) (q (w 0x22140b9822a8043 0x25dc3708ad11716 0x11c00e896b0162 0xc0400f80210046) (w 0xcc4021403d8072 0x2e840de405b8676 0x14a42b78599038e 0x24c4499893f09de))))))) (q (q (q (q (q (q (w 0x2563188047121e 0xbe4c4802f1341 0xc342238443046d 0x61412e80a5159a) (w 0x269442840978602 0x15bc151818d012e 0x2644d788970a52 0x3ac49b802f0162)) (q (w 0x11c13e827b007a 0x33dc04a830101e2 0x22040e1863903ba 0x7c0108219003a) (w 0x16a017c0390046 0x231c07e88170546 0x246c48e8919124e 0x33dc04a8301005e))) (q (q (w 0x77410c88810386 0xe434d801f008e 0x7e01180210c72 0x3ac19b825303b1) (w 0x86467b8921136e 0x196431c863103ba 0xcc18080471336 0x74010801f12e2)) (q (w 0x1ca00fc0390046 0x308c0c3822f095a 0x8c00d896d1282 0xdea010c01d009e) (w 0xcdc0bb878119b2 0x1bdc5058665122a 0xb3c31c802112ce 0x8c00d8301003e)))) (q (q (q (w 0x25da010c01d009e 0x7c167802117ee 0x76011801d0c72 0x281c00f40218062) (w 0x1bdc01840218042 0x7400f80230042 0x1d4c0a4813c803b 0x7e15680f1003a)) (q (w 0x752010c03f0291 0x34449640238436 0x143c0218510805f 0xbe01789748073) (w 0x353c12c85c90071 0xa6a00bc60b002e 0xf600e862d0286 0x181c30580790071))) (q (q (w 0xa201fc5990c9a 0x5448a4043829e 0x16e00a896a809f 0x3e2039c01512e9) (w 0x7431684b71aa6 0x25600a888480f3 0x259a04bc0151259 0x544b64099802a)) (q (w 0x2b600a89408137 0xf618482230079 0x24e00e862d0125 0x7431680bf168d) (w 0x1fb433a40af85fa 0x18a058c01d0c5a 0xbdc14d406389de 0x2ce00e862d04fe))))) (q (q (q (q (w 0x2aca05cc02f12cd 0x8600e83370042 0xa205fc01512d1 0x932068c11d1522) (w 0x174c1c1807f092e 0x168405d833b0412 0x96400e862d198e 0x2400780b880ff)) (q (w 0x2b7a05dc01d092e 0x1b40fd40dd801e 0x2454423831d03b6 0xa5c12a81af001e) (w 0x2417f8853064a 0x20543b48789092e 0x37e00e862d0cea 0x21c3118cfd0b81))) (q (q (w 0x78c03280fb01de 0x245418e805d03b6 0x240078863110a 0x1740be80de80bb) (w 0x192c35b84970b8a 0xc74354405d803a 0x18fc0078863108e 0x8240b8825d0012)) (q (w 0x7424b862d00ba 0x21e007897480bb 0x1dd4049802100b9 0x192c33a88150ed2) (w 0x1fc0d2801d0c5a 0x202c40989e50ff2 0x74316864b0cea 0x1fe04889768043)))) (q (q (q (w 0x37404380210102 0x171424b80090176 0x544b84021803a 0x24600780088103) (w 0x25c206ec0150039 0x319404040df98ca 0x8424b8009010e 0x8600e809b003a)) (q (w 0xf14578805301b1 0x21e078894d1282 0x36627981e301a1 0x37a072c4970039) (w 0x259c54a89690a5e 0x21c010801d01ca 0x22010c0dd12ea 0x37e4bb849700e2))) (q (q (w 0x1ea06cc31d01b1 0x1254010407b95c6 0x43c5124021803a 0x74328862d00aa) (w 0x154038897680ab 0x319417e897104b6 0x8424b80090176 0x7406e8adf00ee)) (q (w 0x24540fc892c8043 0x40c37884e080ab 0x25a2038c4970012 0x17429780bb952a) (w 0x7403b807112e2 0x37c0d2807700aa 0x37456f80770042 0x7406e82af003a)))))) (q (q (q (q (q (w 0x17624a896c8043 0x7404884950171 0x14020811080e3 0xd2c01c87110d72) (w 0xa0401f8193041e 0x214c1bd86070c16 0x11140b081710166 0x31c17f817d0422)) (q (w 0x20543b487370f12 0x202c4f2819114d6 0x74326862d0cea 0x1b04301883e800b) (w 0xcdc0c88b5302be 0x317c2d183ba807f 0x1d2c3ab87990072 0xf344bc40418e56))) (q (q (w 0x13543cb87c880ef 0x1a2c28784271806 0x1af436082090c06 0x29ac2d281930676) (w 0x18b433a880b13ca 0x102048c01d0c9a 0x319407040418ace 0x1e245ad80af007e)) (q (w 0x29ac40a87690eea 0x18b433a880b13ca 0x10201fc01d0c9a 0x29ac40a87690126) (w 0x193431686751016 0x25a40d284ef003a 0x31840148037152a 0x17400288631a6e)))) (q (q (q (w 0x1c400e8ac9007e 0x242002c01d092a 0x740388005092a 0x1601080e501ba) (w 0x2bb424a804d12e1 0x14ac29680dd1592 0x84072801d000a 0x860078940800b)) (q (w 0x1400e8495128a 0x1b6c03e400581ca 0x2b2424a89771182 0x394002801d002a) (w 0x261400782ae800b 0x1600280e5003a 0xfe4348b7910c5 0x743168027064d))) (q (q (w 0x13600a88628083 0xf202ec315190d 0x20344e988150ed2 0x259c5078976807b) (w 0x1c604b8095002a 0x1e6c0008003003d 0x1d643a9819f0f42 0x273c4f281e10a8e)) (q (w 0x1da42bb85c70956 0x3fc29180510ebe 0x18b41858549014e 0x9f4342801d0c96) (w 0x222c060896a8007 0x3c5fa405190d2 0xec088407d863a 0x1d4c00f80e700ce))))) (q (q (q (q (w 0x20542d087750e6e 0x14bc45b81f705ba 0xc240d7807d0ade 0x18b4013873f0ac2) (w 0x14413e864b010e 0x7e00e85c50006 0xe9c06884550091 0xfc00789690a82)) (q (w 0x1a6c00e852f0a4e 0x242e28051000a 0x3184021402781ca 0x9e41e28863110a) (w 0xdc16e8597063a 0x19c15d856f0396 0x6bc0b5810d00fa 0x1d4c2b0801f0e9a))) (q (q (w 0xbe43ba876903c2 0x2c440a880b05e2 0x14401386750a46 0x21c316827d0006) (w 0x7400286850c96 0xe2e280e50012 0x15200fc0f712d5 0x740388003002a)) (q (w 0x2734496400381ca 0x240018027802a 0x259a001c01d01ca 0x3201dc97b16f2) (w 0x9145b0806f155e 0x218c4428ba1007f 0x30c063803b001e 0x25a2001c0e50006)))) (q (q (q (w 0xee0d7800f00ba 0x15b440a87690ac2 0xac42cc82dd0ade 0x18b433a880b14d6) (w 0x10e00e852d0c9a 0xba4305803b0539 0x15bc00480430082 0x6a415882dd0ada)) (q (w 0x274c40a87690b32 0x19d44058a6b101a 0x74326862d0a5a 0x221201dc01d00e2) (w 0x24007892d0116 0xee01d80418066 0x1dd413e8c110a7d 0x10e40589e5102a))) (q (q (w 0x10c02a800f00ed 0xac458382dd0ade 0x31406486850b32 0x274c00280e50076) (w 0x19d44058a6b101a 0xc326862d0a5a 0x740388041003a 0x15e45c2400381ca)) (q (w 0x1254001403b90b2 0x3c4b64003803a 0xc4be84950083 0x51a001c0e5003a) (w 0x1d243ce879b0002 0x14bc3ac8753033e 0x2c1c33a808f00f2 0x29644e9880b106a)))))))) (q (q (q (q (q (q (q (w 0x273c3ba84cb09a6 0x312423582e70eda 0x192c316827d0692 0x24ba000c685003a) (w 0x14bc16c40438586 0x152024c01d0ade 0x140008043001e 0x6043800301ca)) (q (w 0x24b2028c26d14f1 0x165c22f8051001e 0x19d451580090a4e 0x273c3ba880b106a) (w 0x192c31683491892 0x9c0214051803a 0x4013c03300a2 0xc0728005003a))) (q (q (w 0x332c11685fc8003 0x274c53589e5160e 0x19d4406880b04e6 0x17142cc852d0352) (w 0x1a1400e864b0c5a 0x1400e8001004e 0x2fa000c00301ca 0x148c2978541070a)) (q (w 0x654431859b0616 0x1a6c00a8977141a 0x394002801d0132 0xc0fc804e8007) (w 0x5409d4003803a 0x7400080970006 0x4020897c8003 0x600e849501ca)))) (q (q (q (w 0x24c01e80170535 0x1e24180862d047a 0x202c53588150ed2 0xdc440689d3058a) (w 0xfa001c01d0a5a 0x125400e4017831a 0x221400b859a804f 0x2fa019c0c3001e)) (q (w 0x28c423985411186 0x1a6c00e8015048a 0x9c00280010602 0x134c02f403f8186) (w 0x157412489d30996 0x4a4280833d0f02 0x31c180862d02ea 0x106342801d0c96))) (q (q (w 0x540408a5712ed 0x21c01f80330082 0x40728005003a 0x104019403f804e) (w 0x39400080270042 0x2af41254033800a 0x2fc1ce8a570a56 0x544bb8a3108e6)) (q (w 0xc0400e803f0066 0x30c01380050002 0x17a019c0e50012 0x132c26989d30042) (w 0x140418b87810aba 0xc0400e862d0252 0x139403a86fe807f 0x3c4318885031a))))) (q (q (q (q (w 0x1adc1b8869b0ce6 0xc8a01fc01d007e 0x274c14b82fb09ee 0x68426589e514b2) (w 0x1b4c3bf87810822 0x140419e831702e2 0x192c180862d0252 0x1060be8685003a)) (q (w 0x10e00780270175 0x11d407a815d1345 0x341d484a709c6 0x146122847300de) (w 0xaf431086170195 0x2dc0ad81d280ab 0x9a4195830e80bb 0x3402e806900aa))) (q (q (w 0x4dc149866f03b6 0xfc180817d09c6 0x39400080270066 0xc3a02ac01d000a) (w 0x177407a80131222 0x2a34119851d00d6 0x14418e84e100aa 0x1244b8845f07f6)) (q (w 0x76c33781370086 0x1040078885003e 0x18b40be828f0112 0xcc01f80210602) (w 0x7400280e50002 0xcc401a4013804e 0x18c25584b11016 0x14ac3ed86751256)))) (q (q (q (w 0x7432583010c5a 0x3c00980bb0d0a 0x5f414787bb0042 0x7431680e5007e) (w 0x1400083010066 0x4e0728009004e 0x69c12580db108d 0x74316856f0a5e)) (q (w 0x2fa00fc00f0602 0x1418e801f152a 0x3c4b880330002 0x9c00e80e50132) (w 0x19d429180028043 0x8402d864f0a5a 0xc043168a5712e2 0x25dc01980050002))) (q (q (w 0x740728099001e 0xe2001c0270026 0x9d414d80358c16 0x8ec197876914d6) (w 0x202c01e84ab0962 0x641068819102a 0x16c327852d0cea 0x7ac52b89710042)) (q (w 0x18b400789770006 0x26c01980050602 0x9c0098099015a 0x40be801d01ca) (w 0x36400f80be8007 0x13c52b8971063a 0x1ec4428175040e 0x25dc00e83010c5a)))))) (q (q (q (q (q (w 0x172401a4019801e 0x1da411e8a6b0536 0x202c01e8259065e 0x20644958815101a) (w 0x16c327852d0cea 0x81c52b89710032 0x25dc03d888502ea 0x26c180862d001e)) (q (w 0x264001804d003a 0x401380330026 0x6002801d01ca 0xa2001c4970011) (w 0x14c4948a550752 0x296c0cc4005817a 0x13c400684e504de 0x2c05a814b000a))) (q (q (w 0x2a5405e87eb0dca 0x3600081ac8017 0x87a009c00103d9 0x3c4b840198002) (w 0x7e4e08c0e803b 0xe2a010c4c7013d 0x406940278002 0xd600080ce8067)) (q (w 0x35201cc001054d 0x4154403d8002 0x10600081b4807f 0x116a021c00108b1) (w 0x41ca40498002 0x156000846680a3 0xc8202ec0010981 0x4025405f8002)))) (q (q (q (w 0x6000802a8097 0x27f417a83030481 0x24ea015c2871972 0x1fe40114063801a) (w 0x79c29c815f0ee2 0x308430384d31802 0x5d419b865715ce 0x8e2cc80e305a6)) (q (w 0x89a033c4db1371 0x195c4038607179a 0x192c32b892280d3 0x14c01f80cc80d7) (w 0x10c02884750052 0x14e24b89b8807f 0x47c05084a90f99 0x8043ae873904be))) (q (q (w 0x2d045bd81590e52 0x1dfc3ba8745080a 0x108c5d888350606 0x274401087a318a2) (w 0xcdc071862f098e 0x248c4d389911126 0x61c03586850022 0x6dc1f14021952a)) (q (w 0x10c02880d71142 0x4b417880bd00aa 0x38c2638bb10efe 0x4449189b31126) (w 0x25ca010c02100a6 0x246028021092e 0x1545af80288043 0x1e8a02ac9db006a))))) (q (q (q (q (w 0x21bc4dc86850c5e 0x2a544c8802700aa 0x44491833700ab 0xc4b940218042) (w 0x24b2010c02100df 0x24010893b0022 0xd401e80288023 0x4600980108043)) (q (w 0xb7c0ac842b0271 0xb4c41a87750e8a 0x16642778c210862 0x26444d3899d03d2) (w 0x21ba014ca95066e 0x9c342862f0f46 0xc74227823500a6 0x10c03586ad0052))) (q (q (w 0x288c42683371322 0xbc40c3840504b6 0x131c5d8877f025a 0x2a54449892301c6) (w 0xc491833700aa 0x4435b85c50e06 0x24ba008c00900de 0x340098011180a)) (q (w 0x33aa008c4930032 0x4400440298962 0x25a4008c00f0013 0x644c84035952a) (w 0x5e0198016807b 0x2a5401e84950069 0x14ac315803a806b 0x132c0158a4d0077)))) (q (q (q (w 0x27f465c8b6f085a 0x27943eb833d103e 0x20543c48b8d1016 0x19d440689d30592) (w 0xd4342864b0c56 0xec141802c8057 0xac0aa80830566 0xb243eb88150eea)) (q (w 0xcdc342880d13a6 0x19d440589e505da 0xae32580350c56 0xb60048c6500e5) (w 0x124201dc02710b9 0x1e2400b886305b6 0x19d40158815110a 0xd4315864b0012))) (q (q (w 0x24b419b896d1282 0x1602880048057 0x24015852b12d6 0x34008802d006a) (w 0xb601089da8057 0x4401580131229 0xac00e80088057 0x4400c8972803b)) (q (w 0x4ca00ec01d0057 0x12c4255857b0486 0x2b2c00f85e10492 0x1a1418287ff0846) (w 0xd24071816d0c5e 0xf624a801c803f 0x224c00f802710dd 0x256c4d38655006a))))))) (q (q (q (q (q (q (w 0xa4124401f803a 0xc142118bc31596 0x7432a886f057e 0x1a1419b895b134e) (w 0x22014c0350c5e 0x1782002c99d000a 0x21bc01483050b4a 0x740758009002e)) (q (w 0x26e400f80050d0a 0x3449d800918ca 0x6401e80131246 0x7424a89b2800b) (w 0xb2002c019000a 0x96c16f8149006e 0x38c384802304b2 0x25b40ba8875103e))) (q (q (w 0x279440a877512ea 0x195c29786751016 0x25a400d89730c56 0x7654a80050022) (w 0x2340be8ad70155 0x118401680170582 0x1e2400e8885031e 0x19d4423881500da)) (q (w 0x25cc315852f0712 0x14004801b12ea 0xcdc32b801112d2 0x2e2c16d4017952a) (w 0x14bc1c4816f108e 0x2435b89730dfe 0xcdc32b83710b8a 0x5c2b7862f0d36)))) (q (q (q (w 0x2a540088969000a 0xbd421081388037 0x146407e822104b6 0x14a427788b30cee) (w 0x6c023896b0b32 0x1400b86850ade 0xcdc008896d12d2 0x4c0088915152a)) (q (w 0x44007802e8023 0x1d1c02040178012 0x99c01d401b8e52 0x24c449a8b230cea) (w 0x3c400280110b8a 0x2a5400b86290c96 0x46009802b001a 0x4200bc0250035))) (q (q (w 0x1d1420d401b892a 0x337c02b8835010a 0x14449810709a2 0x6c491801108f6) (w 0x23423081be803b 0x1b0c5118255109a 0x2463f847f0efe 0x166419b801b0022)) (q (w 0x72c1d9801d000a 0x13bc03482d30a1e 0xcdc01a86550b32 0x1402e82bf01d6) (w 0x6c0088923005a 0x10cc625803e8023 0xc741e480ef07c6 0x1c00285c50d6e))))) (q (q (q (q (w 0x7a4008400780ca 0xb40328007133a 0x1e002801b0032 0x21bc15f83051595) (w 0x644918337004e 0x19c2b7862f0d0a 0x2426b801b000e 0x18a002c035000a)) (q (w 0x4c00c80050036 0x264424a80be800b 0x17c0014007952a 0x2a54039801512ee) (w 0x26e2001c495000a 0xc4dd89730092 0x124c02c4009800a 0x6e24980088023))) (q (q (w 0x260c53880390139 0x244dd80110036 0xe00280031372 0x12c2058025073d) (w 0x2042b78435187a 0x1144bf878f14ae 0x5f4586849106ee 0x25dc013804d05b6)) (q (w 0x18bc2778371001e 0x1f5c40a87890136 0x1429581f7101a 0x1c28680a90006) (w 0x2624b8099009e 0x144dd800112e5 0xbd4196837a8003 0x260048000801f)))) (q (q (q (w 0x15bc0984011892a 0x295c04e401b9366 0x295c00d401d8066 0xc1444982a1066a) (w 0x144dd801d10de 0x109425580608037 0x29ac30683ef088e 0x1dfc3c080a50be2)) (q (w 0xc14277832504ba 0x213200fc56f0a52 0x295c4d9801f0416 0x74437801b057e) (w 0x233400180070062 0x3ac4dd89a70a1a 0x1400480111246 0x1403f40038026))) (q (q (w 0x31940054007892a 0x183400b83ee8013 0x15bc182861b04b2 0x1f5c0be8b0d001e) (w 0x28c039400b93a6 0x205440687890016 0x24040852f0cea 0x125c04c8027009a)) (q (w 0x5448a8a030086 0xc02d809b000e 0x125454a80bf0c56 0x62498001000f) (w 0x26ec00180091339 0x1400380011306 0x15bc18281c08013 0x1c6442689b904ba)))))) (q (q (w 0xf8c2cb843f08c2 0x841e4806501de 0x9c04e886f057e 0x26744dd8991063a) (w 0x26cc00089830006 0x1454a80070012 0x33fc000c0190026 0x4031800d002a)) (w 0x32 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h12 h20 h44 h64 h76 h92 h100 h105 h106 h110 h111
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57)⟩,⟨⟨(R Z296 u69 69),Z3967,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),(R u44 Z2177 44),(R Z3099 u108 108)⟩,⟨⟨Z558,Z4043,Z558,Z558⟩,Z1513,Z2586,Z3314⟩,⟨⟨Z791,Z4137,Z791,Z791⟩,(R (R Z1632 u28 28) u64 64),Z2791,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R u121 Z2941 121)⟩,⟨⟨Z363,Z3985,Z363,Z363⟩,(R Z1314 u28 28),(R u37 Z2287 37),(R Z3181 u64 64)⟩,⟨⟨(R Z644 u5 5),Z4061,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1544,Z2644,Z3351⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u106 (R u100 Z1749 100) 106),Z2815,Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3902,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1141 21),Z2019,(R u121 Z2979 121)⟩,⟨⟨(R Z455 u105 105),Z4007,(R Z455 u105 105),(R Z455 u105 105)⟩,(R u92 Z1422 92),Z2389,(R Z3235 u64 64)⟩,⟨⟨Z697,Z4083,Z697,Z697⟩,Z1566,Z2682,Z3458⟩,⟨Z925,(R u100 Z1797 100),Z2856,Z3746⟩⟩,⟨⟨⟨Z173,Z3948,Z173,Z173⟩,Z1214,(R u100 Z2055 100),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z517 12),(R Z4025 u20 20),(R u12 Z517 12),(R u12 Z517 12)⟩,(R u21 Z1461 21),(R (R (R Z2482 u108 108) u110 110) u111 111),Z3296⟩,⟨⟨(R Z772 u111 111),Z4100,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1592,(R u37 (R u21 Z2719 21) 37),Z3564⟩,⟨Z981,(R (R u100 Z1868 100) u108 108),Z2897,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z308,Z3973,Z308,Z308⟩,(R u121 Z1271 121),(R (R (R Z2218 u105 105) u108 108) u111 111),(R u57 Z3112 57)⟩,⟨⟨(R Z563 u76 76),Z4047,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1518,Z2591,Z3318⟩,⟨⟨Z805,Z4141,Z805,Z805⟩,(R u92 Z1650 92),Z2796,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u57 Z2947 57)⟩,⟨⟨Z402,Z3990,Z402,Z402⟩,(R u92 Z1328 92),Z2332,Z3186⟩,⟨⟨Z651,Z4065,Z651,Z651⟩,Z1552,Z2648,Z3408⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4157,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u106 (R u100 Z1753 100) 106),Z2837,Z3701⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3909,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,(R Z2033 u36 36),Z2999⟩,⟨⟨(R u12 Z473 12),Z4011,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u92 Z1429 92),Z2394,Z3246⟩,⟨⟨Z714,Z4087,Z714,Z714⟩,Z1572,Z2686,Z3491⟩,⟨Z934,(R u100 Z1801 100),Z2863,Z3753⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3954,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1221,(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨⟨(R u12 Z521 12),(R Z4029 u20 20),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1487 85),(R (R Z2486 u108 108) u111 111),Z3300⟩,⟨⟨(R Z776 u111 111),Z4125,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1598,(R u101 (R u85 Z2745 85) 101),Z3570⟩,⟨(R u92 Z1017 92),(R u37 Z1875 37),Z2906,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),(R u37 Z1913 37),(R u121 Z2930 121)⟩,⟨⟨Z335,Z3977,Z335,Z335⟩,Z1282,(R (R Z2222 u105 105) u111 111),(R u121 Z3137 121)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4051,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1525,Z2616,Z3326⟩,⟨⟨Z813,Z4145,Z813,Z813⟩,(R u37 (R u1 Z1672 1) 37),Z2802,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u57 Z2953 57)⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1363 u28 28),Z2349,(R Z3208 u110 110)⟩,⟨⟨(R Z666 u69 69),Z4071,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1557,Z2674,Z3433⟩,⟨⟨Z901,Z4161,Z901,Z901⟩,(R u106 Z1758 106),Z2841,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3917,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2045,(R u57 Z3003 57)⟩,⟨⟨(R u106 Z503 106),Z4015,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 Z1438 92),Z2401,(R Z3261 u111 111)⟩,⟨⟨(R Z723 u110 110),Z4092,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1579,(R u100 Z2690 100),Z3519⟩,⟨(R Z957 u20 20),Z1817,(R Z2883 u64 64),Z3763⟩⟩,⟨⟨⟨Z258,Z3959,Z258,Z258⟩,Z1229,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u110 110),(R u121 Z3041 121)⟩,⟨⟨Z531,(R Z4033 u20 20),Z531,Z531⟩,Z1500,Z2511,Z3304⟩,⟨⟨Z780,Z4129,Z780,Z780⟩,Z1606,Z2765,Z3577⟩,⟨(R u92 Z1026 92),(R u101 Z1890 101),Z2911,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨⟨(R Z349 u69 69),(R Z3981 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1310 u28 28),(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u121 Z3150 121)⟩,⟨⟨Z622,Z4057,Z622,Z622⟩,Z1539,Z2639,Z3333⟩,⟨⟨(R Z824 u76 76),Z4149,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2811,Z3649⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3897,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u65 Z437 65),Z4002,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1373 92),(R Z2354 u42 42),Z3231⟩,⟨⟨Z681,Z4075,Z681,Z681⟩,Z1561,Z2678,Z3446⟩,⟨⟨Z920,Z4165,Z920,Z920⟩,Z1785,Z2851,Z3730⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,Z1191,(R u100 Z2050 100),(R u57 Z3013 57)⟩,⟨⟨Z512,(R Z4019 u20 20),Z512,Z512⟩,(R u92 (R Z1446 u76 76) 92),Z2437,Z3292⟩,⟨⟨Z749,Z4096,Z749,Z749⟩,Z1587,Z2695,Z3525⟩,⟨Z969,(R u100 Z1856 100),Z2890,Z3778⟩⟩,⟨⟨⟨Z286,(R Z3963 u20 20),Z286,Z286⟩,Z1234,(R (R u106 (R Z2168 u105 105) 106) u110 110),(R u92 Z3087 92)⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,Z1507,Z2562,Z3308⟩,⟨⟨Z787,Z4133,Z787,Z787⟩,(R (R Z1628 u28 28) u64 64),Z2770,Z3608⟩,⟨(R u92 Z1033 92),(R u101 Z1895 101),(R u57 Z2918 57),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),Z1905,(R u57 Z2923 57)⟩,⟨⟨(R Z298 u69 69),Z3968,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1248 57),(R u44 Z2179 44),Z3105⟩,⟨⟨(R Z559 u76 76),Z4044,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1515,Z2588,Z3315⟩,⟨⟨Z793,Z4138,Z793,Z793⟩,(R u92 Z1637 92),Z2792,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨⟨Z365,Z3986,Z365,Z365⟩,(R u92 Z1317 92),Z2299,(R Z3182 u64 64)⟩,⟨⟨Z645,Z4062,Z645,Z645⟩,Z1546,Z2645,Z3353⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4154,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u100 Z1750 100),Z2823,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3903,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),Z2021,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,(R u92 Z1424 92),Z2390,(R Z3236 u64 64)⟩,⟨⟨Z698,Z4084,Z698,Z698⟩,Z1569,(R u100 Z2683 100),Z3465⟩,⟨Z927,(R u100 Z1798 100),Z2858,Z3747⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3951,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1215,(R u100 Z2056 100),(R u121 Z3028 121)⟩,⟨⟨(R u12 Z518 12),(R Z4026 u20 20),(R u12 Z518 12),(R u12 Z518 12)⟩,(R u21 Z1462 21),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3297⟩,⟨⟨(R Z773 u111 111),Z4101,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1595,(R u37 (R u21 Z2720 21) 37),Z3566⟩,⟨Z982,(R (R u100 Z1869 100) u108 108),Z2899,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨(R Z323 u5 5),Z3974,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1274 121),(R (R (R Z2219 u105 105) u108 108) u111 111),(R u57 Z3117 57)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4048,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1519,Z2593,Z3321⟩,⟨⟨Z806,Z4142,Z806,Z806⟩,(R u92 Z1651 92),Z2797,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),(R u37 Z1971 37),(R u57 Z2948 57)⟩,⟨⟨Z404,Z3991,Z404,Z404⟩,Z1339,Z2339,(R Z3205 u110 110)⟩,⟨⟨Z657,Z4066,Z657,Z657⟩,Z1553,Z2649,Z3410⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4158,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u100 Z1754 100),Z2838,Z3706⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3913,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R u100 Z2042 100),(R u57 Z3000 57)⟩,⟨⟨Z476,Z4012,Z476,Z476⟩,(R u92 Z1431 92),Z2398,(R Z3258 u111 111)⟩,⟨⟨(R Z719 u110 110),Z4088,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1573,(R u100 Z2687 100),Z3500⟩,⟨Z936,Z1808,Z2872,Z3756⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3956,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1223,(R u57 Z2080 57),(R u121 Z3038 121)⟩,⟨⟨(R u12 Z522 12),(R Z4030 u20 20),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1490 85),(R (R Z2487 u108 108) u110 110),Z3301⟩,⟨⟨Z777,Z4126,Z777,Z777⟩,Z1599,(R u101 (R u85 Z2746 85) 101),Z3572⟩,⟨Z1018,(R u37 Z1879 37),Z2907,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u101 Z1932 101),(R u121 Z2931 121)⟩,⟨⟨Z343,Z3978,Z343,Z343⟩,Z1288,(R u44 (R u12 Z2230 12) 44),(R u121 Z3138 121)⟩,⟨⟨Z618,Z4052,Z618,Z618⟩,Z1529,Z2618,Z3327⟩,⟨⟨Z818,Z4146,Z818,Z818⟩,(R u37 (R u1 Z1677 1) 37),Z2803,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u57 Z2955 57)⟩,⟨⟨(R u1 Z423 1),Z3999,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1364 u28 28),(R Z2350 u42 42),(R Z3209 u110 110)⟩,⟨⟨(R Z669 u69 69),Z4072,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1558,Z2675,Z3434⟩,⟨⟨Z903,Z4162,Z903,Z903⟩,Z1765,Z2842,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),Z2046,(R u57 Z3010 57)⟩,⟨⟨(R u106 Z504 106),Z4016,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 (R Z1441 u76 76) 92),Z2402,(R Z3262 u111 111)⟩,⟨⟨Z724,Z4093,Z724,Z724⟩,Z1583,Z2691,Z3521⟩,⟨(R Z959 u20 20),(R u100 Z1845 100),(R Z2884 u64 64),Z3774⟩⟩,⟨⟨⟨Z261,Z3960,Z261,Z261⟩,Z1230,(R (R (R u106 (R Z2165 u105 105) 106) u108 108) u110 110),Z3052⟩,⟨⟨Z538,Z4034,Z538,Z538⟩,Z1501,(R u121 Z2516 121),Z3305⟩,⟨⟨(R u12 Z782 12),Z4130,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1608,Z2766,Z3578⟩,⟨(R u92 Z1029 92),(R u101 Z1891 101),(R u57 Z2914 57),Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R u121 Z2936 121)⟩,⟨⟨(R Z352 u69 69),(R Z3982 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1311 u28 28),Z2276,Z3158⟩,⟨⟨(R Z639 u5 5),Z4058,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1540,Z2641,Z3337⟩,⟨⟨(R Z829 u76 76),Z4150,(R Z829 u76 76),(R Z829 u76 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2812,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3899,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u121 Z2976 121)⟩,⟨⟨(R u65 Z440 65),Z4003,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1375 92),(R Z2355 u42 42),(R Z3232 u64 64)⟩,⟨⟨Z687,Z4076,Z687,Z687⟩,Z1562,(R u100 Z2679 100),Z3447⟩,⟨⟨Z921,Z4166,Z921,Z921⟩,(R Z1787 u36 36),Z2853,Z3733⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3945,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1197,Z2051,(R u57 Z3014 57)⟩,⟨⟨(R u12 Z513 12),(R Z4020 u20 20),(R u12 Z513 12),(R u12 Z513 12)⟩,Z1447,(R u44 Z2440 44),Z3293⟩,⟨⟨Z751,Z4097,Z751,Z751⟩,Z1588,Z2700,Z3540⟩,⟨Z971,(R u100 Z1857 100),Z2893,Z3780⟩⟩,⟨⟨⟨Z288,Z3964,Z288,Z288⟩,Z1235,Z2170,(R u92 Z3091 92)⟩,⟨⟨Z555,Z4040,Z555,Z555⟩,Z1510,Z2563,Z3309⟩,⟨⟨(R u12 Z788 12),Z4134,(R u12 Z788 12),(R u12 Z788 12)⟩,(R (R Z1629 u28 28) u64 64),Z2771,Z3610⟩,⟨Z1038,(R u101 Z1896 101),(R u57 Z2919 57),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z300,Z3971,Z300,Z300⟩,(R u57 Z1251 57),Z2196,(R u57 Z3106 57)⟩,⟨⟨(R Z560 u76 76),Z4045,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1516,Z2589,Z3316⟩,⟨⟨(R u12 Z794 12),Z4139,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u92 Z1639 92),Z2794,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u121 (R Z2945 u105 105) 121)⟩,⟨⟨Z389,Z3987,Z389,Z389⟩,Z1320,(R u101 Z2322 101),Z3183⟩,⟨⟨Z647,Z4063,Z647,Z647⟩,Z1547,Z2646,Z3357⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4155,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u100 Z1751 100),Z2824,Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3905,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),Z2025,(R u121 Z2981 121)⟩,⟨⟨(R u12 Z462 12),Z4009,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1425 92),Z2391,Z3239⟩,⟨⟨Z700,Z4085,Z700,Z700⟩,Z1570,Z2684,Z3467⟩,⟨Z929,(R u100 Z1799 100),Z2859,Z3749⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3952,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1217,Z2057,(R u121 Z3029 121)⟩,⟨⟨(R u12 Z519 12),(R Z4027 u20 20),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u85 Z1475 85),(R (R (R Z2484 u108 108) u110 110) u111 111),Z3298⟩,⟨⟨(R Z774 u111 111),Z4102,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1596,(R u101 (R u85 Z2736 85) 101),Z3568⟩,⟨Z983,(R (R u100 Z1870 100) u108 108),Z2903,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z331,Z3975,Z331,Z331⟩,(R u121 Z1277 121),(R (R Z2220 u105 105) u108 108),(R u57 Z3118 57)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4049,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,Z1520,Z2594,Z3322⟩,⟨⟨Z807,Z4143,Z807,Z807⟩,Z1659,Z2800,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u57 Z2950 57)⟩,⟨⟨Z405,Z3992,Z405,Z405⟩,Z1341,Z2343,Z3206⟩,⟨⟨Z660,Z4069,Z660,Z660⟩,Z1554,Z2652,Z3428⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4159,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u106 Z1755 106),Z2839,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3915,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R u100 Z2043 100),(R u57 Z3001 57)⟩,⟨⟨(R u106 Z492 106),Z4013,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 Z1433 92),Z2399,Z3259⟩,⟨⟨(R Z720 u110 110),Z4089,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1574,Z2688,Z3501⟩,⟨Z954,Z1809,(R Z2880 u64 64),Z3758⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3957,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1226,(R u57 Z2083 57),(R u121 Z3039 121)⟩,⟨⟨Z525,(R Z4031 u20 20),Z525,Z525⟩,(R u85 Z1493 85),Z2488,Z3302⟩,⟨⟨(R u12 Z778 12),Z4127,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1600,Z2753,Z3574⟩,⟨(R u92 Z1020 92),(R u37 (R Z1888 u5 5) 37),Z2908,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R u121 Z2932 121)⟩,⟨⟨Z344,Z3979,Z344,Z344⟩,Z1293,(R u44 (R u12 Z2233 12) 44),(R u121 Z3143 121)⟩,⟨⟨Z619,Z4055,Z619,Z619⟩,Z1530,Z2630,Z3328⟩,⟨⟨Z819,Z4147,Z819,Z819⟩,(R u37 (R u1 Z1678 1) 37),Z2804,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u121 Z2973 121)⟩,⟨⟨Z429,Z4000,Z429,Z429⟩,(R Z1365 u28 28),(R Z2351 u42 42),(R Z3210 u110 110)⟩,⟨⟨(R Z670 u69 69),Z4073,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1559,(R u100 Z2676 100),Z3437⟩,⟨⟨(R Z904 u20 20),Z4163,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1782,Z2849,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u100 Z2048 100),(R u57 Z3011 57)⟩,⟨⟨(R u106 Z505 106),(R Z4017 u20 20),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u92 (R Z1443 u76 76) 92),Z2404,(R Z3263 u111 111)⟩,⟨⟨Z731,Z4094,Z731,Z731⟩,Z1585,(R u100 Z2692 100),Z3522⟩,⟨Z967,(R u100 Z1848 100),(R Z2885 u64 64),Z3775⟩⟩,⟨⟨⟨Z262,Z3961,Z262,Z262⟩,Z1231,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u110 110),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z550,Z4035,Z550,Z550⟩,Z1504,Z2541,Z3306⟩,⟨⟨(R u12 Z783 12),Z4131,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1620,Z2767,Z3579⟩,⟨(R u92 Z1030 92),(R u101 Z1892 101),(R u57 Z2915 57),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1079 21),(R Z1957 u110 110),(R u121 Z2938 121)⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,(R Z1312 u28 28),(R u37 Z2278 37),(R Z3179 u64 64)⟩,⟨⟨(R Z642 u5 5),Z4059,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1541,Z2642,Z3339⟩,⟨⟨Z830,Z4151,Z830,Z830⟩,Z1712,Z2813,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3900 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R Z2009 u111 111),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1393,Z2385,(R Z3233 u64 64)⟩,⟨⟨Z692,Z4077,Z692,Z692⟩,Z1563,Z2680,Z3454⟩,⟨⟨Z922,Z4167,Z922,Z922⟩,(R Z1788 u36 36),Z2854,Z3742⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3946,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1202,Z2052,(R u57 Z3015 57)⟩,⟨⟨(R u12 Z515 12),(R Z4021 u20 20),(R u12 Z515 12),(R u12 Z515 12)⟩,(R u21 Z1449 21),(R Z2459 u64 64),Z3294⟩,⟨⟨Z753,Z4098,Z753,Z753⟩,Z1589,(R u37 (R u21 Z2710 21) 37),Z3545⟩,⟨Z972,(R (R u100 Z1865 100) u108 108),Z2894,Z3783⟩⟩,⟨⟨⟨Z289,Z3965,Z289,Z289⟩,(R u57 Z1239 57),(R u44 Z2171 44),(R u92 Z3093 92)⟩,⟨⟨Z556,Z4041,Z556,Z556⟩,Z1511,Z2565,Z3310⟩,⟨⟨(R u12 Z789 12),Z4135,(R u12 Z789 12),(R u12 Z789 12)⟩,(R Z1630 u64 64),Z2776,Z3611⟩,⟨(R u21 Z1044 21),(R u101 Z1898 101),(R u57 Z2920 57),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z305,Z3972,Z305,Z305⟩,(R u121 Z1265 121),(R (R (R Z2217 u105 105) u108 108) u111 111),(R u57 Z3111 57)⟩,⟨⟨(R Z561 u76 76),Z4046,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1517,Z2590,Z3317⟩,⟨⟨(R u12 Z796 12),Z4140,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u92 Z1644 92),Z2795,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2946⟩,⟨⟨Z400,Z3988,Z400,Z400⟩,(R u92 Z1326 92),(R (R (R Z2325 u105 105) u110 110) u111 111),(R Z3184 u64 64)⟩,⟨⟨Z648,Z4064,Z648,Z648⟩,Z1549,Z2647,Z3388⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4156,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u106 (R u100 Z1752 100) 106),Z2829,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3908,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),Z2027,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u12 Z471 12),Z4010,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u92 Z1427 92),Z2392,Z3242⟩,⟨⟨Z709,Z4086,Z709,Z709⟩,Z1571,(R u100 Z2685 100),Z3488⟩,⟨Z930,(R u100 Z1800 100),Z2860,Z3752⟩⟩,⟨⟨⟨Z179,Z3953,Z179,Z179⟩,Z1220,Z2061,(R u121 Z3036 121)⟩,⟨⟨(R u12 Z520 12),(R Z4028 u20 20),(R u12 Z520 12),(R u12 Z520 12)⟩,(R u85 Z1481 85),(R (R Z2485 u110 110) u111 111),Z3299⟩,⟨⟨(R Z775 u111 111),Z4124,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1597,(R u101 (R u85 Z2742 85) 101),Z3569⟩,⟨Z988,(R u37 Z1873 37),Z2905,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u37 Z1912 37),(R u57 Z2929 57)⟩,⟨⟨Z333,Z3976,Z333,Z333⟩,(R u121 Z1280 121),(R (R Z2221 u108 108) u111 111),(R u121 Z3132 121)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4050,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1524,Z2615,Z3325⟩,⟨⟨Z812,Z4144,Z812,Z812⟩,(R u37 (R u1 Z1666 1) 37),Z2801,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R u57 Z2951 57)⟩,⟨⟨Z406,Z3997,Z406,Z406⟩,(R Z1362 u28 28),Z2345,(R Z3207 u110 110)⟩,⟨⟨(R Z665 u69 69),Z4070,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1556,Z2658,Z3432⟩,⟨⟨Z883,Z4160,Z883,Z883⟩,(R u106 Z1756 106),Z2840,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3916,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R u100 Z2044 100),(R u57 Z3002 57)⟩,⟨⟨(R u106 Z495 106),Z4014,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 Z1435 92),Z2400,(R Z3260 u111 111)⟩,⟨⟨(R Z721 u110 110),Z4090,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1577,(R u100 Z2689 100),Z3517⟩,⟨Z956,Z1811,(R Z2881 u64 64),Z3762⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3958,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1227,(R Z2086 u42 42),(R u121 Z3040 121)⟩,⟨⟨Z528,(R Z4032 u20 20),Z528,Z528⟩,Z1496,(R u57 Z2490 57),Z3303⟩,⟨⟨Z779,Z4128,Z779,Z779⟩,Z1601,Z2764,Z3575⟩,⟨(R u92 Z1023 92),(R u101 Z1889 101),Z2910,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u101 Z1937 101),(R u121 Z2934 121)⟩,⟨⟨Z346,Z3980,Z346,Z346⟩,(R Z1309 u28 28),(R u44 (R u12 Z2242 12) 44),(R u121 Z3144 121)⟩,⟨⟨Z621,Z4056,Z621,Z621⟩,Z1536,Z2636,Z3331⟩,⟨⟨Z823,Z4148,Z823,Z823⟩,(R u101 (R u65 Z1692 65) 101),Z2806,Z3645⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z1128,(R u101 Z1996 101),(R u121 Z2974 121)⟩,⟨⟨(R u65 Z434 65),Z4001,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1366 u28 28),(R Z2352 u42 42),Z3211⟩,⟨⟨Z671,Z4074,Z671,Z671⟩,Z1560,Z2677,Z3439⟩,⟨⟨(R Z906 u20 20),Z4164,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1783,Z2850,Z3725⟩⟩,⟨⟨⟨Z139,(R Z3943 u20 20),Z139,Z139⟩,Z1190,(R u100 Z2049 100),(R u57 Z3012 57)⟩,⟨⟨(R Z506 u76 76),(R Z4018 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u92 (R Z1445 u76 76) 92),Z2435,Z3291⟩,⟨⟨Z747,Z4095,Z747,Z747⟩,Z1586,(R u100 Z2693 100),Z3524⟩,⟨Z968,(R u100 Z1851 100),Z2887,Z3776⟩⟩,⟨⟨⟨Z284,Z3962,Z284,Z284⟩,Z1233,(R (R u106 (R Z2167 u105 105) 106) u108 108),(R u92 Z3085 92)⟩,⟨⟨Z551,Z4036,Z551,Z551⟩,Z1506,Z2554,Z3307⟩,⟨⟨(R u12 Z784 12),Z4132,(R u12 Z784 12),(R u12 Z784 12)⟩,(R Z1627 u28 28),Z2768,Z3602⟩,⟨(R u92 Z1032 92),(R u101 Z1894 101),(R u57 Z2917 57),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),Z1958,(R u121 Z2939 121)⟩,⟨⟨Z359,Z3984,Z359,Z359⟩,Z1313,(R u37 Z2281 37),(R Z3180 u64 64)⟩,⟨⟨(R Z643 u5 5),Z4060,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1542,Z2643,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4152,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1734 u36 36) u42 42),Z2814,Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),Z2011,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z449 65),Z4006,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1421 92),Z2388,(R Z3234 u64 64)⟩,⟨⟨Z694,Z4078,Z694,Z694⟩,Z1565,(R u100 Z2681 100),Z3456⟩,⟨Z924,(R u100 Z1796 100),Z2855,Z3743⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3947,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1205 u20 20),(R u100 Z2054 100),(R u121 Z3026 121)⟩,⟨⟨(R u12 Z516 12),(R Z4024 u20 20),(R u12 Z516 12),(R u12 Z516 12)⟩,(R u21 Z1452 21),Z2481,Z3295⟩,⟨⟨Z771,Z4099,Z771,Z771⟩,Z1591,(R u37 (R u21 Z2716 21) 37),Z3563⟩,⟨Z980,(R (R u100 Z1866 100) u108 108),Z2896,Z3784⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3966,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1242 57),(R u44 Z2175 44),(R u92 Z3096 92)⟩,⟨⟨Z557,Z4042,Z557,Z557⟩,Z1512,Z2566,Z3312⟩,⟨⟨(R u12 Z790 12),Z4136,(R u12 Z790 12),(R u12 Z790 12)⟩,(R (R Z1631 u28 28) u64 64),Z2790,Z3614⟩,⟨(R u21 Z1046 21),(R u101 Z1901 101),(R u57 Z2921 57),Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
